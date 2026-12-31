import {
  COLUMN_RANGE, FLOW_CELLS, FX, FY, MASS_CELLS, NS, NX, decodeSpeed, logTable, wrapLon,
} from "@/lib/model";
import type { View } from "./view";

const RAD = Math.PI / 180;
export const HISTORY = 28;
/** 1 m/s 对应的 度/小时 */
const DEG_PER_HOUR = 3600 / 111_195;

const SPEED_LUT = Float32Array.from({ length: 256 }, (_, i) => decodeSpeed(i > 127 ? i - 256 : i) * DEG_PER_HOUR);
const MASS_LUT = logTable(COLUMN_RANGE);
const COS_LAT = Float32Array.from({ length: FY }, (_, j) => Math.max(0, Math.cos((j - 90) * RAD)));
const SIN_LAT = Float32Array.from({ length: FY }, (_, j) => Math.sin((j - 90) * RAD));
const CELL_AREA = Float64Array.from({ length: FY }, (_, j) => COS_LAT[j] * 111_195 * 111_195 * 1.25);

export interface FlowSource {
  a: Uint8Array;
  b: Uint8Array;
  f: number;
}

/**
 * 粒子按柱质量抽样释放，按各物种自身的质量加权输送速度平流。
 * 同一物种内每个粒子代表相同的质量。
 */
export class Particles {
  readonly lon: Float32Array;
  readonly lat: Float32Array;
  readonly species: Uint8Array;
  readonly age: Float32Array; // 已记录的历史槽数
  private readonly life: Float32Array;
  private readonly lived: Float32Array;
  /** [槽][粒子][lon, lat]，经度连续不环绕 */
  readonly history: Float32Array;
  /** [age, fade, species] × N，作为实例属性上传 */
  readonly info: Float32Array;
  head = 0;
  private slotAcc = 0;
  private readonly cdf: Float32Array[] = Array.from({ length: NS }, () => new Float32Array(FLOW_CELLS));
  private readonly cdfTotal = new Float64Array(NS);
  /** 仅含本次新进入视野的格点 */
  private readonly freshCdf: Float32Array[] = Array.from({ length: NS }, () => new Float32Array(FLOW_CELLS));
  private readonly freshTotal = new Float64Array(NS);
  private readonly visible = new Uint8Array(FLOW_CELLS);
  /** 可见范围内每粒代表的质量 (kg) */
  readonly quantum = new Float64Array(NS);
  private targets = new Int32Array(NS);
  private counts = new Int32Array(NS);
  private v = new Float32Array(2);

  constructor(readonly n: number) {
    this.lon = new Float32Array(n);
    this.lat = new Float32Array(n);
    this.species = new Uint8Array(n);
    this.age = new Float32Array(n);
    this.life = new Float32Array(n);
    this.lived = new Float32Array(n);
    this.history = new Float32Array(n * HISTORY * 2);
    this.info = new Float32Array(n * 3);
  }

  private velocity(src: FlowSource, k: number, lon: number, lat: number) {
    const fy = Math.min(FY - 1.001, Math.max(0, lat + 90));
    let fx = (lon + 180) / 1.25;
    fx -= Math.floor(fx / FX) * FX;
    const y = fy | 0;
    const x = Math.min(FX - 1, fx | 0);
    const x1 = x + 1 === FX ? 0 : x + 1;
    const ty = fy - y;
    const tx = fx - x;
    const o = NS * MASS_CELLS + k * 2 * FLOW_CELLS + y * FX;
    const { a, b, f } = src;
    const w00 = (1 - ty) * (1 - tx);
    const w01 = (1 - ty) * tx;
    const w10 = ty * (1 - tx);
    const w11 = ty * tx;
    const g = 1 - f;
    for (let c = 0; c < 2; c++) {
      const q = o + c * FLOW_CELLS;
      this.v[c] =
        (SPEED_LUT[a[q + x]] * g + SPEED_LUT[b[q + x]] * f) * w00 +
        (SPEED_LUT[a[q + x1]] * g + SPEED_LUT[b[q + x1]] * f) * w01 +
        (SPEED_LUT[a[q + FX + x]] * g + SPEED_LUT[b[q + FX + x]] * f) * w10 +
        (SPEED_LUT[a[q + FX + x1]] * g + SPEED_LUT[b[q + FX + x1]] * f) * w11;
    }
    this.v[0] /= Math.max(0.05, Math.cos(lat * RAD));
  }

  /** 依据当前视野与质量场重建抽样分布 */
  rebuild(src: FlowSource, view: View, enabled: boolean[]) {
    const { visible } = this;
    const margin = 30;
    const globe = view.mode === "globe";
    const s0 = Math.sin(view.lat * RAD);
    const c0 = Math.cos(view.lat * RAD);
    const R = view.radius;
    for (let i = 0; i < FX; i++) {
      const lon = i * 1.25 - 180;
      const l = wrapLon(lon - view.lon);
      const sl = Math.sin(l * RAD);
      const cl = Math.cos(l * RAD);
      const fx = view.cx + l * view.scale;
      for (let j = 0; j < FY; j++) {
        let ok: boolean;
        if (globe) {
          const z = s0 * SIN_LAT[j] + c0 * COS_LAT[j] * cl;
          const x = view.cx + R * COS_LAT[j] * sl;
          const y = view.cy - R * (c0 * SIN_LAT[j] - s0 * COS_LAT[j] * cl);
          ok = z > 0.03 && x > -margin && x < view.w + margin && y > -margin && y < view.h + margin;
        } else {
          const y = view.cy - (j - 90 - view.lat) * view.scale;
          ok = fx > -margin && fx < view.w + margin && y > -margin && y < view.h + margin;
        }
        // 1：一直可见；2：本次新进入视野
        visible[j * FX + i] = ok ? (visible[j * FX + i] ? 1 : 2) : 0;
      }
    }
    const on = enabled.filter(Boolean).length || 1;
    for (let k = 0; k < NS; k++) {
      const out = this.cdf[k];
      const fresh = this.freshCdf[k];
      let sum = 0;
      let freshSum = 0;
      if (enabled[k]) {
        for (let j = 0; j < FY; j++) {
          const area = CELL_AREA[j];
          const row = k * MASS_CELLS + j * 2 * NX;
          for (let i = 0; i < FX; i++) {
            const c = j * FX + i;
            if (visible[c]) {
              const q = row + i * 2;
              const m = (MASS_LUT[src.a[q]] * (1 - src.f) + MASS_LUT[src.b[q]] * src.f) * area;
              sum += m;
              if (visible[c] === 2) freshSum += m;
            }
            out[c] = sum;
            fresh[c] = freshSum;
          }
        }
      }
      this.cdfTotal[k] = sum;
      this.freshTotal[k] = freshSum;
      this.targets[k] = enabled[k] && sum > 0 ? Math.floor(this.n / on) : 0;
      this.quantum[k] = this.targets[k] ? sum / this.targets[k] : 0;
    }
  }

  private isVisible(i: number) {
    const j = Math.max(0, Math.min(FY - 1, Math.round(this.lat[i] + 90)));
    let x = Math.round((this.lon[i] + 180) / 1.25) % FX;
    if (x < 0) x += FX;
    return this.visible[j * FX + x] !== 0;
  }

  private spawn(i: number, src: FlowSource, slotHours: number, withHistory: boolean, fresh = false) {
    // 补给与目标数量差距最大的物种
    let k = -1;
    let gap = 0;
    for (let s = 0; s < NS; s++) {
      const d = this.targets[s] - this.counts[s];
      if (d > gap) {
        gap = d;
        k = s;
      }
    }
    if (k < 0) {
      this.life[i] = 0;
      this.species[i] = 255;
      return;
    }
    this.counts[k]++;
    const useFresh = fresh && this.freshTotal[k] > 0;
    const r = Math.random() * (useFresh ? this.freshTotal[k] : this.cdfTotal[k]);
    const cdf = useFresh ? this.freshCdf[k] : this.cdf[k];
    let lo = 0;
    let hi = FLOW_CELLS - 1;
    while (lo < hi) {
      const m = (lo + hi) >> 1;
      if (cdf[m] > r) hi = m;
      else lo = m + 1;
    }
    const j = (lo / FX) | 0;
    let lon = (lo % FX) * 1.25 - 180 + (Math.random() - 0.5) * 1.25;
    let lat = Math.max(-89, Math.min(89, j - 90 + (Math.random() - 0.5)));
    this.species[i] = k;
    this.lon[i] = lon;
    this.lat[i] = lat;
    this.life[i] = 16 + Math.random() * 30;
    this.lived[i] = withHistory ? 2 + Math.random() * this.life[i] * 0.7 : 0;
    this.age[i] = withHistory ? HISTORY - 1 : 0;
    this.write(i, this.head, lon, lat);
    if (withHistory) {
      // 沿流场向后积分，补出已走过的路径
      for (let s = 1; s < HISTORY; s++) {
        this.velocity(src, k, lon, lat);
        lon -= this.v[0] * slotHours;
        lat = Math.max(-89, Math.min(89, lat - this.v[1] * slotHours));
        this.write(i, (this.head - s + HISTORY) % HISTORY, lon, lat);
      }
    }
  }

  private write(i: number, slot: number, lon: number, lat: number) {
    const o = (slot * this.n + i) * 2;
    this.history[o] = lon;
    this.history[o + 1] = lat;
  }

  reseed(src: FlowSource, slotHours: number) {
    this.counts.fill(0);
    this.slotAcc = 0;
    for (let i = 0; i < this.n; i++) this.spawn(i, src, slotHours, true);
    this.fillInfo();
  }

  /** 视野变化后，把移出视野的粒子重新投放到可见范围；返回是否改动了历史 */
  recycle(src: FlowSource, slotHours: number): boolean {
    let changed = false;
    this.recount();
    for (let i = 0; i < this.n; i++) {
      const k = this.species[i];
      const surplus = k !== 255 && this.counts[k] > this.targets[k];
      const gone = k === 255 || surplus || !this.isVisible(i);
      // 按新露出区域的质量占比抽调粒子，使整个视野的疏密立即与质量场一致
      const move = !gone && Math.random() * this.cdfTotal[k] < this.freshTotal[k];
      if (gone || move) {
        if (k !== 255) this.counts[k]--;
        this.spawn(i, src, slotHours, true, move);
        changed = true;
      }
    }
    if (changed) this.fillInfo();
    return changed;
  }

  private recount() {
    this.counts.fill(0);
    for (let i = 0; i < this.n; i++) if (this.species[i] !== 255) this.counts[this.species[i]]++;
  }

  /** 前进 dt 小时；返回需要重新上传的历史槽 */
  step(src: FlowSource, dt: number, slotHours: number): number[] {
    const slots: number[] = [];
    this.slotAcc += dt;
    let advance = false;
    if (this.slotAcc >= slotHours) {
      this.slotAcc %= slotHours;
      slots.push(this.head);
      this.head = (this.head + 1) % HISTORY;
      advance = true;
    }
    this.recount();
    for (let i = 0; i < this.n; i++) {
      const k = this.species[i];
      if (k === 255) continue;
      this.lived[i] += dt;
      if (this.lived[i] >= this.life[i]) {
        this.counts[k]--;
        this.spawn(i, src, slotHours, false);
        continue;
      }
      this.velocity(src, k, this.lon[i], this.lat[i]);
      this.lon[i] += this.v[0] * dt;
      this.lat[i] = Math.max(-89, Math.min(89, this.lat[i] + this.v[1] * dt));
      if (advance && this.age[i] < HISTORY - 1) this.age[i]++;
      this.write(i, this.head, this.lon[i], this.lat[i]);
    }
    this.fillInfo();
    slots.push(this.head);
    return slots;
  }

  private fillInfo() {
    for (let i = 0; i < this.n; i++) {
      const o = i * 3;
      const k = this.species[i];
      const left = this.life[i] - this.lived[i];
      this.info[o] = this.age[i];
      this.info[o + 1] = k === 255 ? 0 : Math.max(0, Math.min(1, this.lived[i] / 1.5, left / 3));
      this.info[o + 2] = k;
    }
  }
}
