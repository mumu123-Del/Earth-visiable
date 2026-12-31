import { db } from "@/db";
import { windFrames } from "@/db/schema";
import { and, asc, gte, inArray, lte } from "drizzle-orm";
import { gunzipSync } from "node:zlib";
import { FX, FY } from "@/lib/model";

/** 对应 inst3_3d_asm_Np 的 lev 下标 0:3:21 */
export const WIND_LEVELS = [1000, 925, 850, 775, 700, 550, 400, 250];
export const WIND_CELLS = FX * FY;
const NL = WIND_LEVELS.length;
const LOG_LEVELS = WIND_LEVELS.map(Math.log);
const STEP = 3 * 3600_000;

interface Frame {
  stamp: number;
  data: Int16Array;
}
const cache = new Map<number, Frame>();

/** 1.25° × 1° × 8 层 × 3 小时风场；空间三线性（垂直方向按 ln p）、时间线性插值 */
export class WindField {
  private constructor(
    private readonly frames: Map<number, Int16Array>,
    readonly from: number,
    readonly to: number,
  ) {}

  static async load(from: number, to: number): Promise<WindField | null> {
    const rows = await db
      .select({ t: windFrames.validTime, u: windFrames.updatedAt })
      .from(windFrames)
      .where(and(gte(windFrames.validTime, new Date(from - STEP)), lte(windFrames.validTime, new Date(to + STEP))))
      .orderBy(asc(windFrames.validTime));
    if (rows.length < 2) return null;
    const need = rows.filter((r) => cache.get(r.t.getTime())?.stamp !== r.u.getTime());
    for (let i = 0; i < need.length; i += 6) {
      const batch = await db
        .select()
        .from(windFrames)
        .where(inArray(windFrames.validTime, need.slice(i, i + 6).map((r) => r.t)));
      for (const b of batch) {
        const raw = gunzipSync(b.payload);
        const data = new Int16Array(raw.buffer.slice(raw.byteOffset, raw.byteOffset + raw.byteLength));
        cache.set(b.validTime.getTime(), { stamp: b.updatedAt.getTime(), data });
      }
    }
    // 只保留连续的一段
    const frames = new Map<number, Int16Array>();
    const times = rows.map((r) => r.t.getTime()).filter((t) => cache.has(t));
    for (const t of times) frames.set(t, cache.get(t)!.data);
    while (cache.size > 34) cache.delete(Math.min(...cache.keys()));
    return new WindField(frames, times[0], times[times.length - 1]);
  }

  /** 该时刻两侧的风场是否都已入库 */
  has(t: number): boolean {
    const a = Math.floor(t / STEP) * STEP;
    return this.frames.has(a) && (t === a || this.frames.has(a + STEP));
  }

  /** 写入 out = [u m/s, v m/s, omega Pa/s, 地面气压 hPa] */
  sample(t: number, lat: number, lon: number, p: number, out: Float64Array): boolean {
    const ta = Math.floor(t / STEP) * STEP;
    const ft = (t - ta) / STEP;
    const A = this.frames.get(ta);
    const B = ft > 0 ? this.frames.get(ta + STEP) : A;
    if (!A || !B) return false;

    const fy = Math.min(FY - 1.0001, Math.max(0, lat + 90));
    const fx = ((((lon + 180) % 360) + 360) % 360) / 1.25;
    const y = Math.floor(fy);
    const xf = Math.floor(fx);
    const x = xf % FX;
    const x1 = (x + 1) % FX;
    const ty = fy - y;
    const tx = fx - xf;
    const i00 = y * FX + x;
    const i01 = y * FX + x1;
    const i10 = i00 + FX;
    const i11 = i01 + FX;
    const w00 = (1 - ty) * (1 - tx);
    const w01 = (1 - ty) * tx;
    const w10 = ty * (1 - tx);
    const w11 = ty * tx;

    const lp = Math.log(Math.min(WIND_LEVELS[0], Math.max(WIND_LEVELS[NL - 1], p)));
    let l = 0;
    while (l < NL - 2 && lp < LOG_LEVELS[l + 1]) l++;
    const fl = (LOG_LEVELS[l] - lp) / (LOG_LEVELS[l] - LOG_LEVELS[l + 1]);

    const plane = (d: Int16Array, o: number) => d[o + i00] * w00 + d[o + i01] * w01 + d[o + i10] * w10 + d[o + i11] * w11;
    const value = (d: Int16Array, v: number) => {
      const o = (v * NL + l) * WIND_CELLS;
      return plane(d, o) * (1 - fl) + plane(d, o + WIND_CELLS) * fl;
    };
    const mix = (v: number) => value(A, v) * (1 - ft) + (ft > 0 ? value(B, v) * ft : 0);
    out[0] = mix(0) / 100;
    out[1] = mix(1) / 100;
    out[2] = mix(2) / 2000;
    const po = 3 * NL * WIND_CELLS;
    out[3] = (plane(A, po) * (1 - ft) + (ft > 0 ? plane(B, po) * ft : 0)) / 10;
    return true;
  }
}
