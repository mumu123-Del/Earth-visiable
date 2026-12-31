import { geoEquirectangular, geoPath } from "d3-geo";
import { feature, mesh } from "topojson-client";
import type { GeometryCollection, Topology } from "topojson-specification";
import {
  COLUMN_RANGE, MASS_CELLS, NS, NX, NY, SPECIES, SURFACE_RANGE,
  type FrameMeta, type StationObs, type TrajectoryResult,
} from "@/lib/model";
import { drawOverlay, stationAt } from "./overlay";
import { HISTORY, Particles, type FlowSource } from "./particles";
import { COAST_FS, COAST_VS, RASTER_FS, RASTER_VS, TRAIL_FS, TRAIL_VS } from "./shaders";
import { View } from "./view";

export type Layer = "column" | "surface" | "none";

export interface Callbacks {
  onTime(t: number): void;
  onPlaying(p: boolean): void;
  onBuffering(b: boolean): void;
  onQuantum(kgPerParticle: number[]): void;
  onSelect(lat: number, lon: number): void;
  onStation(s: StationObs | null, x: number, y: number): void;
  onLoaded(times: number[]): void;
  onError(message: string | null): void;
}

const HOUR = 3600_000;
const TEX_W = 2048;

/** 帧以 gzip 存储和传输；若中间层已解压则原样返回 */
async function inflate(raw: Uint8Array<ArrayBuffer>): Promise<Uint8Array> {
  if (raw[0] !== 0x1f || raw[1] !== 0x8b) return raw;
  const stream = new Blob([raw]).stream().pipeThrough(new DecompressionStream("gzip"));
  return new Uint8Array(await new Response(stream).arrayBuffer());
}

const rgb = (hex: string) => [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16) / 255);

function program(gl: WebGL2RenderingContext, vs: string, fs: string) {
  const p = gl.createProgram()!;
  for (const [type, src] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]] as const) {
    const s = gl.createShader(type)!;
    gl.shaderSource(s, src);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS) && !gl.isContextLost()) {
      throw new Error("着色器编译失败：" + gl.getShaderInfoLog(s));
    }
    gl.attachShader(p, s);
  }
  gl.linkProgram(p);
  const cache = new Map<string, WebGLUniformLocation | null>();
  return {
    p,
    u: (name: string) => {
      if (!cache.has(name)) cache.set(name, gl.getUniformLocation(p, name));
      return cache.get(name)!;
    },
  };
}
type Program = ReturnType<typeof program>;

export class Renderer {
  readonly view = new View();
  private gl: WebGL2RenderingContext;
  private ctx: CanvasRenderingContext2D;
  private raster: Program;
  private coast: Program;
  private trail: Program;
  private coastVao: WebGLVertexArrayObject;
  private coastCount = 0;
  private trailVao: WebGLVertexArrayObject;
  private infoBuf: WebGLBuffer;
  private emptyVao: WebGLVertexArrayObject;
  private landTex: WebGLTexture;
  private historyTex: WebGLTexture | null = null;
  private fieldTex = new Map<string, WebGLTexture>();

  private frames: FrameMeta[] = [];
  private data = new Map<string, Uint8Array>();
  private loading = new Set<string>();
  private failed = new Map<string, number>();

  private particles: Particles;
  private enabled = SPECIES.map(() => true);
  private layer: Layer = "column";
  private trailHours = 12;
  private speed = 1.5; // 模拟小时 / 秒
  private playing = false;
  private time = 0;
  private buffering = false;

  private stations: StationObs[] | null = null;
  private trajectory: TrajectoryResult | null = null;
  private highlight: string | null = null;
  private marker: { lat: number; lon: number } | null = null;

  private raf = 0;
  private last = 0;
  private lastNotify = 0;
  private lastRebuild = 0;
  private needSeed = true;
  private needRecycle = false;
  private needUpload = false;
  private dirty = true;
  private fly: { from: number[]; to: number[]; t0: number } | null = null;
  private pointers = new Map<number, { x: number; y: number }>();
  private moved = 0;
  private pinch = 0;
  private observer: ResizeObserver;
  private abort = new AbortController();
  private dpr = 1;
  private reduced: boolean;

  constructor(
    private canvas: HTMLCanvasElement,
    private overlay: HTMLCanvasElement,
    private cb: Callbacks,
    count: number,
  ) {
    const gl = canvas.getContext("webgl2", { antialias: false, alpha: false, powerPreference: "high-performance" });
    const ctx = overlay.getContext("2d");
    if (!gl || !ctx) throw new Error("当前浏览器不支持 WebGL2，无法绘制粒子路径。请换用新版 Chrome、Edge、Firefox 或 Safari。");
    this.gl = gl;
    this.ctx = ctx;
    this.reduced = matchMedia("(prefers-reduced-motion: reduce)").matches;
    this.raster = program(gl, RASTER_VS, RASTER_FS);
    this.coast = program(gl, COAST_VS, COAST_FS);
    this.trail = program(gl, TRAIL_VS, TRAIL_FS);
    this.emptyVao = gl.createVertexArray()!;
    this.coastVao = gl.createVertexArray()!;
    this.trailVao = gl.createVertexArray()!;
    this.infoBuf = gl.createBuffer()!;
    gl.bindVertexArray(this.trailVao);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.infoBuf);
    gl.enableVertexAttribArray(0);
    gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
    gl.vertexAttribDivisor(0, 1);
    gl.bindVertexArray(null);
    this.landTex = gl.createTexture()!;
    gl.bindTexture(gl.TEXTURE_2D, this.landTex);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, 1, 1, 0, gl.RGBA, gl.UNSIGNED_BYTE, new Uint8Array([0, 0, 0, 255]));
    this.particles = this.createParticles(count);

    this.observer = new ResizeObserver(() => this.resize());
    this.observer.observe(canvas);
    this.resize();
    this.bindInput();
    void this.loadLand();
    this.raf = requestAnimationFrame(this.loop);
  }

  destroy() {
    cancelAnimationFrame(this.raf);
    this.observer.disconnect();
    this.abort.abort();
    const gl = this.gl;
    for (const t of this.fieldTex.values()) gl.deleteTexture(t);
    if (this.historyTex) gl.deleteTexture(this.historyTex);
    gl.deleteTexture(this.landTex);
    gl.deleteBuffer(this.infoBuf);
    for (const p of [this.raster, this.coast, this.trail]) gl.deleteProgram(p.p);
  }

  /* ---------- 外部控制 ---------- */

  setFrames(frames: FrameMeta[]) {
    const same = frames.length === this.frames.length && frames.every((f, i) => f.version === this.frames[i].version);
    if (same) return;
    const first = !this.frames.length;
    this.frames = frames;
    const keys = new Set(frames.flatMap((f) => [this.key(f, "flow"), this.key(f, "surface")]));
    for (const k of this.data.keys()) if (!keys.has(k)) this.data.delete(k);
    for (const [k, t] of this.fieldTex) {
      if (!keys.has(k)) {
        this.gl.deleteTexture(t);
        this.fieldTex.delete(k);
      }
    }
    if (first && frames.length) this.time = this.clampTime(this.time || Date.now());
    this.time = this.clampTime(this.time);
    this.notifyLoaded();
    this.dirty = true;
  }
  setTime(t: number) {
    const next = this.clampTime(t);
    if (Math.abs(next - this.time) > 0.6 * HOUR) this.needSeed = true;
    this.time = next;
    this.dirty = true;
    this.cb.onTime(next);
  }
  setPlaying(p: boolean) {
    this.playing = p;
    this.cb.onPlaying(p);
  }
  setSpeed(s: number) {
    this.speed = s;
  }
  setEnabled(on: boolean[]) {
    this.enabled = on;
    this.needRecycle = true;
    this.lastRebuild = 0;
    this.dirty = true;
  }
  setLayer(l: Layer) {
    this.layer = l;
    this.dirty = true;
  }
  setTrail(h: number) {
    if (h === this.trailHours) return;
    this.trailHours = h;
    this.needSeed = true;
  }
  setCount(n: number) {
    if (n === this.particles.n) return;
    this.particles = this.createParticles(n);
    this.needSeed = true;
  }
  setMode(m: "globe" | "flat") {
    if (m === this.view.mode) return;
    this.view.mode = m;
    this.view.zoom = 1;
    this.needSeed = true;
    this.viewChanged();
  }
  setStations(s: StationObs[] | null) {
    this.stations = s;
    this.dirty = true;
  }
  setMarker(m: { lat: number; lon: number } | null) {
    this.marker = m;
    this.dirty = true;
  }
  setTrajectory(t: TrajectoryResult | null) {
    this.trajectory = t;
    this.dirty = true;
  }
  setHighlight(k: string | null) {
    this.highlight = k;
    this.dirty = true;
  }
  zoomBy(f: number) {
    this.view.zoom *= f;
    this.viewChanged();
  }
  panBy(dx: number, dy: number) {
    const s = this.view.pxPerDeg;
    const c = this.view.mode === "globe" ? Math.max(0.25, Math.cos((this.view.lat * Math.PI) / 180)) : 1;
    this.view.lon -= dx / s / c;
    this.view.lat += dy / s;
    this.viewChanged();
  }
  flyTo(lon: number, lat: number, zoom = this.view.zoom) {
    const d = ((((lon - this.view.lon + 180) % 360) + 360) % 360) - 180;
    const from = [this.view.lon, this.view.lat, this.view.zoom];
    const to = [this.view.lon + d, lat, zoom];
    if (this.reduced) {
      [this.view.lon, this.view.lat, this.view.zoom] = to;
      this.viewChanged();
    } else this.fly = { from, to, t0: performance.now() };
  }

  /* ---------- 数据 ---------- */

  private key(f: FrameMeta, layer: "flow" | "surface") {
    return `${f.time}/${layer}?v=${f.version}`;
  }
  private clampTime(t: number) {
    if (!this.frames.length) return t;
    return Math.min(this.frames[this.frames.length - 1].time, Math.max(this.frames[0].time, t));
  }
  private bracket(): [FrameMeta, FrameMeta, number, number] | null {
    const fs = this.frames;
    if (!fs.length) return null;
    let i = fs.length - 1;
    while (i > 0 && fs[i].time > this.time) i--;
    const j = Math.min(fs.length - 1, i + 1);
    const span = fs[j].time - fs[i].time;
    return [fs[i], fs[j], span > 0 ? Math.min(1, Math.max(0, (this.time - fs[i].time) / span)) : 0, i];
  }

  private request(f: FrameMeta, layer: "flow" | "surface") {
    const k = this.key(f, layer);
    if (this.data.has(k) || this.loading.has(k) || this.loading.size >= 4) return;
    if ((this.failed.get(k) ?? 0) > performance.now()) return;
    this.loading.add(k);
    fetch(`/api/frames/${k}`, { signal: this.abort.signal })
      .then(async (r) => {
        if (!r.ok) throw new Error();
        const buf = await inflate(new Uint8Array(await r.arrayBuffer()));
        if (buf.length < NS * MASS_CELLS) throw new Error();
        this.data.set(k, buf);
        this.dirty = true;
        this.cb.onError(null);
        this.notifyLoaded();
      })
      .catch(() => {
        if (this.abort.signal.aborted) return;
        this.failed.set(k, performance.now() + 4000);
        this.cb.onError("部分时次加载失败，正在重试");
      })
      .finally(() => this.loading.delete(k));
  }
  private notifyLoaded() {
    this.cb.onLoaded(this.frames.filter((f) => this.data.has(this.key(f, "flow"))).map((f) => f.time));
  }

  private fieldTexture(f: FrameMeta, layer: "flow" | "surface"): WebGLTexture | null {
    const k = this.key(f, layer);
    const hit = this.fieldTex.get(k);
    if (hit) {
      this.fieldTex.delete(k);
      this.fieldTex.set(k, hit);
      return hit;
    }
    const d = this.data.get(k);
    if (!d) return null;
    const gl = this.gl;
    const t = gl.createTexture()!;
    gl.bindTexture(gl.TEXTURE_2D_ARRAY, t);
    gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
    gl.texImage3D(gl.TEXTURE_2D_ARRAY, 0, gl.R8, NX, NY, NS, 0, gl.RED, gl.UNSIGNED_BYTE, d.subarray(0, NS * MASS_CELLS));
    gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
    gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_MAG_FILTER, gl.LINEAR);
    gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_WRAP_S, gl.REPEAT);
    gl.texParameteri(gl.TEXTURE_2D_ARRAY, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
    this.fieldTex.set(k, t);
    if (this.fieldTex.size > 6) {
      const old = this.fieldTex.keys().next().value!;
      gl.deleteTexture(this.fieldTex.get(old)!);
      this.fieldTex.delete(old);
    }
    return t;
  }

  private createParticles(n: number) {
    const gl = this.gl;
    const size = Math.ceil(n / TEX_W) * TEX_W;
    const p = new Particles(size);
    if (this.historyTex) gl.deleteTexture(this.historyTex);
    this.historyTex = gl.createTexture()!;
    gl.bindTexture(gl.TEXTURE_2D, this.historyTex);
    gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RG32F, TEX_W, (size / TEX_W) * HISTORY);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.infoBuf);
    gl.bufferData(gl.ARRAY_BUFFER, p.info, gl.DYNAMIC_DRAW);
    return p;
  }

  private uploadHistory(slots: number[] | "all") {
    const gl = this.gl;
    const { n, history } = this.particles;
    const rows = n / TEX_W;
    gl.bindTexture(gl.TEXTURE_2D, this.historyTex);
    if (slots === "all") gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, TEX_W, rows * HISTORY, gl.RG, gl.FLOAT, history);
    else {
      for (const s of slots) {
        gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, s * rows, TEX_W, rows, gl.RG, gl.FLOAT, history.subarray(s * n * 2, (s + 1) * n * 2));
      }
    }
    gl.bindBuffer(gl.ARRAY_BUFFER, this.infoBuf);
    gl.bufferSubData(gl.ARRAY_BUFFER, 0, this.particles.info);
  }

  private async loadLand() {
    const topo = (await import("world-atlas/land-50m.json")).default as unknown as Topology<{ land: GeometryCollection }>;
    if (this.abort.signal.aborted) return;
    const gl = this.gl;
    const c = document.createElement("canvas");
    const W = Math.min(4096, gl.getParameter(gl.MAX_TEXTURE_SIZE) as number);
    c.width = W;
    c.height = W / 2;
    const g = c.getContext("2d")!;
    g.fillStyle = "#000";
    g.fillRect(0, 0, W, W / 2);
    g.fillStyle = "#fff";
    g.beginPath();
    geoPath(geoEquirectangular().scale(W / (2 * Math.PI)).translate([W / 2, W / 4]), g)(feature(topo, topo.objects.land));
    g.fill();
    gl.bindTexture(gl.TEXTURE_2D, this.landTex);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, c);
    gl.generateMipmap(gl.TEXTURE_2D);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.REPEAT);

    const pts: number[] = [];
    for (const line of mesh(topo, topo.objects.land).coordinates) {
      for (let i = 1; i < line.length; i++) {
        const [a, b] = [line[i - 1], line[i]];
        const seam = (Math.abs(a[0]) > 179.9 && Math.abs(b[0]) > 179.9) || (a[1] < -89.5 && b[1] < -89.5) || Math.abs(a[0] - b[0]) > 180;
        if (!seam) pts.push(a[0], a[1], b[0], b[1]);
      }
    }
    gl.bindVertexArray(this.coastVao);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(pts), gl.STATIC_DRAW);
    gl.enableVertexAttribArray(0);
    gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
    gl.bindVertexArray(null);
    this.coastCount = pts.length / 2;
    this.dirty = true;
  }

  /* ---------- 交互 ---------- */

  private viewChanged() {
    this.view.clamp();
    this.needRecycle = true;
    this.dirty = true;
  }

  private bindInput() {
    const el = this.overlay;
    const signal = this.abort.signal;
    const local = (e: { clientX: number; clientY: number }) => {
      const r = el.getBoundingClientRect();
      return { x: e.clientX - r.left, y: e.clientY - r.top };
    };
    el.addEventListener("pointerdown", (e) => {
      el.setPointerCapture(e.pointerId);
      if (!this.pointers.size) this.moved = 0;
      this.pointers.set(e.pointerId, local(e));
      this.pinch = 0;
      this.fly = null;
    }, { signal });
    el.addEventListener("pointermove", (e) => {
      const p = local(e);
      const prev = this.pointers.get(e.pointerId);
      if (!prev) {
        const hit = this.stations ? stationAt(this.view, this.stations, p.x, p.y) : null;
        el.style.cursor = hit ? "pointer" : "crosshair";
        this.cb.onStation(hit, p.x, p.y);
        return;
      }
      if (this.pointers.size === 1) {
        this.moved += Math.hypot(p.x - prev.x, p.y - prev.y);
        if (this.moved > 5) {
          el.style.cursor = "grabbing";
          this.panBy(p.x - prev.x, p.y - prev.y);
        }
      }
      this.pointers.set(e.pointerId, p);
      if (this.pointers.size === 2) {
        const [a, b] = [...this.pointers.values()];
        const d = Math.hypot(a.x - b.x, a.y - b.y);
        if (this.pinch) this.zoomBy(d / this.pinch);
        this.pinch = d;
        this.moved = 100;
      }
    }, { signal });
    const up = (e: PointerEvent) => {
      if (!this.pointers.delete(e.pointerId)) return;
      el.style.cursor = "crosshair";
      this.pinch = 0;
      if (e.type === "pointerup" && !this.pointers.size && this.moved <= 5) {
        const p = local(e);
        const hit = this.stations ? stationAt(this.view, this.stations, p.x, p.y) : null;
        if (hit) this.cb.onStation(hit, p.x, p.y);
        const ll = hit ?? this.view.unproject(p.x, p.y);
        if (ll) this.cb.onSelect(ll.lat, ll.lon);
      }
    };
    el.addEventListener("pointerup", up, { signal });
    el.addEventListener("pointercancel", up, { signal });
    el.addEventListener("pointerleave", () => this.cb.onStation(null, 0, 0), { signal });
    el.addEventListener("wheel", (e) => {
      e.preventDefault();
      this.fly = null;
      const p = local(e);
      const before = this.view.unproject(p.x, p.y);
      this.view.zoom *= Math.exp(-e.deltaY * (e.deltaMode ? 0.05 : 0.0016));
      this.view.clamp();
      const after = this.view.unproject(p.x, p.y);
      if (before && after) {
        this.view.lon += ((((before.lon - after.lon + 180) % 360) + 360) % 360) - 180;
        this.view.lat += before.lat - after.lat;
      }
      this.viewChanged();
    }, { signal, passive: false });
    el.addEventListener("keydown", (e) => {
      const pan: Record<string, [number, number]> = {
        ArrowLeft: [60, 0], ArrowRight: [-60, 0], ArrowUp: [0, 60], ArrowDown: [0, -60],
      };
      if (pan[e.key]) this.panBy(...pan[e.key]);
      else if (e.key === "+" || e.key === "=") this.zoomBy(1.3);
      else if (e.key === "-") this.zoomBy(1 / 1.3);
      else if (e.key === "Enter") this.cb.onSelect(this.view.lat, this.view.lon);
      else return;
      e.preventDefault();
    }, { signal });
    this.canvas.addEventListener("webglcontextlost", (e) => {
      e.preventDefault();
      cancelAnimationFrame(this.raf);
      this.cb.onError("图形上下文已丢失，请刷新页面");
    }, { signal });
  }

  private resize() {
    const r = this.canvas.getBoundingClientRect();
    if (!r.width || !r.height) return;
    this.dpr = Math.min(2, devicePixelRatio || 1);
    for (const c of [this.canvas, this.overlay]) {
      c.width = Math.round(r.width * this.dpr);
      c.height = Math.round(r.height * this.dpr);
    }
    this.view.w = r.width;
    this.view.h = r.height;
    this.viewChanged();
  }

  /* ---------- 主循环 ---------- */

  private loop = (now: number) => {
    this.raf = requestAnimationFrame(this.loop);
    const dt = Math.min(0.1, (now - (this.last || now)) / 1000);
    this.last = now;

    if (this.fly) {
      const k = Math.min(1, (now - this.fly.t0) / 700);
      const e = 1 - Math.pow(1 - k, 3);
      const { from, to } = this.fly;
      [this.view.lon, this.view.lat, this.view.zoom] = from.map((v, i) => v + (to[i] - v) * e);
      if (k === 1) this.fly = null;
      this.viewChanged();
    }

    const b = this.bracket();
    let src: FlowSource | null = null;
    if (b) {
      const [fa, fb, f, i] = b;
      this.request(fa, "flow");
      this.request(fb, "flow");
      if (this.layer === "surface") {
        this.request(fa, "surface");
        this.request(fb, "surface");
      }
      for (let n = 2; n <= 4; n++) {
        const next = this.frames[(i + n) % this.frames.length];
        this.request(next, "flow");
        if (this.layer === "surface") this.request(next, "surface");
      }
      const a = this.data.get(this.key(fa, "flow"));
      const c = this.data.get(this.key(fb, "flow"));
      if (a && c) src = { a, b: c, f };
      if (!src !== this.buffering) {
        this.buffering = !src;
        this.cb.onBuffering(this.buffering);
      }
    }

    if (src) {
      const slot = this.trailHours / HISTORY;
      if (this.needSeed) {
        this.particles.rebuild(src, this.view, this.enabled);
        this.particles.reseed(src, slot);
        this.needSeed = this.needRecycle = false;
        this.needUpload = this.dirty = true;
        this.lastRebuild = now;
        this.notifyQuantum();
      } else if (now - this.lastRebuild > (this.needRecycle ? 220 : 2000) && (this.needRecycle || this.playing)) {
        this.particles.rebuild(src, this.view, this.enabled);
        if (this.particles.recycle(src, slot)) this.needUpload = this.dirty = true;
        this.needRecycle = false;
        this.lastRebuild = now;
        this.notifyQuantum();
      }
      if (this.playing) {
        const h = Math.min(dt * this.speed, slot);
        const end = this.frames[this.frames.length - 1].time;
        if (this.time + h * HOUR >= end) {
          this.time = this.frames[0].time;
          this.needSeed = true;
        } else {
          this.time += h * HOUR;
          const slots = this.particles.step(src, h, slot);
          if (!this.needUpload) this.uploadHistory(slots);
        }
        this.dirty = true;
        if (now - this.lastNotify > 100) {
          this.lastNotify = now;
          this.cb.onTime(this.time);
        }
      }
      if (this.needUpload) {
        this.uploadHistory("all");
        this.needUpload = false;
      }
    }
    if (this.dirty) {
      this.dirty = false;
      this.draw(b, !!src);
    }
  };

  private notifyQuantum() {
    this.cb.onQuantum([...this.particles.quantum]);
  }

  private useView(p: Program) {
    const { gl, view } = this;
    gl.useProgram(p.p);
    gl.uniform2f(p.u("uSize"), view.w, view.h);
    gl.uniform2f(p.u("uCenter"), view.cx, view.cy);
    gl.uniform1f(p.u("uScale"), view.mode === "globe" ? view.radius : view.scale);
    gl.uniform1i(p.u("uFlat"), view.mode === "flat" ? 1 : 0);
    gl.uniform2f(p.u("uOrigin"), view.lon, view.lat);
  }

  private draw(b: ReturnType<Renderer["bracket"]>, ready: boolean) {
    const { gl, view } = this;
    gl.viewport(0, 0, this.canvas.width, this.canvas.height);
    gl.disable(gl.BLEND);

    // 底图 + 浓度场
    const surface = this.layer === "surface";
    const kind = surface ? "surface" : "flow";
    let ta = b && this.layer !== "none" ? this.fieldTexture(b[0], kind) : null;
    let tb = b && this.layer !== "none" ? this.fieldTexture(b[1], kind) : null;
    ta ??= tb;
    tb ??= ta;
    const r = this.raster;
    this.useView(r);
    gl.bindVertexArray(this.emptyVao);
    gl.uniform1f(r.u("uDpr"), this.dpr);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_2D_ARRAY, ta);
    gl.activeTexture(gl.TEXTURE1);
    gl.bindTexture(gl.TEXTURE_2D_ARRAY, tb);
    gl.activeTexture(gl.TEXTURE2);
    gl.bindTexture(gl.TEXTURE_2D, this.landTex);
    gl.uniform1i(r.u("uA"), 0);
    gl.uniform1i(r.u("uB"), 1);
    gl.uniform1i(r.u("uLand"), 2);
    gl.uniform1f(r.u("uMix"), b ? b[2] : 0);
    gl.uniform1f(r.u("uLandLod"), Math.max(0, Math.log2(4096 / 360 / (view.pxPerDeg * this.dpr))));
    gl.uniform1f(r.u("uStrength"), ta ? (surface ? 0.36 : 0.3) : 0);
    const range = surface ? SURFACE_RANGE : COLUMN_RANGE;
    gl.uniform2f(r.u("uRange"), range.min, Math.log(range.max / range.min));
    gl.uniform1fv(r.u("uRef"), SPECIES.map((s) => (surface ? s.surfaceRef : s.columnRef)));
    gl.uniform1fv(r.u("uOn"), this.enabled.map(Number));
    gl.uniform3fv(r.u("uPigment"), SPECIES.flatMap((s) => rgb(s.color).map((c) => -Math.log(Math.max(0.06, c)))));
    gl.drawArrays(gl.TRIANGLES, 0, 3);

    gl.enable(gl.BLEND);
    if (this.coastCount) {
      this.useView(this.coast);
      gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA);
      gl.bindVertexArray(this.coastVao);
      for (const shift of view.mode === "flat" ? [-360, 0, 360] : [0]) {
        gl.uniform1f(this.coast.u("uShift"), shift);
        gl.drawArrays(gl.LINES, 0, this.coastCount);
      }
    }

    if (ready) {
      const t = this.trail;
      this.useView(t);
      gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA);
      gl.activeTexture(gl.TEXTURE0);
      gl.bindTexture(gl.TEXTURE_2D, this.historyTex);
      gl.uniform1i(t.u("uHistory"), 0);
      gl.uniform1i(t.u("uTexW"), TEX_W);
      gl.uniform1i(t.u("uRows"), this.particles.n / TEX_W);
      gl.uniform1i(t.u("uHeadSlot"), this.particles.head);
      gl.uniform1f(t.u("uWidth"), Math.min(2.2, 1.25 + 0.12 * view.zoom));
      gl.uniform1f(t.u("uAlpha"), this.trajectory ? 0.3 : 0.85);
      gl.uniform3fv(t.u("uColor"), SPECIES.flatMap((s) => rgb(s.color)));
      gl.bindVertexArray(this.trailVao);
      gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, HISTORY * 2, this.particles.n);
    }
    gl.bindVertexArray(null);

    this.ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
    this.ctx.clearRect(0, 0, view.w, view.h);
    drawOverlay(this.ctx, view, {
      time: this.time, stations: this.stations, trajectory: this.trajectory, highlight: this.highlight, marker: this.marker,
    });
  }
}
