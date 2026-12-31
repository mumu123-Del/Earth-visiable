import type { AnimationId, LevelId } from '../types';
import { isVisible } from '../utils/projection';
import type { GeoProjection } from 'd3-geo';

interface Particle {
  lon: number;
  lat: number;
  age: number;
  maxAge: number;
  seed: number;
}

export interface ParticleContext {
  projection: GeoProjection;
  globe: boolean;
  center: [number, number];
  zoom: number;
  width: number;
  height: number;
  animation: AnimationId;
  level: LevelId;
  getVector: (lon: number, lat: number, animation: AnimationId, level: LevelId) => { u: number; v: number; scalar: number };
  getColorBucket: (scalar: number, animation: AnimationId) => number;
}

export const PARTICLE_COLORS: Record<AnimationId, string[]> = {
  wind: ['#5397fa', '#2bd8d4', '#4ff073', '#a4f83c', '#e8ff46', '#ffd42b', '#ff8424', '#ff4592', '#f5eaff'],
  currents: ['#3b8ef0', '#3de0cc', '#69f16e', '#e0f03a', '#ffad34', '#ff4d56', '#f069e8', '#fff4ce', '#ffffff'],
  primary_waves: ['#488eef', '#6ec5f2', '#8fe9d8', '#c7f07c', '#f5e457', '#ffad42', '#ff6d55', '#e578ff', '#ffffff'],
};

function normalizeLon(lon: number): number {
  return ((lon + 540) % 360) - 180;
}

function clampLat(lat: number): number {
  return Math.max(-85, Math.min(85, lat));
}

export class ParticleEngine {
  private particles: Particle[] = [];
  private canvas: HTMLCanvasElement;
  private ctx: CanvasRenderingContext2D;
  private lastTime = 0;
  private density: 'low' | 'normal' | 'high' | 'ultra' = 'normal';
  private resetCounter = 0;
  private width = 0;
  private height = 0;
  private dpr = 1;

  constructor(canvas: HTMLCanvasElement, density: 'low' | 'normal' | 'high' | 'ultra' = 'normal') {
    this.canvas = canvas;
    const ctx = canvas.getContext('2d', { alpha: true });
    if (!ctx) throw new Error('2D canvas unavailable');
    this.ctx = ctx;
    this.density = density;
    this.resize(canvas.clientWidth || window.innerWidth, canvas.clientHeight || window.innerHeight);
  }

  get count(): number {
    return this.particles.length;
  }

  setDensity(density: 'low' | 'normal' | 'high' | 'ultra'): void {
    if (density === this.density) return;
    this.density = density;
    this.particles = [];
    this.initParticles();
  }

  resize(width: number, height: number): void {
    this.width = Math.max(1, width);
    this.height = Math.max(1, height);
    this.dpr = Math.min(1.6, window.devicePixelRatio || 1);
    this.canvas.width = Math.round(this.width * this.dpr);
    this.canvas.height = Math.round(this.height * this.dpr);
    this.ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
    this.clear();
    this.initParticles();
  }

  clear(): void {
    this.ctx.clearRect(0, 0, this.width, this.height);
    this.resetCounter++;
  }

  private initParticles(): void {
    const areaFactor = Math.max(0.55, Math.min(1.35, (this.width * this.height) / (1280 * 760)));
    // 流线（粒子）条数：低 1.4k / 标准 3.6k / 高 6k / 超高 9k，再按屏幕面积缩放
    const base =
      this.density === 'low' ? 1400
        : this.density === 'high' ? 6000
          : this.density === 'ultra' ? 9000
            : 3600;
    const target = Math.round(base * areaFactor);
    while (this.particles.length < target) this.particles.push(this.spawn(true));
    if (this.particles.length > target) this.particles.length = target;
  }

  private spawn(randomAge = false): Particle {
    const lon = Math.random() * 360 - 180;
    const lat = Math.asin(Math.random() * 1.84 - 0.92) * 180 / Math.PI;
    return {
      lon, lat,
      age: randomAge ? Math.random() * 70 : 0,
      maxAge: 42 + Math.random() * 68,
      seed: Math.random(),
    };
  }

  private respawnVisible(ctx: ParticleContext): Particle {
    for (let attempt = 0; attempt < 12; attempt++) {
      let lon: number;
      let lat: number;
      if (ctx.globe) {
        // Uniform disc sampling in orthographic plane, invert back to geo
        const angle = Math.random() * Math.PI * 2;
        const radius = Math.sqrt(Math.random()) * 0.97;
        const cx = ctx.width / 2;
        const cy = ctx.height / 2;
        const scale = Math.min(ctx.width, ctx.height) * 0.445 * ctx.zoom;
        const inv = ctx.projection.invert?.([cx + Math.cos(angle) * radius * scale, cy + Math.sin(angle) * radius * scale]);
        if (!inv || !Number.isFinite(inv[0]) || !Number.isFinite(inv[1])) continue;
        [lon, lat] = inv;
        lon = ((lon + 540) % 360) - 180;
        lat = Math.max(-85, Math.min(85, lat));
      } else {
        lon = Math.random() * 360 - 180;
        lat = Math.asin(Math.random() * 1.8 - 0.9) * 180 / Math.PI;
      }
      if (isVisible(lon, lat, ctx.globe ? 'orthographic' : 'equirectangular', ctx.center)) {
        return { lon, lat, age: 0, maxAge: 42 + Math.random() * 68, seed: Math.random() };
      }
    }
    return this.spawn();
  }

  render(ctxInfo: ParticleContext, playing: boolean, speed = 1, now = performance.now()): void {
    if (this.particles.length === 0) this.initParticles();
    // Throttle to ~32 fps for balanced smoothness and CPU
    if (now - this.lastTime < 30) return;
    const dt = Math.min(2.2, Math.max(0.7, (now - this.lastTime) / 31));
    this.lastTime = now;

    const c = this.ctx;
    c.save();
    c.globalCompositeOperation = 'destination-out';
    c.fillStyle = ctxInfo.animation === 'primary_waves' ? 'rgba(0,0,0,0.16)' : 'rgba(0,0,0,0.068)';
    c.fillRect(0, 0, this.width, this.height);
    c.restore();

    const waveMode = ctxInfo.animation === 'primary_waves';
    const currentMode = ctxInfo.animation === 'currents';
    const stepBase = currentMode ? 0.78 : waveMode ? 0.24 : 0.035;
    const speedScale = speed * dt;
    const buckets: Path2D[] = Array.from({ length: PARTICLE_COLORS[ctxInfo.animation].length }, () => new Path2D());
    const counts = new Uint16Array(buckets.length);

    for (let i = 0; i < this.particles.length; i++) {
      let p = this.particles[i];
      if (!isVisible(p.lon, p.lat, ctxInfo.globe ? 'orthographic' : 'equirectangular', ctxInfo.center)) {
        p = this.respawnVisible(ctxInfo);
        this.particles[i] = p;
        continue;
      }
      const prevLon = p.lon;
      const prevLat = p.lat;
      const start = ctxInfo.projection([prevLon, prevLat]);
      if (!start) {
        this.particles[i] = this.respawnVisible(ctxInfo);
        continue;
      }
      const v1 = ctxInfo.getVector(prevLon, prevLat, ctxInfo.animation, ctxInfo.level);

      if (waveMode && playing) p.age += speedScale * 1.45;

      if (waveMode) {
        const waveScalar = ctxInfo.getVector(p.lon, p.lat, 'primary_waves', ctxInfo.level).scalar;
        const rad = (waveScalar * 33) * Math.PI / 180;
        const wavePts = ctxInfo.projection([p.lon + Math.sin(rad) * 0.7, p.lat + Math.cos(rad) * 0.7]) ?? start;
        const mag = Math.hypot(wavePts[0] - start[0], wavePts[1] - start[1]) || 1;
        const dx = (wavePts[0] - start[0]) / mag;
        const dy = (wavePts[1] - start[1]) / mag;
        const nx = -dy;
        const ny = dx;
        const len = 2.5 + Math.min(5, v1.scalar * 0.35);
        const wiggle = Math.sin(p.age * 0.7 + p.seed * 12) * 1.3;
        const path = buckets[Math.min(buckets.length - 1, ctxInfo.getColorBucket(v1.scalar, ctxInfo.animation))];
        path.moveTo(start[0] - dx * len + nx * wiggle, start[1] - dy * len + ny * wiggle);
        path.quadraticCurveTo(start[0] - nx * wiggle, start[1] - ny * wiggle, start[0] + dx * len, start[1] + dy * len);
        if (p.age > p.maxAge || !isVisible(p.lon, p.lat, ctxInfo.globe ? 'orthographic' : 'equirectangular', ctxInfo.center)) {
          this.particles[i] = this.respawnVisible(ctxInfo);
        }
        continue;
      }

      if (playing) {
        // 每一帧的位移拆成 3–4 个 RK2 子步，逐段连线，
        // 轨迹因此沿流线弯曲；单步直连会退化成一条直线。
        const substeps = currentMode ? 3 : 4;
        const seg = (stepBase * speedScale) / substeps;
        const bucket = Math.min(buckets.length - 1, ctxInfo.getColorBucket(v1.scalar, ctxInfo.animation));
        const life = Math.sin((p.age / p.maxAge) * Math.PI);
        const drawTrail = life >= 0.08;
        const path = buckets[bucket];

        let curLon = prevLon;
        let curLat = prevLat;
        let prevPt: [number, number] | null = start;

        for (let step = 0; step < substeps; step++) {
          const a = ctxInfo.getVector(curLon, curLat, ctxInfo.animation, ctxInfo.level);
          const cosA = Math.max(0.28, Math.cos(curLat * Math.PI / 180));
          const midLon = normalizeLon(curLon + (a.u * seg) / cosA * 0.5);
          const midLat = clampLat(curLat + a.v * seg * 0.5);
          const b = ctxInfo.getVector(midLon, midLat, ctxInfo.animation, ctxInfo.level);
          const cosB = Math.max(0.28, Math.cos(midLat * Math.PI / 180));
          const nextLon = normalizeLon(curLon + (b.u * seg) / cosB);
          const nextLat = clampLat(curLat + b.v * seg);
          const pt = ctxInfo.projection([nextLon, nextLat]);
          curLon = nextLon;
          curLat = nextLat;

          if (!pt) {
            prevPt = null;
            continue;
          }
          if (prevPt && drawTrail) {
            const dx = pt[0] - prevPt[0];
            const dy = pt[1] - prevPt[1];
            const distSq = dx * dx + dy * dy;
            // 0.01 以下太短看不见；1200 以上是跨经线/背面的投影跳变
            if (distSq > 0.01 && distSq < 1200) {
              path.moveTo(prevPt[0], prevPt[1]);
              path.lineTo(pt[0], pt[1]);
              counts[bucket]++;
            }
          }
          prevPt = pt;
        }

        p.lon = curLon;
        p.lat = curLat;
        p.age += speedScale;
      }

      if (p.age > p.maxAge || !isVisible(p.lon, p.lat, ctxInfo.globe ? 'orthographic' : 'equirectangular', ctxInfo.center)) {
        this.particles[i] = this.respawnVisible(ctxInfo);
      }
    }

    c.save();
    c.globalCompositeOperation = 'lighter';
    c.lineCap = 'round';
    c.lineJoin = 'round';
    for (let b = 0; b < buckets.length; b++) {
      if (counts[b] === 0) continue;
      c.lineWidth = this.density === 'ultra' ? 0.85 : this.density === 'high' ? 0.95 : 1.12;
      c.strokeStyle = PARTICLE_COLORS[ctxInfo.animation][b];
      c.globalAlpha = b >= 6 ? 0.82 : b >= 3 ? 0.68 : 0.54;
      c.stroke(buckets[b]);
    }
    c.restore();
    void this.resetCounter;
  }
}
