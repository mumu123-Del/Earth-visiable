import type { OverlayDef } from '../types';

export function createPalette(def: OverlayDef, width = 512): Uint8ClampedArray {
  const lut = new Uint8ClampedArray(width * 4);
  if (!def.colors.length) return lut;
  const stops = def.colors.map(s => ({ t: (s.value - def.min) / Math.max(1e-9, def.max - def.min), rgb: hexToRgb(s.color) }));
  stops.sort((a, b) => a.t - b.t);
  const logScale = def.max / Math.max(1e-6, Math.abs(def.min || def.max * 0.02)) > 180 && def.min >= 0;
  for (let i = 0; i < width; i++) {
    const frac = i / (width - 1);
    const value = logScale ? def.min * Math.pow(def.max / Math.max(1e-6, def.min), frac) : def.min + frac * (def.max - def.min);
    const t = (value - def.min) / Math.max(1e-9, def.max - def.min);
    let left = stops[0];
    let right = stops[stops.length - 1];
    for (let k = 1; k < stops.length; k++) {
      if (stops[k].t >= t) {
        left = stops[k - 1];
        right = stops[k];
        break;
      }
    }
    const f = right.t <= left.t ? 0 : Math.max(0, Math.min(1, (t - left.t) / (right.t - left.t)));
    const idx = i * 4;
    lut[idx] = Math.round(left.rgb[0] + (right.rgb[0] - left.rgb[0]) * f);
    lut[idx + 1] = Math.round(left.rgb[1] + (right.rgb[1] - left.rgb[1]) * f);
    lut[idx + 2] = Math.round(left.rgb[2] + (right.rgb[2] - left.rgb[2]) * f);
    lut[idx + 3] = 255;
  }
  return lut;
}

export function hexToRgb(hex: string): [number, number, number] {
  const clean = hex.replace('#', '');
  const full = clean.length === 3 ? clean.split('').map(c => c + c).join('') : clean;
  const n = parseInt(full, 16);
  return [(n >> 16) & 255, (n >> 8) & 255, n & 255];
}

export function lookupPalette(lut: Uint8ClampedArray, value: number, min: number, max: number, logScale = false): [number, number, number] {
  if (!Number.isFinite(value) || lut.length < 4) return [0, 0, 0];
  const clamped = Math.max(min, Math.min(max, value));
  let t = (clamped - min) / Math.max(1e-9, max - min);
  if (logScale && min > 0) t = Math.log(Math.max(min, clamped) / min) / Math.log(max / min);
  const idx = Math.max(0, Math.min(lut.length / 4 - 1, Math.round(t * (lut.length / 4 - 1)))) * 4;
  return [lut[idx], lut[idx + 1], lut[idx + 2]];
}

export function drawColorbar(canvas: HTMLCanvasElement, def: OverlayDef): void {
  const rect = canvas.getBoundingClientRect();
  const w = Math.max(120, Math.round(rect.width || 320));
  const h = Math.max(12, Math.round(rect.height || 14));
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  canvas.width = w * dpr;
  canvas.height = h * dpr;
  const ctx = canvas.getContext('2d');
  if (!ctx) return;
  ctx.scale(dpr, dpr);
  ctx.clearRect(0, 0, w, h);
  if (def.colors.length === 0) return;
  const grad = ctx.createLinearGradient(0, 0, w, 0);
  for (const s of def.colors) {
    const t = Math.max(0, Math.min(1, (s.value - def.min) / Math.max(1e-9, def.max - def.min)));
    grad.addColorStop(t, s.color);
  }
  ctx.fillStyle = grad;
  ctx.fillRect(0, 0, w, h);
  ctx.strokeStyle = 'rgba(255,255,255,.4)';
  ctx.lineWidth = 1;
  ctx.strokeRect(0.5, 0.5, w - 1, h - 1);
}
