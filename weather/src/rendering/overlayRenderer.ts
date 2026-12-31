import { sampleEra5Scalar, type Era5ScalarGrid } from '../services/arcoEra5';
import { geoEquirectangular, geoPath } from 'd3-geo';
import { GEO_DATA } from '../data/geo';
import { getOverlayScalar, OVERLAYS } from '../data/layers';
import type { AuroraGrid, GeoField, LevelId, OverlayId } from '../types';
import { createPalette, lookupPalette, hexToRgb } from '../utils/color';

let landMask: Uint8Array | null = null;
const paletteCache = new Map<OverlayId, Uint8ClampedArray>();

function getLandMask(): Uint8Array {
  if (landMask) return landMask;
  const w = 360;
  const h = 180;
  const canvas = document.createElement('canvas');
  canvas.width = w;
  canvas.height = h;
  const ctx = canvas.getContext('2d', { willReadFrequently: true });
  const mask = new Uint8Array(w * h);
  if (ctx) {
    const projection = geoEquirectangular().scale(w / (2 * Math.PI)).translate([w / 2, h / 2]);
    const svgPath = geoPath(projection)(GEO_DATA.land110);
    ctx.fillStyle = '#ffffff';
    if (svgPath) ctx.fill(new Path2D(svgPath));
    const rgba = ctx.getImageData(0, 0, w, h).data;
    for (let i = 0; i < mask.length; i++) mask[i] = rgba[i * 4 + 3] > 90 ? 1 : 0;
  }
  landMask = mask;
  return mask;
}

function getPalette(overlay: OverlayId): Uint8ClampedArray {
  let lut = paletteCache.get(overlay);
  if (!lut) {
    lut = createPalette(OVERLAYS[overlay], 512);
    paletteCache.set(overlay, lut);
  }
  return lut;
}

const MARINE_OVERLAYS = new Set<OverlayId>(['currents', 'primary_waves', 'significant_wave_height', 'sea_surface_temp', 'sea_surface_temp_anomaly', 'bleaching_alert_area']);
const WEATHER_OVERLAYS = new Set<OverlayId>(['wind', 'temp', 'relative_humidity', 'dew_point_temp', 'wet_bulb_temp', 'precip_3hr', 'cape', 'total_precipitable_water', 'total_cloud_water', 'mean_sea_level_pressure', 'misery_index', 'uv_index', 'wind_power_density']);
const AIR_OVERLAYS = new Set<OverlayId>(['cosc', 'co2sc', 'so2smass', 'no2', 'duexttau', 'pm1', 'pm2.5', 'pm10', 'organic_matter_aot', 'suexttau']);

export interface OverlayRenderParams {
  canvas: HTMLCanvasElement;
  offscreen: HTMLCanvasElement;
  projection: GeoProjectionLike;
  width: number;
  height: number;
  isGlobe: boolean;
  overlay: OverlayId;
  level: LevelId;
  weather: GeoField | null;
  marine: GeoField | null;
  air: GeoField | null;
  aurora: AuroraGrid | null;
  era5Scalar?: Era5ScalarGrid | null;
  opacity: number;
}

interface GeoProjectionLike {
  invert?: (point: [number, number]) => [number, number] | null;
  (point: [number, number]): [number, number] | null;
}

export function renderOverlay(params: OverlayRenderParams): void {
  const { canvas, offscreen, projection, width, height, isGlobe, overlay, level, weather, marine, air, aurora, era5Scalar, opacity } = params;
  const ctx = canvas.getContext('2d');
  if (!ctx) return;
  ctx.clearRect(0, 0, canvas.width, canvas.height);
  if (overlay === 'none') return;

  const def = OVERLAYS[overlay];
  if (!def?.colors?.length) return;
  const lut = getPalette(overlay);
  const logScale = def.max / Math.max(1e-6, Math.abs(def.min || def.max * 0.02)) > 180 && def.min >= 0;
  const isMarine = MARINE_OVERLAYS.has(overlay);
  const isWeather = WEATHER_OVERLAYS.has(overlay);
  const isAir = AIR_OVERLAYS.has(overlay);
  const isAurora = overlay === 'aurora';

  const field = isMarine ? marine : isAir ? air : isWeather ? weather : null;
  // ERA5 0.25° 标量场优先于模式点网格（只在图层确实由 ARCO 提供时）
  const useEra5 = !isAurora && !!era5Scalar && isWeather;
  if (!isAurora && !field && !useEra5) return;

  const oceanMask = isMarine ? getLandMask() : null;
  const rx = Math.max(180, Math.min(isGlobe ? 350 : 430, Math.round(width / 2.9)));
  const ry = Math.max(150, Math.min(isGlobe ? 350 : 280, Math.round(height / 2.9)));
  if (offscreen.width !== rx || offscreen.height !== ry) {
    offscreen.width = rx;
    offscreen.height = ry;
  }
  const octx = offscreen.getContext('2d');
  if (!octx) return;
  const img = octx.createImageData(rx, ry);
  const pixels = img.data;

  // Build scalar matrix once per redraw for fast bilinear lookup
  let matrix: Float32Array | null = null;
  let lats: number[] = [];
  let lons: number[] = [];
  let latStep = 1;
  let lonStep = 1;
  if (field && !useEra5) {
    lats = field.lats;
    lons = field.lons;
    latStep = field.latStep;
    lonStep = field.lonStep;
    matrix = new Float32Array(lats.length * lons.length);
    for (let i = 0; i < matrix.length; i++) {
      const w = field.weather?.[i];
      const m = field.marine?.[i];
      const a = field.air?.[i];
      const v = getOverlayScalar(w, m, a, overlay, level);
      matrix[i] = Number.isFinite(v) ? v : NaN;
    }
  }

  const baseAlpha = Math.max(0, Math.min(1, opacity)) * (def.opacity ?? 0.88);
  const scaleX = width / rx;
  const scaleY = height / ry;

  for (let py = 0; py < ry; py++) {
    const sy = (py + 0.5) * scaleY;
    for (let px = 0; px < rx; px++) {
      const sx = (px + 0.5) * scaleX;
      const inv = projection.invert?.([sx, sy]);
      if (!inv || !Number.isFinite(inv[0]) || !Number.isFinite(inv[1])) continue;
      let lon = ((inv[0] + 540) % 360) - 180;
      const lat = inv[1];
      if (lat < -89.9 || lat > 89.9) continue;

      let value = NaN;
      if (isAurora && aurora) {
        // OVATION 网格经度采用 0..359°E，与 sampleAurora 保持一致
        const ax = ((Math.round(lon) % 360) + 360) % 360;
        const ay = Math.max(0, Math.min(179, Math.round(lat + 89.5)));
        value = aurora.values[ay * 360 + ax];
        if (value < 3) continue;
      } else if (useEra5 && era5Scalar) {
        value = sampleEra5Scalar(era5Scalar, lon, lat);
      } else if (matrix && lats.length && lons.length) {
        if (isMarine && oceanMask) {
          const mx = Math.round(lon + 180) % 360;
          const my = Math.max(0, Math.min(179, Math.round(lat + 90)));
          if (oceanMask[my * 360 + mx]) continue;
          if (overlay === 'bleaching_alert_area' && Math.abs(lat) > 32) continue;
        }
        value = sampleBilinear(matrix, lats, lons, latStep, lonStep, lat, lon);
      }
      if (!Number.isFinite(value)) continue;
      if (overlay === 'bleaching_alert_area' && value < 0.5) continue;

      const [r, g, b] = isAurora
        ? auroraColor(value)
        : def.category
          ? categoryColor(def.colors, value)
          : lookupPalette(lut, value, def.min, def.max, logScale);

      let a = baseAlpha;
      if (overlay === 'sea_surface_temp_anomaly') a *= Math.min(1, Math.abs(value) / 0.85);
      if (overlay === 'bleaching_alert_area') a *= Math.min(1, 0.35 + value * 0.18);
      if (overlay === 'precip_3hr') a *= Math.min(1, 0.16 + value / 12);
      if (overlay === 'cape') a *= Math.min(1, 0.2 + value / 1100);
      if (overlay === 'total_cloud_water') a *= Math.min(1, 0.28 + value * 1.15);
      if (overlay === 'wind_power_density') a *= Math.min(1, 0.35 + Math.sqrt(Math.max(0, value)) / 90);
      if (overlay === 'duexttau' || overlay === 'organic_matter_aot' || overlay === 'suexttau') a *= Math.min(1, 0.18 + value * 2.6);
      if (isAurora) a *= Math.min(1, 0.25 + value / 48);
      const idx = (py * rx + px) * 4;
      pixels[idx] = r;
      pixels[idx + 1] = g;
      pixels[idx + 2] = b;
      pixels[idx + 3] = Math.round(Math.max(0, Math.min(1, a)) * 255);
    }
  }
  octx.putImageData(img, 0, 0);

  ctx.save();
  const sphere = canvas.getContext('2d');
  if (sphere) {
    ctx.beginPath();
    geoPath(projection as unknown as Parameters<typeof geoPath>[0], ctx)({ type: 'Sphere' });
    ctx.clip();
  }
  ctx.imageSmoothingEnabled = true;
  ctx.imageSmoothingQuality = 'high';
  ctx.drawImage(offscreen, 0, 0, canvas.width, canvas.height);
  ctx.restore();
}

function sampleBilinear(matrix: Float32Array, lats: number[], lons: number[], latStep: number, lonStep: number, lat: number, lon: number): number {
  const rf = (lat - lats[0]) / Math.max(1e-6, latStep);
  if (rf < -1.1 || rf > lats.length - 1 + 1.1) return NaN;
  const r0 = Math.max(0, Math.min(lats.length - 1, Math.floor(rf)));
  const r1 = Math.max(0, Math.min(lats.length - 1, r0 + 1));
  const fy = Math.max(0, Math.min(1, rf - r0));

  let shiftedLon = lon;
  while (shiftedLon < lons[0] - lonStep * 0.5) shiftedLon += 360;
  while (shiftedLon > lons[lons.length - 1] + lonStep * 0.5) shiftedLon -= 360;
  const cf = (shiftedLon - lons[0]) / Math.max(1e-6, lonStep);
  const c0 = ((Math.floor(cf) % lons.length) + lons.length) % lons.length;
  const c1 = (c0 + 1) % lons.length;
  const fx = cf - Math.floor(cf);

  const a = matrix[r0 * lons.length + c0];
  const b = matrix[r0 * lons.length + c1];
  const c = matrix[r1 * lons.length + c0];
  const d = matrix[r1 * lons.length + c1];
  let sum = 0;
  let weight = 0;
  if (Number.isFinite(a)) { const w = (1 - fx) * (1 - fy); sum += a * w; weight += w; }
  if (Number.isFinite(b)) { const w = fx * (1 - fy); sum += b * w; weight += w; }
  if (Number.isFinite(c)) { const w = (1 - fx) * fy; sum += c * w; weight += w; }
  if (Number.isFinite(d)) { const w = fx * fy; sum += d * w; weight += w; }
  return weight > 0.001 ? sum / weight : (Number.isFinite(a) ? a : Number.isFinite(b) ? b : Number.isFinite(c) ? c : d);
}

function categoryColor(colors: { value: number; color: string }[], value: number): [number, number, number] {
  const idx = Math.max(0, Math.min(colors.length - 1, Math.round(value)));
  return hexToRgb(colors[idx]?.color ?? '#ffffff');
}

function auroraColor(v: number): [number, number, number] {
  if (v < 15) return [28, 175, 72];
  if (v < 35) return [87, 238, 76];
  if (v < 60) return [245, 244, 65];
  if (v < 82) return [216, 87, 245];
  return [255, 255, 255];
}
