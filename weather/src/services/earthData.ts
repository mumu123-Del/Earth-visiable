import { geoContains } from 'd3-geo';
import { GEO_DATA } from '../data/geo';
import type { AirPoint, AuroraGrid, FirePoint, GeoField, LevelId, MarinePoint, WeatherPoint } from '../types';
import { DATA_SOURCES, provenanceFor } from './provenance';

export interface DataProgress {
  progress: number;
  status: string;
  error?: string;
}

const cache = new Map<string, GeoField>();
let auroraCache: { time: number; data: AuroraGrid } | null = null;
let firesCache: { time: number; data: FirePoint[]; source: string } | null = null;
let lastFireSource = DATA_SOURCES.firesEonet.provider;

/** 仅缓存真实观测/模式场；v2 缓存（含种子场）一律不再读取 */
function persistentKey(kind: 'weather' | 'marine' | 'air', step: number, level: LevelId, dateKey: string): string {
  return `earth-v3:${kind}:${step}:${level}:${dateKey}`;
}

export function loadCachedField(kind: 'weather' | 'marine' | 'air', step: number, level: LevelId, isNow: boolean, _timestamp: string): GeoField | null {
  if (!isNow) return null;
  const ttl = kind === 'weather' ? 50 * 60_000 : kind === 'marine' ? 8 * 3600_000 : 90 * 60_000;
  try {
    const raw = localStorage.getItem(persistentKey(kind, step, level, 'now'));
    if (!raw) return null;
    const parsed = JSON.parse(raw) as { saved: number; field: GeoField };
    if (Date.now() - parsed.saved > ttl || !parsed.field || !parsed.field.provenance) return null;
    return parsed.field;
  } catch {
    return null;
  }
}

function rememberField(kind: 'weather' | 'marine' | 'air', step: number, level: LevelId, dateKey: string, field: GeoField): void {
  if (!field.provenance) return;
  try {
    const text = JSON.stringify({ saved: Date.now(), field });
    if (text.length < 1_400_000) localStorage.setItem(persistentKey(kind, step, level, dateKey), text);
  } catch {
    // localStorage 配额不足时仅保留内存缓存
  }
}

export function buildGrid(step: number, includeLand = true): [number, number][] {
  const coords: [number, number][] = [];
  for (let lat = -60; lat <= 75; lat += step) {
    for (let lon = -180; lon < 180; lon += step) {
      if (includeLand || !geoContains(GEO_DATA.land110 as unknown as GeoJSON.FeatureCollection, [lon + step * 0.2, lat])) {
        coords.push([lat, lon + step * 0.2]);
      }
    }
  }
  return coords;
}

/** 所有分块必须成功；任何失败都让本次取数失败，避免静默拼接残缺地图 */
async function fetchChunks<T>(
  coords: [number, number][], chunkSize: number,
  fetcher: (chunk: [number, number][], index: number) => Promise<T>,
  signal?: AbortSignal, concurrency = 4,
): Promise<T[]> {
  const chunks: [number, number][][] = [];
  for (let i = 0; i < coords.length; i += chunkSize) chunks.push(coords.slice(i, i + chunkSize));
  let next = 0;
  const results: T[] = new Array(chunks.length);
  async function worker() {
    while (next < chunks.length) {
      const idx = next++;
      if (signal?.aborted) throw new DOMException('Aborted', 'AbortError');
      let lastError: unknown;
      for (let attempt = 0; attempt < 4; attempt++) {
        try {
          results[idx] = await fetcher(chunks[idx], idx);
          lastError = undefined;
          break;
        } catch (err) {
          lastError = err;
          if (signal?.aborted) throw err;
          const isRateLimit = err instanceof Error && /HTTP 429\b/.test(err.message);
          // 429 是 Open-Meteo 的分钟级配额，必须等够时间，否则越重试越糟
          const wait = isRateLimit
            ? 8000 * (attempt + 1)
            : 700 * 2 ** attempt + (idx % 4) * 200;
          await new Promise(resolve => window.setTimeout(resolve, wait));
        }
      }
      if (lastError) throw lastError;
    }
  }
  const count = Math.min(concurrency, chunks.length);
  await Promise.all(Array.from({ length: count }, worker));
  return results;
}

function num(v: unknown): number {
  return typeof v === 'number' && Number.isFinite(v) ? v : NaN;
}

/**
 * Open-Meteo 单点查询返回的是对象，多点（latitude=a,b,c）才返回数组。
 * 打点面板此前一律按数组取 data[0].current，单点场景拿到 undefined，
 * 于是界面上全部指标显示「—」（看起来像"没有数据"）。这里统一归一化。
 */
function onePoint<T>(res: T | T[] | undefined | null): T | undefined {
  if (!res) return undefined;
  return Array.isArray(res) ? res[0] : (res as T);
}

/**
 * 物理量合理性检查
 * ---------------
 * 历史问题：只要有一个格点越界就 throw，结果整个图层被拒绝——
 * 实测过 CAMS 在西非沙尘季 us_aqi=695、dust>2000，明明是真实现象却让整场空气数据失败。
 * 现在的策略：
 *   1. 上限按「物理上可能出现的极端值」设定（AQI、沙尘这些是开放上界的量）；
 *   2. 个别格点越界 → 置为 NaN（显示为透明缺口），绝不画成正常值；
 *   3. 若超过 5% 的格点越界，说明是系统性错误（单位/解析/接口变更），此时整体抛错。
 */
const BOUNDS = {
  temp: [-95, 65], rh: [0, 100], dewPoint: [-100, 45], pressure: [850, 1085],
  precip: [0, 800], cloudCover: [0, 100], windSpeed: [0, 200], windDirection: [0, 360],
  tpw: [0, 120], cape: [0, 20000], uv: [0, 30],
  levelWindSpeed: [0, 250], levelWindDirection: [0, 360], levelTemp: [-110, 50], levelRh: [0, 100],
  waveHeight: [0, 40], wavePeriod: [0, 40], waveDirection: [0, 360], sst: [-3, 45],
  currentSpeed: [0, 8], currentDirection: [0, 360],
  // CAMS：PM、沙尘、CO 与 AQI 均可出现极高的真实极端值（沙尘暴、野火）
  pm10: [0, 20000], pm25: [0, 10000], co: [0, 200000], co2: [250, 1200],
  no2: [0, 5000], so2: [0, 5000], dust: [0, 20000], aod: [0, 12], aqi: [0, 2000],
} as const;

function assertPlausible(kind: 'weather' | 'marine' | 'air', points: readonly object[]): void {
  let flagged = 0;
  let dropped = 0;
  for (const row of points) {
    const point = row as Record<string, unknown>;
    let pointFlagged = false;
    for (const [key, range] of Object.entries(BOUNDS)) {
      const v = point[key];
      if (typeof v !== 'number' || Number.isNaN(v)) continue;
      if (!Number.isFinite(v)) {
        point[key] = NaN;   // Infinity 一定是坏值
        dropped++;
        pointFlagged = true;
        continue;
      }
      if (v < range[0] || v > range[1]) {
        point[key] = NaN;   // 越界：置缺测，不显示为正常值
        dropped++;
        pointFlagged = true;
      }
    }
    if (pointFlagged) flagged++;
  }
  const ratio = points.length ? flagged / points.length : 0;
  if (ratio > 0.05) {
    throw new Error(
      `${kind} 数据有 ${(ratio * 100).toFixed(1)}% 的格点越界（共 ${dropped} 个值），` +
      '疑似单位或接口变更，已拒绝本次响应',
    );
  }
  if (flagged > 0) {
    console.warn(
      `[data-quality] ${kind}: ${flagged} 个格点越界（${dropped} 个值），已置为缺测并在图上显示为缺口`,
    );
  }
}

const WEATHER_SURFACE_VARS = 'temperature_2m,relative_humidity_2m,dew_point_2m,precipitation,pressure_msl,cloud_cover,wind_speed_10m,wind_direction_10m,total_column_integrated_water_vapour,cape,uv_index';
const MARINE_VARS = 'wave_height,wave_direction,wave_period,sea_surface_temperature,ocean_current_velocity,ocean_current_direction';
const AIR_VARS = 'pm10,pm2_5,carbon_monoxide,carbon_dioxide,nitrogen_dioxide,sulphur_dioxide,dust,aerosol_optical_depth,us_aqi';

function nearestIndex(arr: number[], target: number): number {
  let lo = 0;
  let hi = arr.length - 1;
  if (target <= arr[0]) return 0;
  if (target >= arr[hi]) return hi;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (arr[mid] < target) lo = mid + 1;
    else hi = mid - 1;
  }
  return Math.abs(arr[lo] - target) < Math.abs(arr[hi] - target) ? lo : hi;
}

interface RawResponse {
  latitude: number;
  longitude: number;
  current?: Record<string, unknown>;
  hourly?: Record<string, unknown>;
}

/** 仅将真实格点落到最近网格，缺测保持 NaN，不做空间外推或伪造填充 */
function assembleGrid<T>(
  lats: number[], lons: number[],
  results: RawResponse[][],
  extractor: (raw: Record<string, unknown>, lat: number, lon: number) => T,
  targetTime?: Date,
): T[] {
  const grid: (T | null)[] = new Array(lats.length * lons.length).fill(null);
  const targetMs = targetTime?.getTime() ?? NaN;
  for (const responseBatch of results) {
    if (!Array.isArray(responseBatch)) continue;
    for (const item of responseBatch) {
      const raw = targetTime && item.hourly?.time && Array.isArray(item.hourly.time)
        ? extractHourlyItem(item.hourly, targetMs)
        : item.current;
      if (!raw) continue;
      const lat = num(item.latitude);
      const lon = num(item.longitude);
      if (!Number.isFinite(lat) || !Number.isFinite(lon)) continue;
      const latIdx = nearestIndex(lats, lat);
      const lonIdx = nearestIndex(lons, ((lon + 180) % 360 + 360) % 360 - 180);
      const val = extractor(raw, lat, lon);
      const idx = latIdx * lons.length + lonIdx;
      if (!grid[idx]) grid[idx] = val;
    }
  }
  return grid.map(item => item ?? ({ lon: NaN, lat: NaN, ...Object.fromEntries(Object.keys(BOUNDS).map(k => [k, NaN])) } as unknown as T));
}

function extractHourlyItem(hourly: Record<string, unknown>, targetMs: number): Record<string, unknown> {
  const times = hourly.time as string[];
  let best = 0;
  let bestDist = Infinity;
  for (let i = 0; i < times.length; i++) {
    const ms = Date.parse(times[i].length === 16 ? `${times[i]}:00Z` : `${times[i]}Z`);
    const dist = Math.abs(ms - targetMs);
    if (dist < bestDist) {
      bestDist = dist;
      best = i;
    }
  }
  const out: Record<string, unknown> = { time: times[best] };
  for (const [key, val] of Object.entries(hourly)) {
    if (Array.isArray(val) && key !== 'time') out[key] = val[best];
  }
  return out;
}

export async function fetchWeatherField(options: { step: number; level: LevelId; isNow: boolean; timestamp: string; signal?: AbortSignal; onProgress?: (p: number) => void }): Promise<GeoField> {
  const { step, level, isNow, timestamp, signal, onProgress } = options;
  const dateKey = isNow ? 'now' : timestamp.slice(0, 16);
  const key = `weather:${step}:${level}:${dateKey}`;
  const cached = cache.get(key) ?? loadCachedField('weather', step, level, isNow, timestamp);
  if (cached) return cached;

  const coords = buildGrid(step, true);
  const lats = [...new Set(coords.map(c => c[0]))].sort((a, b) => a - b);
  const lons = [...new Set(coords.map(c => c[1]))].sort((a, b) => a - b);
  const targetDate = isNow ? undefined : new Date(timestamp);
  const dayStr = (targetDate ?? new Date()).toISOString().slice(0, 10);
  const historical = !isNow && (targetDate?.getTime() ?? Date.now()) < Date.now() - 7 * 86400000;
  const baseUrl = historical ? 'https://archive-api.open-meteo.com/v1/archive' : 'https://api.open-meteo.com/v1/forecast';
  const provenance = provenanceFor('weather', historical);
  const pLevel = level === 'surface' ? null : level;
  const levelVars = pLevel ? `wind_speed_${pLevel},wind_direction_${pLevel},temperature_${pLevel},relative_humidity_${pLevel}` : '';
  const vars = [WEATHER_SURFACE_VARS, levelVars].filter(Boolean).join(',');

  const chunks = await fetchChunks(coords, pLevel ? 210 : 275, async (chunk) => {
    const qs = new URLSearchParams({
      latitude: chunk.map(c => c[0]).join(','),
      longitude: chunk.map(c => c[1]).join(','),
      wind_speed_unit: 'ms',
      timezone: 'GMT',
      cell_selection: 'nearest',
    });
    if (isNow) qs.set('current', vars);
    else {
      qs.set('hourly', vars);
      qs.set('start_date', dayStr);
      qs.set('end_date', dayStr);
    }
    const res = await fetch(`${baseUrl}?${qs}`, { signal });
    if (!res.ok) throw new Error(`气象模式接口 HTTP ${res.status}`);
    return res.json() as Promise<RawResponse[]>;
  }, signal);

  const weather = assembleGrid(lats, lons, chunks, (raw, lat, lon): WeatherPoint => {
    const w: WeatherPoint = {
      lon, lat,
      temp: num(raw.temperature_2m),
      rh: num(raw.relative_humidity_2m),
      dewPoint: num(raw.dew_point_2m),
      pressure: num(raw.pressure_msl),
      precip: num(raw.precipitation),
      cloudCover: num(raw.cloud_cover),
      windSpeed: num(raw.wind_speed_10m),
      windDirection: num(raw.wind_direction_10m),
      tpw: num(raw.total_column_integrated_water_vapour),
      cape: num(raw.cape),
      uv: num(raw.uv_index),
    };
    if (pLevel) {
      w.levelWindSpeed = num(raw[`wind_speed_${pLevel}`]);
      w.levelWindDirection = num(raw[`wind_direction_${pLevel}`]);
      w.levelTemp = num(raw[`temperature_${pLevel}`]);
      w.levelRh = num(raw[`relative_humidity_${pLevel}`]);
    }
    return w;
  }, targetDate);
  assertPlausible('weather', weather);

  const field: GeoField = {
    kind: 'weather', latStep: step, lonStep: step, lats, lons, weather,
    validTime: isNow ? new Date().toISOString() : timestamp,
    level, provenance,
  };
  onProgress?.(100);
  cache.set(key, field);
  if (cache.size > 42) {
    const oldest = cache.keys().next().value;
    if (oldest) cache.delete(oldest);
  }
  return field;
}

export async function fetchMarineField(options: { step: number; isNow: boolean; timestamp: string; signal?: AbortSignal }): Promise<GeoField> {
  const { step, isNow, timestamp, signal } = options;
  const dateKey = isNow ? 'now' : timestamp.slice(0, 16);
  const key = `marine:${step}:${dateKey}`;
  const cached = cache.get(key) ?? loadCachedField('marine', step, 'surface', isNow, timestamp);
  if (cached) return cached;

  const coords = buildGrid(step, false);
  const lats = [...new Set(coords.map(c => c[0]))].sort((a, b) => a - b);
  const lons = [...new Set(coords.map(c => c[1]))].sort((a, b) => a - b);
  const targetDate = isNow ? undefined : new Date(timestamp);
  const dayStr = (targetDate ?? new Date()).toISOString().slice(0, 10);
  const batches = await fetchChunks(coords, 225, async (chunk) => {
    const qs = new URLSearchParams({
      latitude: chunk.map(c => c[0]).join(','),
      longitude: chunk.map(c => c[1]).join(','),
      timezone: 'GMT',
      cell_selection: 'sea',
    });
    if (isNow) qs.set('current', MARINE_VARS);
    else {
      qs.set('hourly', MARINE_VARS);
      qs.set('start_date', dayStr);
      qs.set('end_date', dayStr);
    }
    const res = await fetch(`https://marine-api.open-meteo.com/v1/marine?${qs}`, { signal });
    if (!res.ok) throw new Error(`海洋模式接口 HTTP ${res.status}`);
    return res.json() as Promise<RawResponse[]>;
  }, signal);

  const marine = assembleGrid(lats, lons, batches, (raw, lat, lon): MarinePoint => ({
    lon, lat,
    waveHeight: num(raw.wave_height),
    wavePeriod: num(raw.wave_period),
    waveDirection: num(raw.wave_direction),
    sst: num(raw.sea_surface_temperature),
    currentSpeed: num(raw.ocean_current_velocity) / 3.6,
    currentDirection: num(raw.ocean_current_direction),
  }), targetDate);
  assertPlausible('marine', marine);

  const field: GeoField = {
    kind: 'marine', latStep: step, lonStep: step, lats, lons, marine,
    validTime: isNow ? new Date().toISOString() : timestamp,
    provenance: DATA_SOURCES.marine,
  };
  cache.set(key, field);
  if (isNow) rememberField('marine', step, 'surface', 'now', field);
  return field;
}

export async function fetchAirField(options: { step: number; isNow: boolean; timestamp: string; signal?: AbortSignal }): Promise<GeoField> {
  const { step, isNow, timestamp, signal } = options;
  const dateKey = isNow ? 'now' : timestamp.slice(0, 16);
  const key = `air:${step}:${dateKey}`;
  const cached = cache.get(key) ?? loadCachedField('air', step, 'surface', isNow, timestamp);
  if (cached) return cached;

  const coords = buildGrid(step, true);
  const lats = [...new Set(coords.map(c => c[0]))].sort((a, b) => a - b);
  const lons = [...new Set(coords.map(c => c[1]))].sort((a, b) => a - b);
  const targetDate = isNow ? undefined : new Date(timestamp);
  const dayStr = (targetDate ?? new Date()).toISOString().slice(0, 10);
  const batches = await fetchChunks(coords, 260, async (chunk) => {
    const qs = new URLSearchParams({
      latitude: chunk.map(c => c[0]).join(','),
      longitude: chunk.map(c => c[1]).join(','),
      timezone: 'GMT',
      domains: 'cams_global',
    });
    if (isNow) qs.set('current', AIR_VARS);
    else {
      qs.set('hourly', AIR_VARS);
      qs.set('start_date', dayStr);
      qs.set('end_date', dayStr);
    }
    const res = await fetch(`https://air-quality-api.open-meteo.com/v1/air-quality?${qs}`, { signal });
    if (!res.ok) throw new Error(`CAMS 大气成分接口 HTTP ${res.status}`);
    return res.json() as Promise<RawResponse[]>;
  }, signal, 2);

  const air = assembleGrid(lats, lons, batches, (raw, lat, lon): AirPoint => ({
    lon, lat,
    pm10: num(raw.pm10),
    pm25: num(raw.pm2_5),
    co: num(raw.carbon_monoxide),
    co2: num(raw.carbon_dioxide),
    no2: num(raw.nitrogen_dioxide),
    so2: num(raw.sulphur_dioxide),
    dust: num(raw.dust),
    aod: num(raw.aerosol_optical_depth),
    aqi: num(raw.us_aqi),
  }), targetDate);
  assertPlausible('air', air);

  const field: GeoField = {
    kind: 'air', latStep: step, lonStep: step, lats, lons, air,
    validTime: isNow ? new Date().toISOString() : timestamp,
    provenance: DATA_SOURCES.air,
  };
  cache.set(key, field);
  if (isNow) rememberField('air', step, 'surface', 'now', field);
  return field;
}

export async function fetchAurora(signal?: AbortSignal): Promise<AuroraGrid> {
  if (auroraCache && Date.now() - auroraCache.time < 8 * 60 * 1000) return auroraCache.data;
  const res = await fetch('https://services.swpc.noaa.gov/json/ovation_aurora_latest.json', { signal });
  if (!res.ok) throw new Error(`NOAA 极光接口 HTTP ${res.status}`);
  const json = await res.json() as { coordinates: number[][]; 'Forecast Time'?: string };
  if (!Array.isArray(json.coordinates) || json.coordinates.length < 1000) {
    throw new Error('NOAA OVATION 极光数据不完整');
  }
  const values = new Float32Array(360 * 180);
  for (const coord of json.coordinates) {
    const rawLon = coord[0];
    const lat = Math.round(coord[1] + 89.5);
    const lon = ((Math.round(rawLon) % 360) + 360) % 360;
    const probability = num(coord[2]);
    if (lat >= 0 && lat < 180 && lon >= 0 && lon < 360 && Number.isFinite(probability) && probability >= 0 && probability <= 100) {
      values[lat * 360 + lon] = probability;
    }
  }
  const data: AuroraGrid = { values, width: 360, height: 180, time: json['Forecast Time'] ?? new Date().toISOString() };
  auroraCache = { time: Date.now(), data };
  return data;
}

export function getWildfireSource(): string {
  return lastFireSource;
}

/** 优先使用 NASA FIRMS VIIRS 375 m 卫星火点；未配置 MAP_KEY 时回退 NASA EONET 实测事件 */
export async function fetchWildfires(signal?: AbortSignal): Promise<FirePoint[]> {
  if (firesCache && Date.now() - firesCache.time < 15 * 60 * 1000) return firesCache.data;

  const mapKey = import.meta.env.VITE_NASA_FIRMS_MAP_KEY as string | undefined;
  let points: FirePoint[] = [];
  let source = DATA_SOURCES.firesEonet.provider;

  if (mapKey) {
    try {
      // 全球范围，过去 24 小时，VIIRS SNPP 375 m 热异常
      const url = `https://firms.modaps.eosdis.nasa.gov/api/area/csv/${encodeURIComponent(mapKey)}/VIIRS_SNPP_NRT/-180,-60,180,80/1`;
      const res = await fetch(url, { signal });
      if (!res.ok) throw new Error(`NASA FIRMS HTTP ${res.status}`);
      const lines = (await res.text()).trim().split(/\r?\n/);
      if (lines.length < 2) throw new Error('NASA FIRMS 返回空数据');
      const cols = lines[0].split(',').map(c => c.trim());
      const ixLat = cols.indexOf('latitude');
      const ixLon = cols.indexOf('longitude');
      const ixDate = cols.indexOf('acq_date');
      const ixTime = cols.indexOf('acq_time');
      const ixConf = cols.indexOf('confidence');
      if (ixLat < 0 || ixLon < 0) throw new Error('NASA FIRMS CSV 表头异常');
      points = lines.slice(1).map(line => {
        const f = line.split(',');
        const lat = num(f[ixLat]);
        const lon = num(f[ixLon]);
        return {
          lon, lat,
          title: `VIIRS 火点 · 置信度 ${f[ixConf] ?? 'n/a'}`,
          date: `${f[ixDate] ?? ''} ${f[ixTime] ?? ''}`.trim(),
          source: DATA_SOURCES.firesFirms.provider,
        };
      }).filter(p => Number.isFinite(p.lat) && Number.isFinite(p.lon));
      source = DATA_SOURCES.firesFirms.provider;
    } catch (err) {
      if (signal?.aborted) throw err;
      // FIRMS 不可用时回退 EONET，并记录为 EONET 源
      points = [];
    }
  }

  if (!points.length) {
    const res = await fetch('https://eonet.gsfc.nasa.gov/api/v3/events?category=wildfires&status=open&days=14&limit=500', { signal });
    if (!res.ok) throw new Error(`NASA EONET 接口 HTTP ${res.status}`);
    const json = await res.json() as { events?: Array<{ title?: string; geometry?: Array<{ date: string; coordinates: [number, number] }> }> };
    for (const event of json.events ?? []) {
      const geom = event.geometry?.[event.geometry.length - 1];
      if (!geom || !Array.isArray(geom.coordinates)) continue;
      const lon = num(geom.coordinates[0]);
      const lat = num(geom.coordinates[1]);
      if (!Number.isFinite(lon) || !Number.isFinite(lat)) continue;
      points.push({ lon, lat, title: event.title ?? '活跃火点', date: geom.date, source: DATA_SOURCES.firesEonet.provider });
    }
    source = DATA_SOURCES.firesEonet.provider;
  }

  lastFireSource = source;
  firesCache = { time: Date.now(), data: points, source };
  return points;
}

export async function fetchSpotlight(lon: number, lat: number, level: LevelId = 'surface', signal?: AbortSignal): Promise<{ weather: WeatherPoint; marine?: MarinePoint; air?: AirPoint; elevation?: number; gridLat?: number; gridLon?: number }> {
  const pLevel = level === 'surface' ? '' : `,wind_speed_${level},wind_direction_${level},temperature_${level},relative_humidity_${level}`;
  let gridInfo: { elevation?: number; gridLat?: number; gridLon?: number } = {};
  const weatherReq = fetch(`https://api.open-meteo.com/v1/forecast?latitude=${lat.toFixed(3)}&longitude=${lon.toFixed(3)}&current=${WEATHER_SURFACE_VARS}${pLevel}&wind_speed_unit=ms&timezone=GMT`, { signal })
    .then(r => {
      if (!r.ok) throw new Error(`气象点查询 HTTP ${r.status}`);
      return r.json();
    }).then(res => {
      const point = onePoint(res);
      const raw = point?.current ?? {};
      gridInfo = {
        elevation: typeof point?.elevation === 'number' ? point.elevation : undefined,
        gridLat: typeof point?.latitude === 'number' ? point.latitude : undefined,
        gridLon: typeof point?.longitude === 'number' ? point.longitude : undefined,
      };
      const w: WeatherPoint = {
        lon, lat,
        temp: num(raw.temperature_2m), rh: num(raw.relative_humidity_2m), dewPoint: num(raw.dew_point_2m),
        pressure: num(raw.pressure_msl), precip: num(raw.precipitation), cloudCover: num(raw.cloud_cover),
        windSpeed: num(raw.wind_speed_10m), windDirection: num(raw.wind_direction_10m),
        tpw: num(raw.total_column_integrated_water_vapour), cape: num(raw.cape), uv: num(raw.uv_index),
      };
      if (level !== 'surface') {
        w.levelWindSpeed = num(raw[`wind_speed_${level}`]);
        w.levelWindDirection = num(raw[`wind_direction_${level}`]);
        w.levelTemp = num(raw[`temperature_${level}`]);
        w.levelRh = num(raw[`relative_humidity_${level}`]);
      }
      assertPlausible('weather', [w]);
      if (!Number.isFinite(w.temp) && !Number.isFinite(w.windSpeed)) {
        throw new Error('气象点查询返回全空值（上游可能限流，请稍后重试）');
      }
      return w;
    });

  const isLand = geoContains(GEO_DATA.land110 as unknown as GeoJSON.FeatureCollection, [lon, lat]);
  const marineReq = isLand ? Promise.resolve(undefined) : fetch(`https://marine-api.open-meteo.com/v1/marine?latitude=${lat.toFixed(3)}&longitude=${lon.toFixed(3)}&current=${MARINE_VARS}&timezone=GMT`, { signal })
    .then(r => {
      if (!r.ok) throw new Error(`海洋点查询 HTTP ${r.status}`);
      return r.json();
    }).then(res => {
      const raw = onePoint(res)?.current ?? {};
      const m: MarinePoint = {
        lon, lat, waveHeight: num(raw.wave_height), wavePeriod: num(raw.wave_period),
        waveDirection: num(raw.wave_direction), sst: num(raw.sea_surface_temperature),
        currentSpeed: num(raw.ocean_current_velocity) / 3.6, currentDirection: num(raw.ocean_current_direction),
      };
      assertPlausible('marine', [m]);
      return m;
    });

  const airReq = fetch(`https://air-quality-api.open-meteo.com/v1/air-quality?latitude=${lat.toFixed(3)}&longitude=${lon.toFixed(3)}&current=${AIR_VARS}&domains=cams_global&timezone=GMT`, { signal })
    .then(r => {
      if (!r.ok) throw new Error(`空气质量点查询 HTTP ${r.status}`);
      return r.json();
    }).then(res => {
      const raw = onePoint(res)?.current ?? {};
      const a: AirPoint = {
        lon, lat, pm10: num(raw.pm10), pm25: num(raw.pm2_5), co: num(raw.carbon_monoxide),
        co2: num(raw.carbon_dioxide), no2: num(raw.nitrogen_dioxide), so2: num(raw.sulphur_dioxide),
        dust: num(raw.dust), aod: num(raw.aerosol_optical_depth), aqi: num(raw.us_aqi),
      };
      assertPlausible('air', [a]);
      return a;
    });

  const [weather, marine, air] = await Promise.all([weatherReq, marineReq.catch(() => undefined), airReq.catch(() => undefined)]);
  return { weather, marine, air, ...gridInfo };
}

export function sampleWeather(field: GeoField | null, lon: number, lat: number): WeatherPoint | null {
  if (!field?.weather || !field.lats.length || !field.lons.length) return null;
  const r = Math.max(0, Math.min(field.lats.length - 1, nearestIndex(field.lats, lat)));
  const c = Math.max(0, Math.min(field.lons.length - 1, nearestIndex(field.lons, ((lon + 180) % 360 + 360) % 360 - 180)));
  return field.weather[r * field.lons.length + c] ?? null;
}

export function sampleMarine(field: GeoField | null, lon: number, lat: number): MarinePoint | null {
  if (!field?.marine || !field.lats.length || !field.lons.length) return null;
  const r = Math.max(0, Math.min(field.lats.length - 1, nearestIndex(field.lats, lat)));
  const c = Math.max(0, Math.min(field.lons.length - 1, nearestIndex(field.lons, ((lon + 180) % 360 + 360) % 360 - 180)));
  return field.marine[r * field.lons.length + c] ?? null;
}

export function sampleAir(field: GeoField | null, lon: number, lat: number): AirPoint | null {
  if (!field?.air || !field.lats.length || !field.lons.length) return null;
  const r = Math.max(0, Math.min(field.lats.length - 1, nearestIndex(field.lats, lat)));
  const c = Math.max(0, Math.min(field.lons.length - 1, nearestIndex(field.lons, ((lon + 180) % 360 + 360) % 360 - 180)));
  return field.air[r * field.lons.length + c] ?? null;
}

export function sampleAurora(aurora: AuroraGrid | null, lon: number, lat: number): number {
  if (!aurora) return 0;
  const x = ((Math.round(lon) % 360) + 360) % 360;
  const y = Math.max(0, Math.min(179, Math.round(lat + 89.5)));
  return aurora.values[y * 360 + x] / 100;
}

/**
 * 双线性插值权重
 * ------------
 * 之前流场用最近邻（nearestIndex）取速度，一个格点内速度恒定，
 * 粒子就走出笔直的折线——这正是「流场是直线」的根源。这里给出四个角的权重。
 */
const CORNER_IDX = new Int32Array(4);
const CORNER_W = new Float64Array(4);

/** 二分查找：返回 [i0, i1, f]，数组可升可降；不分配任何对象 */
function bracketInto(arr: number[], target: number, out: Float64Array, o: number): void {
  const n = arr.length;
  const asc = arr[n - 1] >= arr[0];
  const v = asc ? target : -target;
  const first = asc ? arr[0] : -arr[0];
  const last = asc ? arr[n - 1] : -arr[n - 1];
  if (v <= Math.min(first, last)) { out[o] = 0; out[o + 1] = 0; out[o + 2] = 0; return; }
  if (v >= Math.max(first, last)) { out[o] = n - 1; out[o + 1] = n - 1; out[o + 2] = 0; return; }
  let lo = 0;
  let hi = n - 1;
  while (hi - lo > 1) {
    const mid = (lo + hi) >> 1;
    if ((asc ? arr[mid] : -arr[mid]) <= v) lo = mid;
    else hi = mid;
  }
  const t0 = asc ? arr[lo] : -arr[lo];
  const t1 = asc ? arr[hi] : -arr[hi];
  const f = t1 === t0 ? 0 : (v - t0) / (t1 - t0);
  out[o] = lo;
  out[o + 1] = hi;
  out[o + 2] = Math.max(0, Math.min(1, f));
}

const BR = new Float64Array(3);
const BC = new Float64Array(3);

/** 计算四个角点的 (索引, 权重)，写入模块级缓冲；返回角点数量。零分配。 */
function fillCorners(lats: number[], lons: number[], lon: number, lat: number): number {
  const nLon = lons.length;
  if (lats.length < 2 || nLon < 2) {
    CORNER_IDX[0] = 0;
    CORNER_W[0] = 1;
    return 1;
  }
  const wrapLon = ((lon + 180) % 360 + 360) % 360 - 180;
  bracketInto(lats, lat, BR, 0);
  bracketInto(lons, wrapLon, BC, 0);
  const r0 = BR[0] | 0;
  const r1 = BR[1] | 0;
  const fy = BR[2];
  const c0 = BC[0] | 0;
  const c1 = BC[1] | 0;
  const fx = BC[2];

  if (r0 === r1 && c0 === c1) {
    CORNER_IDX[0] = r0 * nLon + c0;
    CORNER_W[0] = 1;
    return 1;
  }
  if (r0 === r1) {
    CORNER_IDX[0] = r0 * nLon + c0;
    CORNER_W[0] = 1 - fx;
    CORNER_IDX[1] = r0 * nLon + c1;
    CORNER_W[1] = fx;
    return 2;
  }
  if (c0 === c1) {
    CORNER_IDX[0] = r0 * nLon + c0;
    CORNER_W[0] = 1 - fy;
    CORNER_IDX[1] = r1 * nLon + c0;
    CORNER_W[1] = fy;
    return 2;
  }
  CORNER_IDX[0] = r0 * nLon + c0;
  CORNER_W[0] = (1 - fx) * (1 - fy);
  CORNER_IDX[1] = r0 * nLon + c1;
  CORNER_W[1] = fx * (1 - fy);
  CORNER_IDX[2] = r1 * nLon + c0;
  CORNER_W[2] = (1 - fx) * fy;
  CORNER_IDX[3] = r1 * nLon + c1;
  CORNER_W[3] = fx * fy;
  return 4;
}

/** 单个格点分量，写入模块级缓冲（避免每次采样都分配对象） */
const COMP = { u: 0, v: 0, scalar: 0, ok: false };

function componentsInto(
  point: WeatherPoint | MarinePoint | undefined,
  animation: 'wind' | 'currents' | 'primary_waves',
  level: LevelId,
): boolean {
  COMP.ok = false;
  if (!point) return false;
  if (animation === 'wind') {
    const w = point as WeatherPoint;
    const speed = level === 'surface' ? w.windSpeed : (w.levelWindSpeed ?? w.windSpeed);
    const dir = level === 'surface' ? w.windDirection : (w.levelWindDirection ?? w.windDirection);
    if (!Number.isFinite(speed) || !Number.isFinite(dir)) return false;
    const rad = dir * Math.PI / 180;
    COMP.u = -speed * Math.sin(rad);
    COMP.v = -speed * Math.cos(rad);
    COMP.scalar = speed;
    COMP.ok = true;
    return true;
  }
  const m = point as MarinePoint;
  if (animation === 'currents') {
    if (!Number.isFinite(m.currentSpeed) || !Number.isFinite(m.currentDirection)) return false;
    const rad = m.currentDirection * Math.PI / 180;
    COMP.u = m.currentSpeed * Math.sin(rad);
    COMP.v = m.currentSpeed * Math.cos(rad);
    COMP.scalar = m.currentSpeed;
    COMP.ok = true;
    return true;
  }
  if (!Number.isFinite(m.waveDirection) || !Number.isFinite(m.wavePeriod)) return false;
  const rad = (m.waveDirection + 180) * Math.PI / 180;
  const speed = Math.max(0.35, m.wavePeriod / 11);
  COMP.u = speed * Math.sin(rad);
  COMP.v = speed * Math.cos(rad);
  COMP.scalar = m.wavePeriod;
  COMP.ok = true;
  return true;
}

/**
 * 分量缓存：每个网格只把「风速风向/流向」换算成 u/v 一次。
 * 之前每次采样都要对 4 个角点做 sin/cos，粒子每帧上万次采样，
 * 光三角函数就把帧率拖掉一大半。
 */
interface ComponentCache {
  u: Float32Array;
  v: Float32Array;
  scalar: Float32Array;
  ready: Uint8Array;
}

const componentCache = new WeakMap<GeoField, Map<string, ComponentCache>>();

function getComponents(
  field: GeoField,
  animation: 'wind' | 'currents' | 'primary_waves',
  level: LevelId,
): ComponentCache {
  let perField = componentCache.get(field);
  if (!perField) {
    perField = new Map();
    componentCache.set(field, perField);
  }
  const key = `${animation}:${animation === 'wind' ? level : ''}`;
  const hit = perField.get(key);
  if (hit) return hit;

  const points = animation === 'wind' ? field.weather : field.marine;
  const n = points?.length ?? 0;
  const cache: ComponentCache = {
    u: new Float32Array(n),
    v: new Float32Array(n),
    scalar: new Float32Array(n),
    ready: new Uint8Array(n),
  };
  for (let i = 0; i < n; i++) {
    if (!componentsInto(points![i], animation, level)) continue;
    cache.u[i] = COMP.u;
    cache.v[i] = COMP.v;
    cache.scalar[i] = COMP.scalar;
    cache.ready[i] = 1;
  }
  perField.set(key, cache);
  return cache;
}

/**
 * 双线性采样流场向量：对 u/v 分量插值（绝不直接插值风向角度，
 * 否则 0°/360° 交界处会转向错误）。缺测角点按剩余权重归一化。
 */
export function sampleVector(field: GeoField | null, lon: number, lat: number, animation: 'wind' | 'currents' | 'primary_waves', level: LevelId): { u: number; v: number; scalar: number } {
  const points = animation === 'wind' ? field?.weather : field?.marine;
  if (!field || !points || !field.lats.length || !field.lons.length) return { u: 0, v: 0, scalar: 0 };

  const comp = getComponents(field, animation, level);
  const n = fillCorners(field.lats, field.lons, lon, lat);
  let su = 0;
  let sv = 0;
  let ss = 0;
  let sw = 0;
  for (let i = 0; i < n; i++) {
    const idx = CORNER_IDX[i];
    if (comp.ready[idx] !== 1) continue;
    const w = CORNER_W[i];
    su += comp.u[idx] * w;
    sv += comp.v[idx] * w;
    ss += comp.scalar[idx] * w;
    sw += w;
  }
  if (sw <= 1e-6) return { u: 0, v: 0, scalar: 0 };
  return { u: su / sw, v: sv / sw, scalar: ss / sw };
}
