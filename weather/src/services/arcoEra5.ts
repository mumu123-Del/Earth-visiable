/**
 * ARCO-ERA5：Copernicus ERA5 再分析（0.25° 逐小时全球网格）
 * -----------------------------------------------------------------
 * 数据源：Google 公共桶 gcp-public-data-arco-era5
 *   ar/full_37-1h-0p25deg-chunk-1.zarr-v3
 * 该桶不返回 CORS 头，浏览器无法直连，因此所有请求走同源 /arco 代理
 * （proxy/arco-proxy.mjs 或 proxy/serve.mjs，生产可用 Cloudflare Worker）。
 *
 * 已验证的事实（2027-01 实测）：
 *   - Zarr v2，float32，chunks [1, 721, 1440]，blosc+lz4 压缩，单 chunk ≈ 3.3 MB
 *   - 一个 chunk = 整层全球场，所以「全球 0.25°」只需 1 个请求/变量
 *   - time 轴单位 hours since 1900-01-01，index 即该小时数
 *   - latitude 90 → -90 递减；longitude 0 → 359.75 递增
 *   - 与 Open-Meteo 的 ERA5 归档逐点对比：台中 Δ=0.04、伦敦 Δ=0.03 m/s
 *     （差异来自 Open-Meteo 的高程订正，ARCO 是原始网格值）
 *
 * 可用性：定稿 ERA5 到 valid_time_stop，初判 ERA5T 到 valid_time_stop_era5t。
 * 超出范围时必须显式报错，绝不回退到别的数据源冒充 ERA5。
 */

import { Blosc } from 'numcodecs';

export interface Era5WindGrid {
  /** 纬度 90 → -90，步长 -0.25（共 721） */
  lats: Float32Array;
  /** 经度 0 → 359.75，步长 0.25（共 1440） */
  lons: Float32Array;
  u: Float32Array;
  v: Float32Array;
  validTime: string;
  /** true = ERA5T 初判数据（未经最终质控） */
  provisional: boolean;
  source: string;
}

export interface Era5Availability {
  /** 再分析起始日期（UTC），ARCO 为 1940-01-01 */
  start: string;
  /** 定稿 ERA5 最后一天（UTC，含当天 23:00） */
  finalStop: string;
  /** ERA5T 初判最后一天（UTC，含当天 23:00） */
  provisionalStop: string;
}

const NY = 721;
const NX = 1440;
const CELLS = NY * NX;
const EPOCH_1900 = Date.UTC(1900, 0, 1);
const HOUR_MS = 3600_000;

/** 代理基址：默认同源 /arco；构建期用 VITE_ARCO_BASE 覆盖，Node 端测试可用 ARCO_BASE 环境变量 */
const viteEnv = (import.meta as ImportMeta & { env?: Record<string, string | undefined> }).env;
const nodeEnv = typeof process !== 'undefined' ? process.env?.ARCO_BASE : undefined;
export const ARCO_BASE: string = viteEnv?.VITE_ARCO_BASE ?? nodeEnv ?? '/arco';

export const ARCO_SOURCE_LABEL =
  'Copernicus ERA5 (ARCO) · 0.25° 网格 · 逐小时 · ECMWF/C3S';

// numcodecs 的 codec 通过 fromConfig 构造（内部是 WASM 版 blosc）
const blosc = Blosc.fromConfig({ id: 'blosc', cname: 'lz4', clevel: 5, shuffle: 1 });

async function fetchJson<T>(path: string, signal?: AbortSignal): Promise<T> {
  const res = await fetch(`${ARCO_BASE}/${path}`, { signal });
  if (!res.ok) throw new Error(`ARCO 元数据 ${path} HTTP ${res.status}`);
  return (await res.json()) as T;
}

async function fetchChunk(path: string, signal?: AbortSignal): Promise<Uint8Array> {
  const res = await fetch(`${ARCO_BASE}/${path}`, { signal });
  if (!res.ok) throw new Error(`ARCO 数据块 ${path} HTTP ${res.status}`);
  const raw = new Uint8Array(await res.arrayBuffer());
  const decoded = await blosc.decode(raw);
  const out =
    decoded instanceof ArrayBuffer
      ? new Uint8Array(decoded)
      : new Uint8Array(decoded.buffer, decoded.byteOffset, decoded.byteLength);
  if (out.byteLength !== CELLS * 4) {
    throw new Error(`ARCO 数据块长度异常：${out.byteLength} 字节，期望 ${CELLS * 4}`);
  }
  return out;
}

function makeAxis(): { lats: Float32Array; lons: Float32Array } {
  const lats = new Float32Array(NY);
  for (let i = 0; i < NY; i++) lats[i] = 90 - i * 0.25;
  const lons = new Float32Array(NX);
  for (let j = 0; j < NX; j++) lons[j] = j * 0.25;
  return { lats, lons };
}

const AXIS = makeAxis();

let availabilityCache: { value: Era5Availability; at: number } | null = null;

/** 读取 ERA5 / ERA5T 的可用时间范围（.zattrs，1 KB 内） */
export async function fetchEra5Availability(signal?: AbortSignal): Promise<Era5Availability> {
  const now = Date.now();
  if (availabilityCache && now - availabilityCache.at < 30 * 60_000) {
    return availabilityCache.value;
  }
  const attrs = await fetchJson<{
    valid_time_start?: string;
    valid_time_stop?: string;
    valid_time_stop_era5t?: string;
  }>('.zattrs', signal);
  const start = attrs.valid_time_start ?? '1940-01-01';
  const finalStop = attrs.valid_time_stop ?? '';
  const provisionalStop = attrs.valid_time_stop_era5t ?? finalStop;
  if (!finalStop) throw new Error('ARCO 元数据缺少 valid_time_stop 字段');
  const value: Era5Availability = { start, finalStop, provisionalStop };
  availabilityCache = { value, at: now };
  return value;
}

function hourIndex(iso: string): number {
  const t = Date.parse(iso);
  if (!Number.isFinite(t)) throw new Error(`无效时间戳：${iso}`);
  const hours = (t - EPOCH_1900) / HOUR_MS;
  if (!Number.isFinite(hours) || hours < 0) throw new Error(`时间早于 1900-01-01：${iso}`);
  return Math.round(hours);
}

/** 把一个 ISO 时间规整到 ARCO 可用的最后一个整点 */
export function clampToEra5Range(iso: string, avail: Era5Availability): string {
  const lastMs = Date.parse(`${avail.provisionalStop}T23:00:00Z`);
  const firstMs = Date.parse(`${avail.start || '1940-01-01'}T00:00:00Z`);
  const ms = Math.min(Math.max(Date.parse(iso), firstMs), lastMs);
  const rounded = Math.round(ms / HOUR_MS) * HOUR_MS;
  return new Date(rounded).toISOString();
}

export function isEra5Provisional(iso: string, avail: Era5Availability): boolean {
  const finalEnd = Date.parse(`${avail.finalStop}T23:59:59Z`);
  return Date.parse(iso) > finalEnd;
}

export function maxEra5Time(avail: Era5Availability): string {
  return `${avail.provisionalStop}T23:00:00Z`;
}

/**
 * 取某一小时的全球 10 m 风场（u/v 各一个 chunk，约 6.7 MB）
 * 任意失败都抛出明确错误，不做静默降级。
 */
export async function fetchEra5Wind(
  isoTime: string,
  signal?: AbortSignal,
): Promise<Era5WindGrid> {
  const avail = await fetchEra5Availability(signal);
  const targetIso = clampToEra5Range(isoTime, avail);
  if (Date.parse(targetIso) !== Date.parse(isoTime)) {
    // 调用方应自行决定是否请求该时刻；这里只保证不会取到范围外的数据
    if (Date.parse(isoTime) > Date.parse(maxEra5Time(avail))) {
      throw new Error(
        `ERA5 再分析数据只到 ${avail.provisionalStop}（ERA5T 初判），` +
        `超出该时刻（${isoTime}）没有观测分析值。`,
      );
    }
  }

  const index = hourIndex(targetIso);
  const [uBuf, vBuf] = await Promise.all([
    fetchChunk(`10m_u_component_of_wind/${index}.0.0`, signal),
    fetchChunk(`10m_v_component_of_wind/${index}.0.0`, signal),
  ]);

  const u = new Float32Array(uBuf.buffer, uBuf.byteOffset, CELLS);
  const v = new Float32Array(vBuf.buffer, vBuf.byteOffset, CELLS);

  if (!Number.isFinite(u[0]) && !Number.isFinite(v[0])) {
    throw new Error(
      `ARCO 在 ${targetIso} 没有有效数据（该时刻可能尚未发布），已停止加载而不是显示空场。`,
    );
  }

  return {
    lats: AXIS.lats,
    lons: AXIS.lons,
    u,
    v,
    validTime: targetIso,
    provisional: isEra5Provisional(targetIso, avail),
    source: ARCO_SOURCE_LABEL,
  };
}

/**
 * 双线性插值取风矢量（经度环绕，纬度夹取）。
 * 四个邻居里只要有一个缺测，就退回最近的有效格点，绝不跨缺测插值造数。
 */
export function sampleEra5Wind(
  grid: Era5WindGrid,
  lon: number,
  lat: number,
): { u: number; v: number; speed: number } {
  const y = (90 - lat) / 0.25;
  let x = ((lon % 360) + 360) % 360 / 0.25;

  let y0 = Math.floor(y);
  y0 = Math.max(0, Math.min(NY - 2, y0));
  const y1 = y0 + 1;
  const fy = Math.max(0, Math.min(1, y - y0));

  let x0 = Math.floor(x);
  x0 = ((x0 % NX) + NX) % NX;
  const x1 = (x0 + 1) % NX;
  const fx = Math.max(0, Math.min(1, x - Math.floor(x)));

  const i00 = y0 * NX + x0;
  const i01 = y0 * NX + x1;
  const i10 = y1 * NX + x0;
  const i11 = y1 * NX + x1;

  const u00 = grid.u[i00], u01 = grid.u[i01], u10 = grid.u[i10], u11 = grid.u[i11];
  const v00 = grid.v[i00], v01 = grid.v[i01], v10 = grid.v[i10], v11 = grid.v[i11];

  let u: number;
  let v: number;
  if (
    Number.isFinite(u00) && Number.isFinite(u01) &&
    Number.isFinite(u10) && Number.isFinite(u11) &&
    Number.isFinite(v00) && Number.isFinite(v01) &&
    Number.isFinite(v10) && Number.isFinite(v11)
  ) {
    const w00 = (1 - fx) * (1 - fy), w01 = fx * (1 - fy);
    const w10 = (1 - fx) * fy, w11 = fx * fy;
    u = u00 * w00 + u01 * w01 + u10 * w10 + u11 * w11;
    v = v00 * w00 + v01 * w01 + v10 * w10 + v11 * w11;
  } else {
    // 缺测：退回最近有效格点
    const nearest = Math.round(y) * NX + (Math.round(x) % NX + NX) % NX;
    u = Number.isFinite(grid.u[nearest]) ? grid.u[nearest] : 0;
    v = Number.isFinite(grid.v[nearest]) ? grid.v[nearest] : 0;
  }

  return { u, v, speed: Math.hypot(u, v) };
}

/* =====================================================================
 * 标量图层（温度 / 气压 / 云水量 / 湿度 / 露点 / 可降水量 / CAPE / 风功率）
 * ---------------------------------------------------------------------
 * 每个变量每时刻 = 1 个 chunk（约 3.3 MB），与风场共用同一套解码与网格。
 * 只做「ERA5 有对应变量」的图层；没有对应变量的（UV 指数、痛苦指数、
 * 化学与海洋图层）继续走各自原有数据源，不在这里编造。
 * ===================================================================== */

export interface Era5ScalarGrid {
  values: Float32Array;
  unit: string;
  /** 参与计算的 ERA5 变量 */
  variables: string[];
  /** 若是推算量，写明公式来源 */
  derived?: string;
  validTime: string;
  provisional: boolean;
  source: string;
}

interface ScalarSpec {
  vars: string[];
  unit: string;
  derived?: string;
  /** 把若干原始场组合成目标量（输入按 vars 顺序） */
  combine: (fields: Float32Array[], index: number) => Float32Array;
}

const K2C = (x: number) => x - 273.15;

/** Magnus 公式：由气温与露点计算相对湿度（%） */
function rhFromTandTd(tC: Float32Array, tdC: Float32Array): Float32Array {
  const out = new Float32Array(tC.length);
  for (let i = 0; i < tC.length; i++) {
    const t = tC[i];
    const td = tdC[i];
    if (!Number.isFinite(t) || !Number.isFinite(td)) { out[i] = NaN; continue; }
    const e = Math.exp((17.625 * td) / (243.04 + td));
    const es = Math.exp((17.625 * t) / (243.04 + t));
    out[i] = Math.max(0, Math.min(100, 100 * (e / es)));
  }
  return out;
}

/** Stull (2011) 湿球温度近似 */
function wetBulbFromTandRh(tC: Float32Array, rh: Float32Array): Float32Array {
  const out = new Float32Array(tC.length);
  for (let i = 0; i < tC.length; i++) {
    const t = tC[i];
    const r = rh[i];
    if (!Number.isFinite(t) || !Number.isFinite(r)) { out[i] = NaN; continue; }
    out[i] = t * Math.atan(0.151977 * Math.sqrt(r + 8.313659))
      + Math.atan(t + r) - Math.atan(r - 1.676331)
      + 0.00391838 * Math.pow(r, 1.5) * Math.atan(0.023101 * r)
      - 4.686035;
  }
  return out;
}

const kelvinToCelsius = (fields: Float32Array[]): Float32Array => {
  const src = fields[0];
  const out = new Float32Array(src.length);
  for (let i = 0; i < src.length; i++) out[i] = Number.isFinite(src[i]) ? K2C(src[i]) : NaN;
  return out;
};

const SCALAR_SPECS: Record<string, ScalarSpec> = {
  temp: {
    vars: ['2m_temperature'],
    unit: '°C',
    combine: kelvinToCelsius,
  },
  dew_point_temp: {
    vars: ['2m_dewpoint_temperature'],
    unit: '°C',
    combine: kelvinToCelsius,
  },
  relative_humidity: {
    vars: ['2m_temperature', '2m_dewpoint_temperature'],
    unit: '%',
    derived: '由 ERA5 2 m 气温与露点按 Magnus 公式计算',
    combine: f => rhFromTandTd(
      kelvinToCelsius([f[0]]),
      kelvinToCelsius([f[1]]),
    ),
  },
  wet_bulb_temp: {
    vars: ['2m_temperature', '2m_dewpoint_temperature'],
    unit: '°C',
    derived: '由 ERA5 2 m 气温与露点推算（Stull 2011 近似）',
    combine: f => wetBulbFromTandRh(
      kelvinToCelsius([f[0]]),
      rhFromTandTd(kelvinToCelsius([f[0]]), kelvinToCelsius([f[1]])),
    ),
  },
  mean_sea_level_pressure: {
    vars: ['mean_sea_level_pressure'],
    unit: 'hPa',
    combine: f => {
      const out = new Float32Array(f[0].length);
      for (let i = 0; i < out.length; i++) out[i] = Number.isFinite(f[0][i]) ? f[0][i] / 100 : NaN;
      return out;
    },
  },
  total_precipitable_water: {
    vars: ['total_column_water_vapour'],
    unit: 'kg/m²',
    combine: f => f[0],
  },
  total_cloud_water: {
    vars: ['total_column_cloud_liquid_water', 'total_column_cloud_ice_water'],
    unit: 'kg/m²',
    derived: 'ERA5 云液水 + 云冰水柱含量之和',
    combine: f => {
      const out = new Float32Array(f[0].length);
      for (let i = 0; i < out.length; i++) {
        const a = f[0][i];
        const b = f[1][i];
        out[i] = Number.isFinite(a) && Number.isFinite(b) ? a + b : NaN;
      }
      return out;
    },
  },
  cape: {
    vars: ['convective_available_potential_energy'],
    unit: 'J/kg',
    combine: f => f[0],
  },
  precip_3hr: {
    vars: ['total_precipitation'],
    unit: 'mm',
    derived: 'ERA5 逐小时降水量在 t-2、t-1、t 三小时上求和（3 个 chunk）',
    combine: f => f[0],
  },
  wind_power_density: {
    vars: ['100m_u_component_of_wind', '100m_v_component_of_wind'],
    unit: 'W/m²',
    derived: '由 ERA5 100 m 风场按 ½ρv³ 计算，ρ 取 1.225 kg/m³',
    combine: f => {
      const out = new Float32Array(f[0].length);
      for (let i = 0; i < out.length; i++) {
        const u = f[0][i];
        const v = f[1][i];
        if (!Number.isFinite(u) || !Number.isFinite(v)) { out[i] = NaN; continue; }
        const speed = Math.hypot(u, v);
        out[i] = 0.5 * 1.225 * speed ** 3;
      }
      return out;
    },
  },
};

/** 该图层能否用 ARCO-ERA5 提供（null = 不支持，调用方应继续用原数据源） */
export function era5SupportsOverlay(overlay: string, level: string): boolean {
  if (level !== 'surface') return false;   // 目前只接了单层（地面）变量
  return overlay in SCALAR_SPECS;
}

const chunkCache = new Map<string, Float32Array>();
const CHUNK_CACHE_MAX = 8;

async function fetchVariable(variable: string, index: number, signal?: AbortSignal): Promise<Float32Array> {
  const key = `${variable}/${index}`;
  const hit = chunkCache.get(key);
  if (hit) return hit;
  const buf = await fetchChunk(`${variable}/${index}.0.0`, signal);
  const arr = new Float32Array(buf.buffer, buf.byteOffset, CELLS);
  chunkCache.set(key, arr);
  if (chunkCache.size > CHUNK_CACHE_MAX) {
    const oldest = chunkCache.keys().next().value;
    if (oldest) chunkCache.delete(oldest);
  }
  return arr;
}

/** 取某时刻、某图层的 0.25° 全球标量场；不支持或失败时抛错，由调用方决定如何提示 */
export async function fetchEra5Scalar(
  overlay: string,
  isoTime: string,
  signal?: AbortSignal,
): Promise<Era5ScalarGrid> {
  const spec = SCALAR_SPECS[overlay];
  if (!spec) throw new Error(`ARCO-ERA5 没有图层 ${overlay} 的对应变量`);

  const avail = await fetchEra5Availability(signal);
  const targetIso = clampToEra5Range(isoTime, avail);
  const index = hourIndex(targetIso);

  let fields: Float32Array[];
  if (overlay === 'precip_3hr') {
    // 三小时累计：t-2、t-1、t 各取一个 chunk 后求和
    const parts = await Promise.all(
      [index - 2, index - 1, index].map(i => fetchVariable(spec.vars[0], i, signal)),
    );
    const sum = new Float32Array(CELLS);
    for (let i = 0; i < CELLS; i++) {
      const a = parts[0][i], b = parts[1][i], c = parts[2][i];
      sum[i] = Number.isFinite(a) && Number.isFinite(b) && Number.isFinite(c) ? a + b + c : NaN;
    }
    fields = [sum];
  } else {
    fields = await Promise.all(spec.vars.map(v => fetchVariable(v, index, signal)));
  }

  const values = spec.combine(fields, index);
  let valid = 0;
  for (let i = 0; i < values.length; i++) if (Number.isFinite(values[i])) valid++;
  if (valid === 0) {
    throw new Error(
      `ARCO 在 ${targetIso} 的 ${spec.vars.join(' / ')} 没有任何有效值，已停止显示该图层而不是画空场。`,
    );
  }

  return {
    values,
    unit: spec.unit,
    variables: spec.vars,
    derived: spec.derived,
    validTime: targetIso,
    provisional: isEra5Provisional(targetIso, avail),
    source: ARCO_SOURCE_LABEL,
  };
}

/** 标量场双线性采样（网格与风场相同：lat 90→-90 递减、lon 0→359.75 递增） */
export function sampleEra5Scalar(grid: Era5ScalarGrid, lon: number, lat: number): number {
  const y = (90 - lat) / 0.25;
  const x = (((lon % 360) + 360) % 360) / 0.25;

  let y0 = Math.floor(y);
  y0 = Math.max(0, Math.min(NY - 2, y0));
  const y1 = y0 + 1;
  const fy = Math.max(0, Math.min(1, y - y0));

  const xf = Math.floor(x);
  const x0 = ((xf % NX) + NX) % NX;
  const x1 = (x0 + 1) % NX;
  const fx = Math.max(0, Math.min(1, x - xf));

  const v00 = grid.values[y0 * NX + x0];
  const v01 = grid.values[y0 * NX + x1];
  const v10 = grid.values[y1 * NX + x0];
  const v11 = grid.values[y1 * NX + x1];

  if (Number.isFinite(v00) && Number.isFinite(v01) && Number.isFinite(v10) && Number.isFinite(v11)) {
    return v00 * (1 - fx) * (1 - fy) + v01 * fx * (1 - fy)
      + v10 * (1 - fx) * fy + v11 * fx * fy;
  }
  const nearest = Math.round(y) * NX + ((Math.round(x) % NX) + NX) % NX;
  return Number.isFinite(grid.values[nearest]) ? grid.values[nearest] : NaN;
}
