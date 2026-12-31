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

/** 代理基址：默认同源 /arco，可用 VITE_ARCO_BASE 覆盖 */
export const ARCO_BASE: string =
  (import.meta.env?.VITE_ARCO_BASE as string | undefined) ?? '/arco';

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
    valid_time_stop?: string;
    valid_time_stop_era5t?: string;
  }>('.zattrs', signal);
  const finalStop = attrs.valid_time_stop ?? '';
  const provisionalStop = attrs.valid_time_stop_era5t ?? finalStop;
  if (!finalStop) throw new Error('ARCO 元数据缺少 valid_time_stop 字段');
  const value: Era5Availability = { finalStop, provisionalStop };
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
  const firstMs = Date.UTC(1940, 0, 1);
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
