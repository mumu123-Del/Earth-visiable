/** 前后端共用：物种、格点与编码定义 */

export type SpeciesKey = "du" | "ss" | "bc" | "oc" | "br" | "su" | "ni";

export interface Species {
  key: SpeciesKey;
  name: string;
  note: string;
  color: string;
  /** GEOS-FP 变量名 */
  column: string;
  fluxU: string;
  fluxV: string;
  surface: string;
  profile: string;
  /** 轨迹中使用的等效直径 (µm) 与密度 (kg/m³) */
  diameter: number;
  density: number;
  /** 背景着色参考值：柱质量 kg/m²，近地面 kg/m³ */
  columnRef: number;
  surfaceRef: number;
}

export const SPECIES: Species[] = [
  {
    key: "du", name: "沙尘", note: "荒漠起沙", color: "#c4661f",
    column: "ducmass", fluxU: "dufluxu", fluxV: "dufluxv", surface: "dusmass25", profile: "du",
    diameter: 4, density: 2600, columnRef: 7e-4, surfaceRef: 1e-7,
  },
  {
    key: "ss", name: "海盐", note: "海浪飞沫", color: "#2478b0",
    column: "sscmass", fluxU: "ssfluxu", fluxV: "ssfluxv", surface: "sssmass25", profile: "ss",
    diameter: 4, density: 1300, columnRef: 1.6e-4, surfaceRef: 4e-8,
  },
  {
    key: "bc", name: "黑碳", note: "不完全燃烧", color: "#17191b",
    column: "bccmass", fluxU: "bcfluxu", fluxV: "bcfluxv", surface: "bcsmass", profile: "bc",
    diameter: 0.15, density: 1800, columnRef: 4e-6, surfaceRef: 6e-9,
  },
  {
    key: "oc", name: "有机碳", note: "人为与生物源", color: "#5d8a22",
    column: "occmass", fluxU: "ocfluxu", fluxV: "ocfluxv", surface: "ocsmass", profile: "oc",
    diameter: 0.25, density: 1400, columnRef: 4e-5, surfaceRef: 4e-8,
  },
  {
    key: "br", name: "棕碳", note: "生物质燃烧", color: "#7d3a24",
    column: "brcmass", fluxU: "brfluxu", fluxV: "brfluxv", surface: "brsmass", profile: "br",
    diameter: 0.25, density: 1400, columnRef: 3e-5, surfaceRef: 3e-8,
  },
  {
    key: "su", name: "硫酸盐", note: "燃煤与火山", color: "#c79a00",
    column: "so4cmass", fluxU: "sufluxu", fluxV: "sufluxv", surface: "so4smass", profile: "so4",
    diameter: 0.35, density: 1700, columnRef: 2e-5, surfaceRef: 1.5e-8,
  },
  {
    key: "ni", name: "硝酸盐", note: "机动车与农业氨", color: "#c0397a",
    column: "nicmass", fluxU: "nifluxu", fluxV: "nifluxv", surface: "nismass25", profile: "ni",
    diameter: 0.4, density: 1725, columnRef: 2e-5, surfaceRef: 4e-8,
  },
];

export const NS = SPECIES.length;

/** GOCART 沙尘粒径档，直径 µm */
export const DUST_BINS = [
  { key: "d1", name: "1.5 µm", diameter: 1.46, density: 2500, color: "#e0a052" },
  { key: "d2", name: "2.8 µm", diameter: 2.8, density: 2650, color: "#d08030" },
  { key: "d3", name: "4.8 µm", diameter: 4.8, density: 2650, color: "#b75c1a" },
  { key: "d4", name: "9 µm", diameter: 9, density: 2650, color: "#8c3f10" },
  { key: "d5", name: "16 µm", diameter: 16, density: 2650, color: "#57240a" },
];

/** 质量格点 0.625° × 0.5°，输送速度格点 1.25° × 1° */
export const NX = 576;
export const NY = 361;
export const FX = 288;
export const FY = 181;
export const MASS_CELLS = NX * NY;
export const FLOW_CELLS = FX * FY;

export interface LogRange {
  min: number;
  max: number;
}
export const COLUMN_RANGE: LogRange = { min: 1e-8, max: 3e-3 };
export const SURFACE_RANGE: LogRange = { min: 1e-11, max: 3e-6 };
export const AOD_RANGE: LogRange = { min: 3e-3, max: 10 };

export function encodeLog(v: number, r: LogRange): number {
  if (!(v > r.min)) return 0;
  const q = 1 + (254 * Math.log(v / r.min)) / Math.log(r.max / r.min);
  return q > 255 ? 255 : Math.round(q);
}
export function decodeLog(q: number, r: LogRange): number {
  return q === 0 ? 0 : r.min * Math.pow(r.max / r.min, (q - 1) / 254);
}
export function logTable(r: LogRange): Float32Array {
  return Float32Array.from({ length: 256 }, (_, q) => decodeLog(q, r));
}

/** 速度用带符号平方编码：低速处分辨率更高 */
export const SPEED_MAX = 80;
export function encodeSpeed(v: number): number {
  const q = Math.sqrt(Math.min(1, Math.abs(v) / SPEED_MAX)) * 127;
  return Math.round(v < 0 ? -q : q);
}
export function decodeSpeed(q: number): number {
  const a = q / 127;
  return (q < 0 ? -1 : 1) * a * a * SPEED_MAX;
}

/** 质量格点双线性插值，在解码后的物理量上进行 */
export function sampleLog(
  data: Uint8Array, offset: number, lut: Float32Array, lat: number, lon: number,
): number {
  const fy = Math.min(NY - 1.0001, Math.max(0, (lat + 90) * 2));
  const fx = ((((lon + 180) % 360) + 360) % 360) / 0.625;
  const y = Math.floor(fy);
  const x = Math.floor(fx) % NX;
  const x1 = (x + 1) % NX;
  const ty = fy - y;
  const tx = fx - Math.floor(fx);
  const a = offset + y * NX;
  const b = a + NX;
  return (
    (lut[data[a + x]] * (1 - tx) + lut[data[a + x1]] * tx) * (1 - ty) +
    (lut[data[b + x]] * (1 - tx) + lut[data[b + x1]] * tx) * ty
  );
}

/** 标准大气：气压 hPa → 高度 m */
export function pressureToHeight(p: number): number {
  return 44330 * (1 - Math.pow(p / 1013.25, 0.19026));
}

export function wrapLon(lon: number): number {
  return ((((lon + 180) % 360) + 360) % 360) - 180;
}

/* ---------- API 类型 ---------- */

export interface FrameMeta {
  time: number; // epoch ms
  source: "analysis" | "forecast";
  run: string;
  burden: number[];
  version: number;
}
export interface IngestStatus {
  status: "running" | "ok" | "error" | "none";
  done: number;
  total: number;
  message: string | null;
  finishedAt: number | null;
}
export interface FramesResponse {
  frames: FrameMeta[];
  windRange: [number, number] | null;
  ingest: IngestStatus;
}

export type HeightChoice = "centroid" | "surface" | "925" | "850" | "700" | "500";

export interface TrajectoryPath {
  key: string;
  name: string;
  color: string;
  startPressure: number;
  /** 850 hPa 处沉降速度，m/天 */
  settling: number;
  distanceKm: number;
  /** 第一条为中心轨迹，其余为扰动成员；每点 [lat, lon(连续), hPa] */
  members: [number, number, number][][];
}
export interface TrajectoryResult {
  lat: number;
  lon: number;
  start: number;
  direction: "forward" | "backward";
  hours: number;
  requestedHours: number;
  group: "species" | "dust";
  height: HeightChoice;
  heightFallback: boolean;
  /** 每个输出点的时刻 (epoch ms) */
  times: number[];
  paths: TrajectoryPath[];
}
export interface ProfileResult {
  time: number;
  run: string;
  levels: number[];
  /** [物种][层]，µg/kg；地面以下为 null */
  values: (number | null)[][];
  centroid: (number | null)[];
}
export interface PointResult {
  lat: number;
  lon: number;
  times: number[];
  /** [物种][时次]，µg/m³ */
  surface: number[][];
  /** [物种][时次]，mg/m² */
  column: number[][];
  aod: number[];
}
export interface StationObs {
  site: string;
  lat: number;
  lon: number;
  day: string;
  aod550: number;
  angstrom: number | null;
  model: number | null;
  /** AERONET V3 质量等级：lev20（最终校准 + 质检）优先，lev15 回退 */
  level?: string;
}
export interface AeronetResponse {
  stations: StationObs[];
  stats: { n: number; r: number; bias: number } | null;
  level?: string;
}
export interface SavedItem {
  id: number;
  name: string;
  lat: number;
  lon: number;
  startTime: number;
  direction: "forward" | "backward";
}
