/** NASA NCCS OPeNDAP (GrADS Data Server) 的 DAP2 二进制客户端 */

const ROOT = "https://opendap.nccs.nasa.gov/dods/GEOS-5/fp/0.25_deg";
const HOUR = 3600_000;

/** GrADS 时间轴为 “days since 1-1-1”，与 Unix 日序相差 719164 天 */
const GRADS_EPOCH_DAYS = 719164;
export const gradsDaysToMs = (d: number) =>
  Math.round(((d - GRADS_EPOCH_DAYS) * 86400_000) / 60_000) * 60_000;

/* 对上游的并发限制 */
const MAX_CONCURRENT = 6;
let active = 0;
const waiting: (() => void)[] = [];
async function slot<T>(fn: () => Promise<T>): Promise<T> {
  if (active >= MAX_CONCURRENT) await new Promise<void>((r) => waiting.push(r));
  else active++;
  try {
    return await fn();
  } finally {
    const next = waiting.shift();
    if (next) next();
    else active--;
  }
}

async function get(url: string, timeoutMs: number): Promise<Buffer> {
  const res = await fetch(url, { signal: AbortSignal.timeout(timeoutMs), cache: "no-store" });
  if (!res.ok) throw new Error(`NASA OPeNDAP HTTP ${res.status}`);
  return Buffer.from(await res.arrayBuffer());
}

export interface TimeAxis {
  path: string;
  run: string;
  start: number;
  step: number;
  size: number;
}
export const axisEnd = (a: TimeAxis) => a.start + (a.size - 1) * a.step;

const MONTHS = ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"];

/** 解析 “01:30z27feb2026” / “00z01dec2017” */
function parseGradsTime(s: string): number {
  const m = /^(\d{1,2})(?::(\d{2}))?z(\d{1,2})([a-z]{3})(\d{4})$/i.exec(s.trim());
  if (!m) throw new Error(`无法解析时间 ${s}`);
  return Date.UTC(+m[5], MONTHS.indexOf(m[4].toLowerCase()), +m[3], +m[1], +(m[2] ?? 0));
}

export async function readAxis(path: string, run: string): Promise<TimeAxis> {
  const text = (await slot(() => get(`${ROOT}/${path}.das`, 45_000))).toString("latin1");
  const block = /\btime\s*\{([\s\S]*?)\}/.exec(text)?.[1];
  const size = /grads_size\s+"(\d+)"/.exec(block ?? "")?.[1];
  const min = /grads_min\s+"([^"]+)"/.exec(block ?? "")?.[1];
  if (!size || !min) throw new Error(`数据集 ${path} 没有可用的时间轴`);
  return { path, run, start: parseGradsTime(min), step: 3 * HOUR, size: +size };
}

/** 列出某个预报集合的起报时次，由新到旧 */
export async function listRuns(collection: string): Promise<string[]> {
  const text = (await slot(() => get(`${ROOT}/fcast/${collection}`, 45_000))).toString("latin1");
  const runs = new Set<string>();
  for (const m of text.matchAll(new RegExp(`${collection}\\.(\\d{8}_\\d{2})`, "g"))) runs.add(m[1]);
  return [...runs].sort().reverse();
}

export interface DodsVar {
  name: string;
  dims: number[];
  data: Float32Array;
  maps: Record<string, Float64Array>;
}

/** 解析 DAP2 响应中的 Grid 变量（XDR 大端） */
function parseDods(buf: Buffer): Record<string, DodsVar> {
  const marker = buf.indexOf("Data:\n");
  if (marker < 0) {
    throw new Error("NASA OPeNDAP 返回了错误页：" + buf.toString("latin1", 0, 300).replace(/<[^>]*>|\s+/g, " ").trim());
  }
  const header = buf.toString("latin1", 0, marker);
  let pos = marker + 6;
  const readArray = (count: number, bytes: 4 | 8) => {
    const n = buf.readUInt32BE(pos);
    if (n !== count || pos + 8 + n * bytes > buf.length) throw new Error("NASA OPeNDAP 响应不完整");
    pos += 8;
    const part = Buffer.from(buf.subarray(pos, pos + n * bytes));
    pos += n * bytes;
    if (bytes === 4) {
      part.swap32();
      return new Float32Array(part.buffer, part.byteOffset, n);
    }
    part.swap64();
    return new Float64Array(part.buffer.slice(part.byteOffset, part.byteOffset + n * 8));
  };
  const out: Record<string, DodsVar> = {};
  for (const g of header.matchAll(/Grid\s*\{\s*ARRAY:\s*Float32 (\w+)((?:\[[^\]]+\])+);\s*MAPS:([\s\S]*?)\}\s*\w+;/gi)) {
    const dims = [...g[2].matchAll(/=\s*(\d+)/g)].map((d) => +d[1]);
    const data = readArray(dims.reduce((a, b) => a * b, 1), 4) as Float32Array;
    const maps: Record<string, Float64Array> = {};
    for (const m of g[3].matchAll(/Float64 (\w+)\[\w+ = (\d+)\]/g)) {
      maps[m[1]] = readArray(+m[2], 8) as Float64Array;
    }
    out[g[1]] = { name: g[1], dims, data, maps };
  }
  return out;
}

export async function fetchVars(
  path: string, vars: string[], constraint: string, timeoutMs = 120_000,
): Promise<Record<string, DodsVar>> {
  const query = encodeURIComponent(vars.map((v) => v + constraint).join(",")).replace(/%2C/g, ",").replace(/%3A/g, ":");
  let last: unknown;
  for (let attempt = 0; attempt < 3; attempt++) {
    try {
      const parsed = parseDods(await slot(() => get(`${ROOT}/${path}.dods?${query}`, timeoutMs)));
      for (const v of vars) if (!parsed[v]) throw new Error(`响应缺少变量 ${v}`);
      return parsed;
    } catch (e) {
      last = e;
      await new Promise((r) => setTimeout(r, 1200 * (attempt + 1)));
    }
  }
  throw last;
}
