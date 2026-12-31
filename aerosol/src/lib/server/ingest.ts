import { db } from "@/db";
import { aerosolFrames, ingestRuns, windFrames } from "@/db/schema";
import { desc, eq, lt } from "drizzle-orm";
import { promisify } from "node:util";
import { gzip as gzipCb } from "node:zlib";
import {
  AOD_RANGE, COLUMN_RANGE, FLOW_CELLS, FX, FY, MASS_CELLS, NS, NX, NY, SPECIES, SURFACE_RANGE,
  encodeLog, encodeSpeed, type IngestStatus, type LogRange,
} from "@/lib/model";
import { axisEnd, fetchVars, gradsDaysToMs, listRuns, readAxis, type TimeAxis } from "./dods";
import { WIND_CELLS, WIND_LEVELS } from "./winds";

const gzip = promisify(gzipCb);
const HOUR = 3600_000;
const STEP = 3 * HOUR;
export const PAST_HOURS = 48;
export const FUTURE_HOURS = 24;
const REFRESH_AFTER = 3 * HOUR;
const RETRY_AFTER = 5 * 60_000;
const STALE_HEARTBEAT = 4 * 60_000;
const CHUNK = 4;

type Source = "analysis" | "forecast";
interface Job {
  axis: TimeAxis;
  source: Source;
  times: number[];
}

const runStart = (r: string) => Date.UTC(+r.slice(0, 4), +r.slice(4, 6) - 1, +r.slice(6, 8), +r.slice(9, 11));

/**
 * 为每个时次选择来源。
 * - 风场：同化场优先，未覆盖的时次用最新预报。
 * - 气溶胶：同化集合的历史目录缺棕碳变量，因此统一取自各次起报；
 *   选最近一次覆盖该时刻的起报，过去的时次距同化分析都不超过 6 小时。
 */
async function planJobs(
  collection: string, wanted: number[], existing: Map<number, { run: string }>, useAssim: boolean,
): Promise<Job[]> {
  const pick = new Map<number, { axis: TimeAxis; source: Source }>();
  let missing = [...wanted];
  if (useAssim) {
    const axis = await readAxis(`assim/${collection}`, "assim");
    missing = missing.filter((t) => {
      if (t < axis.start || t > axisEnd(axis)) return true;
      pick.set(t, { axis, source: "analysis" });
      return false;
    });
  }
  if (missing.length) {
    for (const run of (await listRuns(collection)).slice(0, 14)) {
      if (!missing.length) break;
      // 起报集合的首个时次最早为起报前 1.5 小时，早于它的时次不可能被覆盖
      if (missing.every((t) => t < runStart(run) - 1.5 * HOUR)) continue;
      try {
        const axis = await readAxis(`fcast/${collection}/${collection}.${run}`, run);
        missing = missing.filter((t) => {
          if (t < axis.start || t > axisEnd(axis)) return true;
          pick.set(t, { axis, source: t - runStart(run) < 6 * HOUR ? "analysis" : "forecast" });
          return false;
        });
      } catch {
        /* 该起报时次尚未就绪，继续向前找 */
      }
    }
  }
  const jobs: Job[] = [];
  for (const t of wanted) {
    const p = pick.get(t);
    if (!p || existing.get(t)?.run === p.axis.run) continue;
    const last = jobs[jobs.length - 1];
    if (
      last && last.axis === p.axis && last.source === p.source && last.times.length < CHUNK &&
      last.times[last.times.length - 1] + STEP === t
    ) {
      last.times.push(t);
    } else {
      jobs.push({ axis: p.axis, source: p.source, times: [t] });
    }
  }
  return jobs;
}

const FETCH_ATTEMPTS = 8;

/**
 * 按时刻（而非固定下标）取数，并用响应自带的时间轴逐一核对。上游有两种已知异常：
 * - 重建数据集索引后下标整体平移：所有时刻都对不上，重读时间轴再取；
 * - 个别后端的时间坐标偶发损坏（同一请求约 1/3 概率返回坏值）：直接重取。
 * 数值超出物理上限的响应同样丢弃重取，绝不入库。
 */
async function fetchTimed(job: Job, name: string, space: string, limit: number) {
  let reason = "";
  for (let attempt = 0; attempt < FETCH_ATTEMPTS; attempt++) {
    const i = Math.round((job.times[0] - job.axis.start) / job.axis.step);
    let matched = 0;
    if (i >= 0 && i + job.times.length <= job.axis.size) {
      const v = (await fetchVars(job.axis.path, [name], `[${i}:${i + job.times.length - 1}]${space}`))[name];
      matched = job.times.filter((t, n) => Math.abs(gradsDaysToMs(v.maps.time[n]) - t) < 10 * 60_000).length;
      if (matched === job.times.length) {
        if (v.data.some((x) => Number.isNaN(x))) reason = "数值含 NaN";
        else if (v.data.every((x) => x > FILL)) reason = "响应全部为缺测填充值";
        else if (!v.data.every((x) => Math.abs(x) <= limit || (x > FILL && x < 1e16))) reason = "数值超出物理上限";
        else return v;
      } else reason = "时间坐标与请求不符";
    } else reason = "时次不在上游时间轴内";
    if (matched === 0) job.axis = await readAxis(job.axis.path, job.axis.run);
  }
  throw new Error(`${name} 连续 ${FETCH_ATTEMPTS} 次未通过校验（${reason}），已放弃该批数据`);
}

const FILL = 1e14;

function encodeField(src: Float32Array, from: number, out: Uint8Array, at: number, r: LogRange) {
  for (let i = 0; i < MASS_CELLS; i++) {
    const v = src[from + i];
    out[at + i] = v > FILL ? 0 : encodeLog(v, r);
  }
}

const AREA_WEIGHT = (() => {
  const raw = Array.from({ length: NY }, (_, j) => Math.max(0, Math.cos(((j / 2 - 90) * Math.PI) / 180)));
  const sum = raw.reduce((a, b) => a + b, 0) * NX;
  const earth = 4 * Math.PI * 6.371e6 ** 2;
  return raw.map((w) => (w / sum) * earth);
})();

async function runAerosolJob(job: Job, tick: () => void) {
  const fine = "[0:2:720][0:2:1151]";
  const coarse = "[0:4:720][0:4:1151]";
  const one = async (name: string, c: string, limit: number) => {
    const v = await fetchTimed(job, name, c, limit);
    tick();
    return v.data;
  };
  const [columns, surfaces, us, vs, aod] = await Promise.all([
    Promise.all(SPECIES.map((s) => one(s.column, fine, 1))),
    Promise.all(SPECIES.map((s) => one(s.surface, fine, 1))),
    Promise.all(SPECIES.map((s) => one(s.fluxU, coarse, 100))),
    Promise.all(SPECIES.map((s) => one(s.fluxV, coarse, 100))),
    one("totexttau", fine, 100),
  ]);

  for (let n = 0; n < job.times.length; n++) {
    const flow = new Uint8Array(NS * MASS_CELLS + NS * 2 * FLOW_CELLS);
    const speed = new Int8Array(flow.buffer, NS * MASS_CELLS);
    const surface = new Uint8Array(NS * MASS_CELLS);
    const aodOut = new Uint8Array(MASS_CELLS);
    const burden: number[] = [];
    for (let k = 0; k < NS; k++) {
      const col = columns[k];
      const base = n * MASS_CELLS;
      encodeField(col, base, flow, k * MASS_CELLS, COLUMN_RANGE);
      encodeField(surfaces[k], base, surface, k * MASS_CELLS, SURFACE_RANGE);
      let total = 0;
      for (let j = 0; j < NY; j++) {
        let row = 0;
        for (let i = 0; i < NX; i++) {
          const m = col[base + j * NX + i];
          if (m < FILL) row += m;
        }
        total += row * AREA_WEIGHT[j];
      }
      burden.push(+(total / 1e9).toPrecision(4)); // kg → Tg
      // 质量通量 ÷ 柱质量 = 该物种的质量加权输送速度
      const fb = n * FLOW_CELLS;
      const uo = k * 2 * FLOW_CELLS;
      for (let j = 0; j < FY; j++) {
        for (let i = 0; i < FX; i++) {
          const c = j * FX + i;
          const m = col[base + j * 2 * NX + i * 2];
          const fu = us[k][fb + c];
          const fv = vs[k][fb + c];
          if (m > 1e-12 && m < FILL && Math.abs(fu) < FILL && Math.abs(fv) < FILL) {
            speed[uo + c] = encodeSpeed(fu / m);
            speed[uo + FLOW_CELLS + c] = encodeSpeed(fv / m);
          }
        }
      }
    }
    encodeField(aod, n * MASS_CELLS, aodOut, 0, AOD_RANGE);
    const [f, s, a] = await Promise.all([gzip(flow), gzip(surface), gzip(aodOut)]);
    const row = {
      source: job.source, run: job.axis.run, flow: f, surface: s, aod: a, burden, updatedAt: new Date(),
    };
    await db.insert(aerosolFrames)
      .values({ validTime: new Date(job.times[n]), ...row })
      .onConflictDoUpdate({ target: aerosolFrames.validTime, set: row });
  }
}

async function runWindJob(job: Job, tick: () => void) {
  const c3 = "[0:3:21][0:4:720][0:4:1151]";
  const get = async (name: string, c: string, limit: number) => {
    const v = await fetchTimed(job, name, c, limit);
    if (name === "u" && WIND_LEVELS.some((p, i) => Math.abs(v.maps.lev[i] - p) > 0.5)) {
      throw new Error("上游气压层与预期不符");
    }
    tick();
    return v.data;
  };
  const [u, v, w, ps] = await Promise.all([
    get("u", c3, 250), get("v", c3, 250), get("omega", c3, 200), get("ps", "[0:4:720][0:4:1151]", 120_000),
  ]);
  const NL = WIND_LEVELS.length;
  const q = (x: number) => Math.max(-32767, Math.min(32767, Math.round(x)));
  for (let n = 0; n < job.times.length; n++) {
    const out = new Int16Array(WIND_CELLS * (NL * 3 + 1));
    const base = n * NL * WIND_CELLS;
    for (let i = 0; i < WIND_CELLS; i++) {
      // 自上而下：地形以下的缺测层沿用其上最近一层的水平风，垂直速度置零
      for (let l = NL - 1; l >= 0; l--) {
        const s = base + l * WIND_CELLS + i;
        const o = l * WIND_CELLS + i;
        const below = u[s] > FILL || v[s] > FILL || w[s] > FILL;
        out[o] = below ? (l < NL - 1 ? out[o + WIND_CELLS] : 0) : q(u[s] * 100);
        out[NL * WIND_CELLS + o] = below ? (l < NL - 1 ? out[NL * WIND_CELLS + o + WIND_CELLS] : 0) : q(v[s] * 100);
        out[2 * NL * WIND_CELLS + o] = below ? 0 : q(w[s] * 2000);
      }
      out[3 * NL * WIND_CELLS + i] = q(ps[n * WIND_CELLS + i] / 10); // Pa → 0.1 hPa
    }
    const row = {
      source: job.source, run: job.axis.run, updatedAt: new Date(),
      payload: await gzip(Buffer.from(out.buffer), { level: 4 }),
    };
    await db.insert(windFrames)
      .values({ validTime: new Date(job.times[n]), ...row })
      .onConflictDoUpdate({ target: windFrames.validTime, set: row });
  }
}

const range = (from: number, to: number, offset: number) => {
  const out: number[] = [];
  for (let t = Math.ceil((from - offset) / STEP) * STEP + offset; t <= to; t += STEP) out.push(t);
  return out;
};

async function ingest(runId: number) {
  const now = Date.now();
  const from = now - PAST_HOURS * HOUR;
  const to = now + FUTURE_HOURS * HOUR;
  const [haveAer, haveWind] = await Promise.all([
    db.select({ t: aerosolFrames.validTime, run: aerosolFrames.run }).from(aerosolFrames),
    db.select({ t: windFrames.validTime, run: windFrames.run }).from(windFrames),
  ]);
  const index = (rows: { t: Date; run: string }[]) => new Map(rows.map((r) => [r.t.getTime(), r]));
  // 气溶胶诊断量是 3 小时平均，中心在 01:30、04:30 …；风场为 00、03 … 瞬时值
  const [aerJobs, windJobs] = await Promise.all([
    planJobs("tavg3_2d_aer_Nx", range(from, to, 1.5 * HOUR), index(haveAer), false),
    planJobs("inst3_3d_asm_Np", range(from - STEP, to + STEP, 0), index(haveWind), true),
  ]);

  const perAer = NS * 4 + 1;
  const total = aerJobs.length * perAer + windJobs.length * 4;
  let done = 0;
  let writing = Promise.resolve();
  const report = (extra: Partial<typeof ingestRuns.$inferInsert> = {}) => {
    writing = writing
      .then(async () => {
        await db.update(ingestRuns).set({ done, total, heartbeatAt: new Date(), ...extra }).where(eq(ingestRuns.id, runId));
      })
      .catch(() => undefined);
    return writing;
  };
  await report();
  const tick = () => {
    done++;
    void report();
  };

  // 离当前时刻最近的批次先下载，界面可以尽早开始播放
  const near = (j: Job) => Math.min(...j.times.map((t) => Math.abs(t - now)));
  const tasks = [
    ...aerJobs.map((j) => ({ d: near(j), run: () => runAerosolJob(j, tick) })),
    ...windJobs.map((j) => ({ d: near(j) + 6 * HOUR, run: () => runWindJob(j, tick) })),
  ].sort((a, b) => a.d - b.d);

  const errors: string[] = [];
  const worker = async () => {
    for (let task = tasks.shift(); task; task = tasks.shift()) {
      try {
        await task.run();
      } catch (e) {
        errors.push(e instanceof Error ? e.message : String(e));
      }
    }
  };
  await Promise.all([worker(), worker()]);

  const cutoff = new Date(from - 2 * STEP);
  await db.delete(aerosolFrames).where(lt(aerosolFrames.validTime, cutoff));
  await db.delete(windFrames).where(lt(windFrames.validTime, cutoff));
  await report({
    status: errors.length ? "error" : "ok",
    finishedAt: new Date(),
    message: errors.length ? `${errors.length} 批数据下载失败：${errors[0]}` : null,
  });
}

const g = globalThis as typeof globalThis & { __aerosolIngest?: Promise<void> };

/** 数据过期时在后台启动一次更新；重复调用是安全的 */
export async function ensureFresh(): Promise<IngestStatus> {
  const [last] = await db.select().from(ingestRuns).orderBy(desc(ingestRuns.id)).limit(1);
  const now = Date.now();
  const alive = last?.status === "running" && now - last.heartbeatAt.getTime() < STALE_HEARTBEAT;
  const wait = last?.status === "ok" ? REFRESH_AFTER : last?.status === "error" ? RETRY_AFTER : 0;
  const due = !last || (!alive && now - (last.finishedAt ?? last.heartbeatAt).getTime() > wait);
  if (due && !g.__aerosolIngest) {
    g.__aerosolIngest = (async () => {
      const [row] = await db.insert(ingestRuns).values({ status: "running" }).returning({ id: ingestRuns.id });
      try {
        await ingest(row.id);
      } catch (e) {
        await db.update(ingestRuns)
          .set({ status: "error", finishedAt: new Date(), message: e instanceof Error ? e.message : String(e) })
          .where(eq(ingestRuns.id, row.id));
      }
    })()
      .catch(() => undefined)
      .finally(() => {
        g.__aerosolIngest = undefined;
      });
    return { status: "running", done: 0, total: 0, message: null, finishedAt: last?.finishedAt?.getTime() ?? null };
  }
  if (!last) return { status: "running", done: 0, total: 0, message: null, finishedAt: null };
  return {
    status: last.status as IngestStatus["status"],
    done: last.done,
    total: last.total,
    message: last.message,
    finishedAt: last.finishedAt?.getTime() ?? null,
  };
}
