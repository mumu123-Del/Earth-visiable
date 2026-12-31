import { db } from "@/db";
import { aerosolFrames, profileCache } from "@/db/schema";
import { asc, eq, inArray, lt } from "drizzle-orm";
import { gunzipSync } from "node:zlib";
import {
  AOD_RANGE, COLUMN_RANGE, MASS_CELLS, NS, SPECIES, SURFACE_RANGE, logTable, sampleLog, wrapLon,
  type PointResult, type ProfileResult,
} from "@/lib/model";
import { axisEnd, fetchVars, listRuns, readAxis } from "./dods";

interface Decoded {
  stamp: number;
  column: Uint8Array;
  surface: Uint8Array;
  aod: Uint8Array;
}
const cache = new Map<number, Decoded>();

/** 取全部已入库帧的解码格点（进程内缓存） */
export async function decodedFrames(): Promise<{ time: number; d: Decoded }[]> {
  const rows = await db
    .select({ t: aerosolFrames.validTime, u: aerosolFrames.updatedAt })
    .from(aerosolFrames)
    .orderBy(asc(aerosolFrames.validTime));
  const live = new Set(rows.map((r) => r.t.getTime()));
  for (const t of cache.keys()) if (!live.has(t)) cache.delete(t);
  const need = rows.filter((r) => cache.get(r.t.getTime())?.stamp !== r.u.getTime());
  for (let i = 0; i < need.length; i += 4) {
    const batch = await db
      .select()
      .from(aerosolFrames)
      .where(inArray(aerosolFrames.validTime, need.slice(i, i + 4).map((r) => r.t)));
    for (const b of batch) {
      cache.set(b.validTime.getTime(), {
        stamp: b.updatedAt.getTime(),
        column: Uint8Array.from(gunzipSync(b.flow).subarray(0, NS * MASS_CELLS)),
        surface: Uint8Array.from(gunzipSync(b.surface)),
        aod: Uint8Array.from(gunzipSync(b.aod)),
      });
    }
  }
  return [...live].filter((t) => cache.has(t)).map((time) => ({ time, d: cache.get(time)! }));
}

const COLUMN_LUT = logTable(COLUMN_RANGE);
const SURFACE_LUT = logTable(SURFACE_RANGE);
export const AOD_LUT = logTable(AOD_RANGE);

export async function pointSeries(lat: number, lon: number): Promise<PointResult> {
  const frames = await decodedFrames();
  const series = (pick: "column" | "surface", lut: Float32Array, scale: number) =>
    SPECIES.map((_, k) =>
      frames.map((f) => +(sampleLog(f.d[pick], k * MASS_CELLS, lut, lat, lon) * scale).toPrecision(4)),
    );
  return {
    lat,
    lon,
    times: frames.map((f) => f.time),
    surface: series("surface", SURFACE_LUT, 1e9),
    column: series("column", COLUMN_LUT, 1e6),
    aod: frames.map((f) => +sampleLog(f.d.aod, 0, AOD_LUT, lat, lon).toFixed(3)),
  };
}

const COLLECTION = "inst3_3d_aer_Np";
let runList: { at: number; runs: Promise<string[]> } | null = null;

/** 最接近给定时刻的三维分物种垂直廓线，直接向 NASA 查询单点并缓存 */
export async function pointProfile(lat: number, lon: number, time: number): Promise<ProfileResult> {
  const j = Math.round((lat + 90) * 4);
  const i = Math.round((wrapLon(lon) + 180) / 0.3125) % 1152;
  if (!runList || Date.now() - runList.at > 30 * 60_000) {
    const runs = listRuns(COLLECTION);
    runList = { at: Date.now(), runs };
    runs.catch(() => (runList = null));
  }
  const runs = await runList.runs;
  const runTime = (r: string) => Date.UTC(+r.slice(0, 4), +r.slice(4, 6) - 1, +r.slice(6, 8), +r.slice(9, 11));
  // 起报时次最接近（且不晚于）目标时刻的一次预报，预报时效最短
  const run = runs.find((r) => runTime(r) <= time) ?? runs[runs.length - 1];
  if (!run) throw new Error("NASA 当前没有可用的三维气溶胶预报");
  const step = Math.max(0, Math.round((time - runTime(run)) / (3 * 3600_000)));
  const key = `${run}:${step}:${j}:${i}`;
  const [hit] = await db.select().from(profileCache).where(eq(profileCache.key, key));
  if (hit) return hit.payload as ProfileResult;

  const path = `fcast/${COLLECTION}/${COLLECTION}.${run}`;
  let index = step;
  if (step > 0) {
    const axis = await readAxis(path, run);
    index = Math.max(0, Math.min(axis.size - 1, Math.round((time - axis.start) / axis.step)));
    if (time > axisEnd(axis) + 3 * 3600_000) throw new Error("该时刻超出三维气溶胶预报范围");
  }
  const vars = await fetchVars(path, SPECIES.map((s) => s.profile), `[${index}][0:17][${j}][${i}]`, 30_000);
  const levels = [...vars[SPECIES[0].profile].maps.lev];
  const values = SPECIES.map((s) =>
    [...vars[s.profile].data].map((v) => (v > 1e14 ? null : +(v * 1e9).toPrecision(4))),
  );
  // 质量中心：以 Δp 加权的平均气压
  const thickness = levels.map((p, l) => {
    const lo = l === 0 ? p : (levels[l - 1] + p) / 2;
    const hi = l === levels.length - 1 ? p : (levels[l + 1] + p) / 2;
    return Math.max(1, lo - hi);
  });
  const centroid = values.map((col) => {
    let m = 0;
    let mp = 0;
    col.forEach((v, l) => {
      if (v == null) return;
      m += v * thickness[l];
      mp += v * thickness[l] * levels[l];
    });
    return m > 0 ? Math.round(mp / m) : null;
  });
  const result: ProfileResult = { time: runTime(run) + index * 3 * 3600_000, run, levels, values, centroid };
  await db.insert(profileCache).values({ key, payload: result }).onConflictDoNothing();
  await db.delete(profileCache).where(lt(profileCache.createdAt, new Date(Date.now() - 5 * 86400_000)));
  return result;
}
