import { db } from "@/db";
import { aerosolFrames, aeronetSites, ingestRuns, windFrames } from "@/db/schema";
import { desc, sql } from "drizzle-orm";

export const dynamic = "force-dynamic";

export const DATA_PROVENANCE = {
  aerosol: {
    provider: "NASA GMAO",
    dataset: "GEOS-FP 0.25° × 0.3125° (tavg3_2d_aer_Nx, GOCART)",
    access: "NASA NCCS OPeNDAP / GrADS Data Server",
    url: "https://opendap.nccs.nasa.gov/dods/GEOS-5/fp/0.25_deg",
    variables: "7 类气溶胶柱质量、地表浓度、质量通量、550 nm 光学厚度",
    resolution: "原始 0.25° × 0.3125°，展示抽稀至 0.5° × 0.625° / 1° × 1.25°",
  },
  wind: {
    provider: "NASA GMAO",
    dataset: "GEOS-FP 3 小时瞬时三维风场 (inst3_3d_asm_Np)",
    access: "NASA NCCS OPeNDAP / GrADS Data Server",
    url: "https://opendap.nccs.nasa.gov/dods/GEOS-5/fp/0.25_deg",
    variables: "u / v / omega（8 层）+ 地面气压",
    resolution: "原始 0.25° × 0.3125°，展示抽稀至 2° × 2.5°",
  },
  stations: {
    provider: "NASA Goddard / AERONET",
    dataset: "AERONET Version 3 日均 AOD（Level 2.0 优先，1.5 回退）",
    access: "AERONET v3 print_web_data_v3",
    url: "https://aeronet.gsfc.nasa.gov/",
    variables: "AOD 500/550 nm、440–870 Ångström 指数",
    resolution: "地面站点直射太阳观测",
  },
} as const;

export async function GET() {
  try {
    const [aerStats] = await db.select({
      count: sql<number>`count(*)::int`,
      min: sql<string>`min(valid_time)`,
      max: sql<string>`max(valid_time)`,
    }).from(aerosolFrames);
    const [windStats] = await db.select({
      count: sql<number>`count(*)::int`,
      min: sql<string>`min(valid_time)`,
      max: sql<string>`max(valid_time)`,
    }).from(windFrames);
    const [siteStats] = await db.select({
      count: sql<number>`count(*)::int`,
      level: sql<string>`mode() within group (order by level)`,
    }).from(aeronetSites);
    const [lastRun] = await db.select().from(ingestRuns).orderBy(desc(ingestRuns.id)).limit(1);
    return Response.json({
      ok: true,
      provenance: DATA_PROVENANCE,
      coverage: {
        aerosol: { frames: aerStats?.count ?? 0, from: aerStats?.min ?? null, to: aerStats?.max ?? null },
        wind: { frames: windStats?.count ?? 0, from: windStats?.min ?? null, to: windStats?.max ?? null },
        stations: { sites: siteStats?.count ?? 0, level: siteStats?.level ?? null },
      },
      ingest: lastRun
        ? { status: lastRun.status, done: lastRun.done, total: lastRun.total, finishedAt: lastRun.finishedAt, message: lastRun.message }
        : null,
    });
  } catch {
    return Response.json({ ok: false }, { status: 500 });
  }
}
