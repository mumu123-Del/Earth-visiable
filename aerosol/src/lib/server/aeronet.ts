import { db } from "@/db";
import { aeronetSites } from "@/db/schema";
import { desc, gte, sql } from "drizzle-orm";
import { sampleLog, type AeronetResponse, type StationObs } from "@/lib/model";
import { AOD_LUT, decodedFrames } from "./point";

const HOUR = 3600_000;
let refreshing: Promise<void> | null = null;
let lastLevel = "lev15";

type SiteRow = typeof aeronetSites.$inferInsert;

/** 拉取 AERONET V3 日均 AOD；优先 Level 2.0（最终校准 + 严格质检），不足时回退 Level 1.5 */
async function download(from: Date, to: Date, level: "lev20" | "lev15"): Promise<SiteRow[]> {
  const q = new URLSearchParams({
    year: String(from.getUTCFullYear()), month: String(from.getUTCMonth() + 1), day: String(from.getUTCDate()),
    year2: String(to.getUTCFullYear()), month2: String(to.getUTCMonth() + 1), day2: String(to.getUTCDate()),
    [level === "lev20" ? "AOD20" : "AOD15"]: "1",
    AVG: "20", if_no_html: "1",
  });
  const res = await fetch(`https://aeronet.gsfc.nasa.gov/cgi-bin/print_web_data_v3?${q}`, {
    signal: AbortSignal.timeout(60_000), cache: "no-store",
  });
  if (!res.ok) throw new Error(`AERONET HTTP ${res.status}`);
  const lines = (await res.text()).split(/\r?\n/);
  const h = lines.findIndex((l) => l.startsWith("AERONET_Site,"));
  if (h < 0) return [];
  const cols = lines[h].split(",");
  const at = (name: string) => cols.findIndex((c) => c === name);
  const ix = {
    day: at("Date(dd:mm:yyyy)"), a500: at("AOD_500nm"), a440: at("AOD_440nm"), a675: at("AOD_675nm"),
    ang: at("440-870_Angstrom_Exponent"), lat: cols.findIndex((c) => c.startsWith("Site_Latitude")),
    lon: cols.findIndex((c) => c.startsWith("Site_Longitude")), el: cols.findIndex((c) => c.startsWith("Site_Elevation")),
  };
  if (ix.day < 0 || ix.lat < 0 || ix.lon < 0) throw new Error("AERONET 返回格式异常");

  const latest = new Map<string, SiteRow>();
  for (const line of lines.slice(h + 1)) {
    const f = line.split(",");
    if (f.length < cols.length - 2 || !f[0]) continue;
    const num = (i: number) => (i >= 0 && f[i] !== "" && +f[i] > -900 ? +f[i] : null);
    const ang = num(ix.ang);
    if (ang != null && (!Number.isFinite(ang) || ang < -1 || ang > 3)) continue;
    // 500 nm 缺测时由 440 或 675 nm 按 Ångström 指数换算
    const scale = (v: number | null, wl: number, target: number) =>
      v == null || ang == null ? null : v * Math.pow(target / wl, -ang);
    const a500 = num(ix.a500) ?? scale(num(ix.a440), 440, 500) ?? scale(num(ix.a675), 675, 500);
    const lat = num(ix.lat);
    const lon = num(ix.lon);
    if (a500 == null || !Number.isFinite(a500) || a500 < 0 || a500 > 5) continue;
    if (lat == null || lon == null || lat < -90 || lat > 90 || lon < -180 || lon > 180) continue;
    const dmy = f[ix.day]?.split(":");
    if (!dmy || dmy.length !== 3) continue;
    const [d, m, y] = dmy;
    const day = `${y}-${m.padStart(2, "0")}-${d.padStart(2, "0")}`;
    if (!/^\d{4}-\d{2}-\d{2}$/.test(day)) continue;
    const el = num(ix.el);
    const prev = latest.get(f[0]);
    if (prev && prev.day > day) continue;
    latest.set(f[0], {
      site: f[0], lat, lon,
      elevation: el != null && Number.isFinite(el) ? el : null,
      day,
      aod500: a500,
      aod550: a500 * Math.pow(550 / 500, -(ang ?? 1.3)),
      angstrom: ang,
      level,
      fetchedAt: new Date(),
    });
  }
  return [...latest.values()];
}

async function refresh() {
  const from = new Date(Date.now() - 48 * HOUR);
  const to = new Date();
  let rows = await download(from, to, "lev20");
  let level = "lev20";
  // 2.0 级有数天到数周的最终校准延迟；样本不足时回退 1.5 级（已云剔除）
  if (rows.length < 10) {
    const l15 = await download(from, to, "lev15");
    if (l15.length > rows.length) {
      rows = l15;
      level = "lev15";
    }
  }
  if (!rows.length) return;
  lastLevel = level;
  await db.insert(aeronetSites).values(rows).onConflictDoUpdate({
    target: aeronetSites.site,
    set: {
      lat: sql`excluded.lat`, lon: sql`excluded.lon`, elevation: sql`excluded.elevation`, day: sql`excluded.day`,
      aod500: sql`excluded.aod500`, aod550: sql`excluded.aod550`, angstrom: sql`excluded.angstrom`,
      level: sql`excluded.level`, fetchedAt: sql`excluded.fetched_at`,
    },
  });
}

export async function aeronet(): Promise<AeronetResponse> {
  const [last] = await db.select({ at: aeronetSites.fetchedAt, level: aeronetSites.level })
    .from(aeronetSites).orderBy(desc(aeronetSites.fetchedAt)).limit(1);
  if (!last || Date.now() - last.at.getTime() > HOUR) {
    refreshing ??= refresh().finally(() => (refreshing = null));
    if (!last) await refreshing;
    else refreshing.catch(() => undefined);
  }
  const since = new Date(Date.now() - 72 * HOUR).toISOString().slice(0, 10);
  const rows = await db.select().from(aeronetSites).where(gte(aeronetSites.day, since));
  const frames = await decodedFrames();
  const byDay = new Map<string, typeof frames>();
  for (const f of frames) {
    const day = new Date(f.time).toISOString().slice(0, 10);
    byDay.set(day, [...(byDay.get(day) ?? []), f]);
  }
  const stations: StationObs[] = rows.map((r) => {
    const day = byDay.get(r.day) ?? [];
    // 光度计只在白天观测：取当地 07–17 时的模式帧求平均
    const daytime = day.filter((f) => {
      const local = (new Date(f.time).getUTCHours() + 0.5 + r.lon / 15 + 24) % 24;
      return local >= 7 && local <= 17;
    });
    const model = daytime.length
      ? daytime.reduce((s, f) => s + sampleLog(f.d.aod, 0, AOD_LUT, r.lat, r.lon), 0) / daytime.length
      : null;
    return {
      site: r.site, lat: r.lat, lon: r.lon, day: r.day, aod550: +r.aod550.toFixed(3),
      angstrom: r.angstrom == null ? null : +r.angstrom.toFixed(2),
      model: model == null ? null : +model.toFixed(3),
      level: r.level,
    };
  });
  const pairs = stations.filter((s) => s.model != null).map((s) => [s.aod550, s.model!]);
  let stats: AeronetResponse["stats"] = null;
  if (pairs.length >= 10) {
    const n = pairs.length;
    const mx = pairs.reduce((s, p) => s + p[0], 0) / n;
    const my = pairs.reduce((s, p) => s + p[1], 0) / n;
    let xy = 0;
    let xx = 0;
    let yy = 0;
    for (const [x, y] of pairs) {
      xy += (x - mx) * (y - my);
      xx += (x - mx) ** 2;
      yy += (y - my) ** 2;
    }
    stats = { n, r: +(xy / Math.sqrt(xx * yy)).toFixed(2), bias: +(my - mx).toFixed(3) };
  }
  return { stations, stats, level: last?.level ?? lastLevel };
}
