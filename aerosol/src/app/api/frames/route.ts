import { db } from "@/db";
import { aerosolFrames, windFrames } from "@/db/schema";
import type { FramesResponse } from "@/lib/model";
import { FUTURE_HOURS, PAST_HOURS, ensureFresh } from "@/lib/server/ingest";
import { fail } from "@/lib/server/http";
import { and, asc, gte, lte, max, min } from "drizzle-orm";

export const dynamic = "force-dynamic";

export async function GET() {
  try {
    const ingest = await ensureFresh();
    const now = Date.now();
    const rows = await db
      .select({
        t: aerosolFrames.validTime, source: aerosolFrames.source, run: aerosolFrames.run,
        burden: aerosolFrames.burden, u: aerosolFrames.updatedAt,
      })
      .from(aerosolFrames)
      .where(and(
        gte(aerosolFrames.validTime, new Date(now - (PAST_HOURS + 6) * 3600_000)),
        lte(aerosolFrames.validTime, new Date(now + (FUTURE_HOURS + 6) * 3600_000)),
      ))
      .orderBy(asc(aerosolFrames.validTime));
    const [w] = await db.select({ a: min(windFrames.validTime), b: max(windFrames.validTime) }).from(windFrames);
    const body: FramesResponse = {
      frames: rows.map((r) => ({
        time: r.t.getTime(), source: r.source as "analysis" | "forecast", run: r.run, burden: r.burden, version: r.u.getTime(),
      })),
      windRange: w?.a && w.b ? [w.a.getTime(), w.b.getTime()] : null,
      ingest,
    };
    return Response.json(body, { headers: { "Cache-Control": "no-store" } });
  } catch (e) {
    return fail(e, "读取数据目录失败");
  }
}
