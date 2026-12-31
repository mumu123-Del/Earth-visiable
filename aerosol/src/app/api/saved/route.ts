import { db } from "@/db";
import { savedTrajectories } from "@/db/schema";
import type { SavedItem, TrajectoryResult } from "@/lib/model";
import { BadRequest, fail, latLon } from "@/lib/server/http";
import { desc } from "drizzle-orm";

export const dynamic = "force-dynamic";

export async function GET() {
  try {
    const rows = await db
      .select({
        id: savedTrajectories.id, name: savedTrajectories.name, lat: savedTrajectories.lat, lon: savedTrajectories.lon,
        startTime: savedTrajectories.startTime, direction: savedTrajectories.direction,
      })
      .from(savedTrajectories)
      .orderBy(desc(savedTrajectories.id))
      .limit(50);
    return Response.json(rows.map((r) => ({ ...r, startTime: r.startTime.getTime() })) as SavedItem[]);
  } catch (e) {
    return fail(e, "读取已保存路径失败");
  }
}

export async function POST(req: Request) {
  try {
    const text = await req.text();
    if (text.length > 2_000_000) throw new BadRequest("内容过大");
    let b: { name?: unknown; result?: TrajectoryResult };
    try {
      b = JSON.parse(text);
    } catch {
      throw new BadRequest("请求内容无效");
    }
    const r = b?.result;
    if (!r || !Array.isArray(r.paths) || !Array.isArray(r.times) || !Number.isFinite(r.start)) throw new BadRequest("路径内容无效");
    const { lat, lon } = latLon(r.lat, r.lon);
    const name = String(b.name ?? "").trim().slice(0, 60) || `${lat.toFixed(2)}, ${lon.toFixed(2)}`;
    const [row] = await db
      .insert(savedTrajectories)
      .values({ name, lat, lon, startTime: new Date(r.start), direction: r.direction === "forward" ? "forward" : "backward", result: r })
      .returning({ id: savedTrajectories.id });
    return Response.json({ id: row.id }, { status: 201 });
  } catch (e) {
    return fail(e, "保存失败");
  }
}
