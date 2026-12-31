import type { HeightChoice, ProfileResult } from "@/lib/model";
import { wrapLon } from "@/lib/model";
import { BadRequest, fail, latLon } from "@/lib/server/http";
import { pointProfile } from "@/lib/server/point";
import { computeTrajectories } from "@/lib/server/trajectory";

export const dynamic = "force-dynamic";

const HEIGHTS: HeightChoice[] = ["centroid", "surface", "925", "850", "700", "500"];

export async function POST(req: Request) {
  try {
    const b = (await req.json().catch(() => null)) as Record<string, unknown> | null;
    if (!b) throw new BadRequest("请求内容无效");
    const { lat, lon } = latLon(b.lat, b.lon);
    const start = Number(b.start);
    const hours = Math.round(Number(b.hours));
    if (!Number.isFinite(start) || Math.abs(start - Date.now()) > 10 * 86400_000) throw new BadRequest("起始时间无效");
    if (!(hours >= 1 && hours <= 72)) throw new BadRequest("时长需在 1–72 小时之间");
    const height = HEIGHTS.includes(b.height as HeightChoice) ? (b.height as HeightChoice) : "centroid";
    let profile: ProfileResult | null = null;
    if (height === "centroid") profile = await pointProfile(lat, lon, start).catch(() => null);
    const result = await computeTrajectories({
      lat, lon: wrapLon(lon), start, hours, height, profile,
      direction: b.direction === "forward" ? "forward" : "backward",
      group: b.group === "dust" ? "dust" : "species",
    });
    if (!result) {
      return Response.json({ error: "所选时刻的三维风场尚未就绪，请换一个时刻或稍后再试" }, { status: 409 });
    }
    return Response.json(result);
  } catch (e) {
    return fail(e, "路径计算失败");
  }
}
