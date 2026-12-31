import type { NextRequest } from "next/server";
import { BadRequest, fail, queryLatLon } from "@/lib/server/http";
import { pointProfile } from "@/lib/server/point";

export const dynamic = "force-dynamic";

export async function GET(req: NextRequest) {
  try {
    const { lat, lon } = queryLatLon(req);
    const time = Number(req.nextUrl.searchParams.get("time"));
    if (!Number.isFinite(time) || Math.abs(time - Date.now()) > 10 * 86400_000) throw new BadRequest("时间无效");
    return Response.json(await pointProfile(lat, lon, time));
  } catch (e) {
    return fail(e, "暂时无法从 NASA 取得该点的垂直廓线");
  }
}
