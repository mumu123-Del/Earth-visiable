import type { NextRequest } from "next/server";
import { fail, queryLatLon } from "@/lib/server/http";
import { pointSeries } from "@/lib/server/point";

export const dynamic = "force-dynamic";

export async function GET(req: NextRequest) {
  try {
    const { lat, lon } = queryLatLon(req);
    return Response.json(await pointSeries(lat, lon));
  } catch (e) {
    return fail(e, "读取该点时间序列失败");
  }
}
