import { db } from "@/db";
import { aerosolFrames } from "@/db/schema";
import { fail } from "@/lib/server/http";
import { eq } from "drizzle-orm";

export const dynamic = "force-dynamic";

/** 返回 gzip 压缩的量化格点，由浏览器端解压；URL 带 ?v=版本号，因此可永久缓存 */
export async function GET(_req: Request, ctx: RouteContext<"/api/frames/[time]/[layer]">) {
  try {
    const { time, layer } = await ctx.params;
    const t = Number(time);
    if (!Number.isFinite(t) || (layer !== "flow" && layer !== "surface")) {
      return Response.json({ error: "请求无效" }, { status: 400 });
    }
    const column = layer === "flow" ? aerosolFrames.flow : aerosolFrames.surface;
    const [row] = await db.select({ data: column }).from(aerosolFrames).where(eq(aerosolFrames.validTime, new Date(t)));
    if (!row) return Response.json({ error: "该时次不存在" }, { status: 404 });
    return new Response(new Uint8Array(row.data), {
      headers: {
        "Content-Type": "application/gzip",
        "Cache-Control": "public, max-age=31536000, immutable",
      },
    });
  } catch (e) {
    return fail(e, "读取格点数据失败");
  }
}
