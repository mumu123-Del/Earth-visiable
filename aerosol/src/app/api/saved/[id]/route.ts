import { db } from "@/db";
import { savedTrajectories } from "@/db/schema";
import { fail } from "@/lib/server/http";
import { eq } from "drizzle-orm";

export const dynamic = "force-dynamic";

export async function GET(_req: Request, ctx: RouteContext<"/api/saved/[id]">) {
  try {
    const id = Number((await ctx.params).id);
    const [row] = Number.isInteger(id) && id < 2 ** 31
      ? await db.select().from(savedTrajectories).where(eq(savedTrajectories.id, id))
      : [];
    if (!row) return Response.json({ error: "该路径已不存在" }, { status: 404 });
    return Response.json({ name: row.name, result: row.result });
  } catch (e) {
    return fail(e, "读取路径失败");
  }
}

export async function DELETE(_req: Request, ctx: RouteContext<"/api/saved/[id]">) {
  try {
    const id = Number((await ctx.params).id);
    if (Number.isInteger(id) && id < 2 ** 31) await db.delete(savedTrajectories).where(eq(savedTrajectories.id, id));
    return new Response(null, { status: 204 });
  } catch (e) {
    return fail(e, "删除失败");
  }
}
