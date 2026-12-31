import { aeronet } from "@/lib/server/aeronet";
import { fail } from "@/lib/server/http";

export const dynamic = "force-dynamic";

export async function GET() {
  try {
    return Response.json(await aeronet());
  } catch (e) {
    return fail(e, "暂时无法取得 AERONET 观测");
  }
}
