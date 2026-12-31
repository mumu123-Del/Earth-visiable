import type { NextRequest } from "next/server";

export class BadRequest extends Error {}

export function fail(e: unknown, fallback: string) {
  if (e instanceof BadRequest) return Response.json({ error: e.message }, { status: 400 });
  console.error(fallback, e);
  return Response.json({ error: fallback }, { status: 502 });
}

export function latLon(lat: unknown, lon: unknown): { lat: number; lon: number } {
  const a = typeof lat === "string" && lat !== "" ? Number(lat) : lat;
  const b = typeof lon === "string" && lon !== "" ? Number(lon) : lon;
  if (typeof a !== "number" || typeof b !== "number" || !(Math.abs(a) <= 90) || !(Math.abs(b) <= 360)) {
    throw new BadRequest("经纬度无效");
  }
  return { lat: a, lon: b };
}

export const queryLatLon = (req: NextRequest) =>
  latLon(req.nextUrl.searchParams.get("lat"), req.nextUrl.searchParams.get("lon"));
