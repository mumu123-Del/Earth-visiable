import {
  DUST_BINS, SPECIES, type HeightChoice, type ProfileResult, type TrajectoryPath, type TrajectoryResult,
} from "@/lib/model";
import { WindField } from "./winds";

const HOUR = 3600_000;
const DT = 900; // 积分步长，秒
const EARTH = 6.371e6;
const G = 9.80665;
const RD = 287.05;
const P_TOP = 250;
const MEMBERS = 8;

/** 标准大气温度 (K) */
function temperature(p: number) {
  return Math.max(216.65, 288.15 * Math.pow(p / 1013.25, 0.190263));
}

/** Stokes 沉降速度 (m/s)，含 Cunningham 滑移修正 */
export function settlingVelocity(diameterUm: number, density: number, p: number): number {
  const T = temperature(p);
  const mu = (1.458e-6 * Math.pow(T, 1.5)) / (T + 110.4);
  const lambda = (2 * mu) / (p * 100 * Math.sqrt(8 / (Math.PI * RD * T)));
  const d = diameterUm * 1e-6;
  const kn = (2 * lambda) / d;
  const cc = 1 + kn * (1.257 + 0.4 * Math.exp(-1.1 / kn));
  return (density * d * d * G * cc) / (18 * mu);
}

function haversineKm(a: number[], b: number[]) {
  const r = Math.PI / 180;
  const s =
    Math.sin(((b[0] - a[0]) * r) / 2) ** 2 +
    Math.cos(a[0] * r) * Math.cos(b[0] * r) * Math.sin(((b[1] - a[1]) * r) / 2) ** 2;
  return (2 * EARTH * Math.asin(Math.min(1, Math.sqrt(s)))) / 1000;
}

interface Input {
  lat: number;
  lon: number;
  start: number;
  direction: "forward" | "backward";
  hours: number;
  group: "species" | "dust";
  height: HeightChoice;
  profile: ProfileResult | null;
}

export async function computeTrajectories(input: Input): Promise<TrajectoryResult | null> {
  const sign = input.direction === "forward" ? 1 : -1;
  const end = input.start + sign * input.hours * HOUR;
  const wind = await WindField.load(Math.min(input.start, end), Math.max(input.start, end));
  if (!wind || !wind.has(input.start)) return null;

  let hours = 0;
  while (hours < input.hours && wind.has(input.start + sign * (hours + 1) * HOUR)) hours++;
  if (hours === 0) return null;

  const out = new Float64Array(4);
  wind.sample(input.start, input.lat, input.lon, 1000, out);
  const ps0 = out[3];
  const lowest = ps0 - 12;

  let fallback = false;
  const startPressure = (speciesIndex: number) => {
    let p: number;
    if (input.height === "centroid") {
      const c = input.profile?.centroid[speciesIndex];
      if (c == null) fallback = true;
      p = c ?? 850;
    } else if (input.height === "surface") p = ps0 - 15;
    else p = +input.height;
    return Math.max(P_TOP + 20, Math.min(lowest, p));
  };

  /** 位置 + 压力坐标下的速度 (deg/s, deg/s, hPa/s) */
  const rate = (t: number, lat: number, lon: number, p: number, d: number, rho: number, r: Float64Array) => {
    if (!wind.sample(t, lat, lon, p, out)) return false;
    const cos = Math.max(0.02, Math.cos((lat * Math.PI) / 180));
    r[0] = (out[1] / EARTH) * (180 / Math.PI);
    r[1] = (out[0] / (EARTH * cos)) * (180 / Math.PI);
    const air = (p * 100) / (RD * temperature(p));
    r[2] = (out[2] + air * G * settlingVelocity(d, rho, p)) / 100;
    r[3] = out[3];
    return true;
  };

  const k1 = new Float64Array(4);
  const k2 = new Float64Array(4);
  const integrate = (lat0: number, lon0: number, p0: number, d: number, rho: number) => {
    const pts: [number, number, number][] = [];
    let lat = lat0;
    let lon = lon0;
    let p = p0;
    let t = input.start;
    const h = sign * DT;
    const push = () => pts.push([+lat.toFixed(3), +lon.toFixed(3), +p.toFixed(1)]);
    const bound = (x: number, ps: number) => Math.max(P_TOP, Math.min(ps - 3, x));
    push();
    for (let hour = 0; hour < hours; hour++) {
      for (let s = 0; s < 3600 / DT; s++) {
        // Petterssen 预估-校正格式（与 HYSPLIT 相同）
        if (!rate(t, lat, lon, p, d, rho, k1)) return pts;
        const pLat = Math.max(-89.5, Math.min(89.5, lat + k1[0] * h));
        const pLon = lon + k1[1] * h;
        const pP = bound(p + k1[2] * h, k1[3]);
        if (!rate(t + h * 1000, pLat, pLon, pP, d, rho, k2)) return pts;
        lat = Math.max(-89.5, Math.min(89.5, lat + ((k1[0] + k2[0]) / 2) * h));
        lon += ((k1[1] + k2[1]) / 2) * h;
        p = bound(p + ((k1[2] + k2[2]) / 2) * h, k2[3]);
        t += h * 1000;
      }
      push();
    }
    return pts;
  };

  const classes =
    input.group === "species"
      ? SPECIES.map((s, i) => ({ ...s, index: i }))
      : DUST_BINS.map((b) => ({ ...b, index: 0 }));

  const paths: TrajectoryPath[] = classes.map((c) => {
    const p0 = startPressure(c.index);
    const members = [integrate(input.lat, input.lon, p0, c.diameter, c.density)];
    const cos = Math.max(0.1, Math.cos((input.lat * Math.PI) / 180));
    for (let m = 0; m < MEMBERS; m++) {
      const a = (m / MEMBERS) * 2 * Math.PI;
      const lat = Math.max(-89, Math.min(89, input.lat + 0.3 * Math.sin(a)));
      const p = Math.max(P_TOP + 5, Math.min(lowest, p0 + (m % 2 ? 15 : -15)));
      members.push(integrate(lat, input.lon + (0.3 * Math.cos(a)) / cos, p, c.diameter, c.density));
    }
    const main = members[0];
    let dist = 0;
    for (let i = 1; i < main.length; i++) dist += haversineKm(main[i - 1], main[i]);
    return {
      key: c.key,
      name: c.name,
      color: c.color,
      startPressure: Math.round(p0),
      settling: +(settlingVelocity(c.diameter, c.density, 850) * 86400).toPrecision(2),
      distanceKm: Math.round(dist),
      members,
    };
  });

  return {
    lat: input.lat,
    lon: input.lon,
    start: input.start,
    direction: input.direction,
    hours,
    requestedHours: input.hours,
    group: input.group,
    height: input.height,
    heightFallback: fallback,
    times: Array.from({ length: hours + 1 }, (_, i) => input.start + sign * i * HOUR),
    paths,
  };
}
