import { pressureToHeight } from "./model";

const TZ = "Asia/Shanghai";
const dt = new Intl.DateTimeFormat("zh-CN", { timeZone: TZ, month: "numeric", day: "numeric", hour: "2-digit", minute: "2-digit", hourCycle: "h23" });
const d = new Intl.DateTimeFormat("zh-CN", { timeZone: TZ, month: "numeric", day: "numeric" });
const h = new Intl.DateTimeFormat("zh-CN", { timeZone: TZ, hour: "2-digit", minute: "2-digit", hourCycle: "h23" });

function parts(f: Intl.DateTimeFormat, t: number) {
  return Object.fromEntries(f.formatToParts(t).map((p) => [p.type, p.value]));
}
export const fmtDay = (t: number) => {
  const p = parts(d, t);
  return `${p.month}月${p.day}日`;
};
export const fmtClock = (t: number) => h.format(t);
export const fmtTime = (t: number) => {
  const p = parts(dt, t);
  return `${p.month}月${p.day}日 ${p.hour}:${p.minute}`;
};
export const fmtLatLon = (lat: number, lon: number) =>
  `${Math.abs(lat).toFixed(2)}°${lat < 0 ? "S" : "N"} ${Math.abs(lon).toFixed(2)}°${lon < 0 ? "W" : "E"}`;
export const fmtKm = (p: number) => (Math.max(0, pressureToHeight(p)) / 1000).toFixed(1);
export const fmtNum = (v: number) =>
  v >= 100 ? v.toFixed(0) : v >= 10 ? v.toFixed(1) : v >= 1 ? v.toFixed(2) : v > 0 ? v.toPrecision(2) : "0";
/** kg → 吨 / 千吨 */
export const fmtMass = (kg: number) =>
  kg >= 1e6 ? `${fmtNum(kg / 1e6)} 千吨` : kg >= 1000 ? `${fmtNum(kg / 1000)} 吨` : `${fmtNum(kg)} 千克`;
