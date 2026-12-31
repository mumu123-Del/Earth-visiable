import type { StationObs, TrajectoryResult } from "@/lib/model";
import type { View } from "./view";

export interface OverlayState {
  time: number;
  stations: StationObs[] | null;
  trajectory: TrajectoryResult | null;
  highlight: string | null;
  marker: { lat: number; lon: number } | null;
}

const pt = { x: 0, y: 0 };

/** 平面模式下把经度移到离视野中心最近的一份 */
function nearLon(view: View, lon: number) {
  return view.mode === "flat" ? lon - Math.round((lon - view.lon) / 360) * 360 : lon;
}

export function stationRadius(aod: number) {
  return 2.4 + Math.min(6, Math.sqrt(Math.max(0, aod)) * 5.5);
}

export function stationAt(view: View, stations: StationObs[], x: number, y: number): StationObs | null {
  let best: StationObs | null = null;
  let bd = 11;
  for (const s of stations) {
    if (!view.project(nearLon(view, s.lon), s.lat, pt)) continue;
    const d = Math.hypot(pt.x - x, pt.y - y);
    if (d < bd) {
      bd = d;
      best = s;
    }
  }
  return best;
}

export function drawOverlay(c: CanvasRenderingContext2D, view: View, s: OverlayState) {
  c.lineJoin = "round";
  c.lineCap = "round";
  if (s.stations) {
    for (const st of s.stations) {
      if (!view.project(nearLon(view, st.lon), st.lat, pt)) continue;
      c.beginPath();
      c.arc(pt.x, pt.y, stationRadius(st.aod550), 0, 7);
      // 实心：细粒子主导 (α ≥ 1)；空心：粗粒子主导
      c.fillStyle = (st.angstrom ?? 0) >= 1 ? "rgba(22,28,31,.72)" : "rgba(255,255,255,.85)";
      c.fill();
      c.lineWidth = 1.4;
      c.strokeStyle = "#161c1f";
      c.stroke();
    }
  }
  if (s.trajectory) drawTrajectory(c, view, s.trajectory, s.highlight, s.time);
  if (s.marker && view.project(nearLon(view, s.marker.lon), s.marker.lat, pt)) {
    c.lineWidth = 4;
    c.strokeStyle = "rgba(255,255,255,.95)";
    for (let pass = 0; pass < 2; pass++) {
      c.beginPath();
      c.arc(pt.x, pt.y, 7, 0, 7);
      c.moveTo(pt.x - 13, pt.y); c.lineTo(pt.x - 4, pt.y);
      c.moveTo(pt.x + 4, pt.y); c.lineTo(pt.x + 13, pt.y);
      c.moveTo(pt.x, pt.y - 13); c.lineTo(pt.x, pt.y - 4);
      c.moveTo(pt.x, pt.y + 4); c.lineTo(pt.x, pt.y + 13);
      c.stroke();
      c.lineWidth = 1.6;
      c.strokeStyle = "#11181b";
    }
  }
}

function drawTrajectory(c: CanvasRenderingContext2D, view: View, t: TrajectoryResult, hi: string | null, time: number) {
  const shifts = view.mode === "flat" ? [-360, 0, 360] : [0];
  const base = nearLon(view, t.lon) - t.lon;
  const trace = (m: [number, number, number][], shift: number) => {
    c.beginPath();
    let pen = false;
    for (const p of m) {
      const ok = view.project(p[1] + shift, p[0], pt);
      if (!ok) pen = false;
      else if (pen) c.lineTo(pt.x, pt.y);
      else {
        c.moveTo(pt.x, pt.y);
        pen = true;
      }
    }
  };
  const paths = hi ? [...t.paths].sort((a, b) => Number(a.key === hi) - Number(b.key === hi)) : t.paths;
  for (const sh of shifts) {
    const shift = base + sh;
    for (const p of paths) {
      const dim = hi !== null && hi !== p.key;
      c.strokeStyle = p.color;
      c.globalAlpha = dim ? 0.08 : hi ? 0.6 : 0.34;
      c.lineWidth = 1;
      for (let m = 1; m < p.members.length; m++) {
        trace(p.members[m], shift);
        c.stroke();
      }
    }
    for (const p of paths) {
      const dim = hi !== null && hi !== p.key;
      const main = p.members[0];
      c.globalAlpha = dim ? 0.15 : 0.95;
      trace(main, shift);
      c.strokeStyle = "#fff";
      c.lineWidth = 5;
      c.stroke();
      c.globalAlpha = dim ? 0.2 : 1;
      c.strokeStyle = p.color;
      c.lineWidth = 2.6;
      c.stroke();
      // 每 12 小时一个刻点
      for (let i = 12; i < main.length; i += 12) {
        if (!view.project(main[i][1] + shift, main[i][0], pt)) continue;
        c.beginPath();
        c.arc(pt.x, pt.y, 3.2, 0, 7);
        c.fillStyle = "#fff";
        c.fill();
        c.lineWidth = 1.6;
        c.stroke();
      }
    }
    // 当前时刻各粒子所在位置
    const span = t.times[1] - t.times[0];
    const f = (time - t.times[0]) / span;
    if (f >= 0 && f <= t.times.length - 1) {
      const i = Math.min(t.times.length - 2, Math.floor(f));
      const k = f - i;
      for (const p of paths) {
        const dim = hi !== null && hi !== p.key;
        p.members.forEach((m, n) => {
          if (m.length < i + 2) return;
          const lat = m[i][0] + (m[i + 1][0] - m[i][0]) * k;
          const lon = m[i][1] + (m[i + 1][1] - m[i][1]) * k;
          if (!view.project(lon + shift, lat, pt)) return;
          c.globalAlpha = dim ? 0.2 : 1;
          c.beginPath();
          c.arc(pt.x, pt.y, n === 0 ? 6 : 2.4, 0, 7);
          c.fillStyle = p.color;
          c.fill();
          if (n === 0) {
            c.lineWidth = 2;
            c.strokeStyle = "#fff";
            c.stroke();
          }
        });
      }
    }
  }
  c.globalAlpha = 1;
}
