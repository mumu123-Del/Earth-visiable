"use client";

import { memo, useMemo, useState } from "react";
import { fmtClock, fmtDay, fmtKm, fmtNum, fmtTime } from "@/lib/format";
import { SPECIES, type PointResult, type ProfileResult, type TrajectoryResult } from "@/lib/model";

const W = 336;
const AXIS = "#4c5a60";
const GRID = "#dbe2e4";

/** 取时间轴上的整日 / 半日刻度（北京时间） */
function timeTicks(a: number, b: number) {
  const H12 = 12 * 3600_000;
  const off = 8 * 3600_000;
  const out: number[] = [];
  for (let t = Math.ceil((a + off) / H12) * H12 - off; t <= b; t += H12) out.push(t);
  return out;
}

function TimeAxis({ a, b, x, y }: { a: number; b: number; x: (t: number) => number; y: number }) {
  return (
    <g fontSize="11" fill={AXIS}>
      {timeTicks(a, b).map((t) => {
        const px = x(t);
        const day = fmtClock(t) === "00:00";
        return (
          <g key={t}>
            <line x1={px} x2={px} y1={y} y2={y + 4} stroke={AXIS} strokeWidth={day ? 1.2 : 0.7} />
            {px > 46 && px < W - 14 && (
              <text x={px} y={y + 15} textAnchor="middle">{day ? fmtDay(t) : "12时"}</text>
            )}
          </g>
        );
      })}
    </g>
  );
}

const P_TICKS = [1000, 850, 700, 500, 400, 300];

export const HeightChart = memo(function HeightChart({
  result, time, highlight,
}: { result: TrajectoryResult; time: number; highlight: string | null }) {
  const H = 178;
  const L = 34;
  const T = 8;
  const B = H - 22;
  const a = Math.min(result.times[0], result.times[result.times.length - 1]);
  const b = Math.max(result.times[0], result.times[result.times.length - 1]);
  const top = Math.max(250, Math.min(480, ...result.paths.flatMap((p) => p.members[0].map((m) => m[2] - 40))));
  const x = (t: number) => L + ((t - a) / (b - a)) * (W - L - 6);
  const y = (p: number) => T + (Math.log(Math.max(p, top) / top) / Math.log(1030 / top)) * (B - T);
  const lines = result.paths.map((p) => ({
    ...p,
    d: p.members[0].map((m, i) => `${i ? "L" : "M"}${x(result.times[i]).toFixed(1)} ${y(m[2]).toFixed(1)}`).join(""),
  }));
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="w-full" role="img" aria-label="各粒子高度随时间变化">
      {P_TICKS.filter((p) => p >= top).map((p) => (
        <g key={p}>
          <line x1={L} x2={W - 6} y1={y(p)} y2={y(p)} stroke={GRID} />
          <text x={L - 6} y={y(p) + 4} textAnchor="end" fontSize="11" fill={AXIS}>{fmtKm(p)}</text>
        </g>
      ))}
      {lines.map((p) => (
        <path
          key={p.key} d={p.d} fill="none" stroke={p.color} strokeLinejoin="round"
          strokeWidth={highlight === p.key ? 3 : 2} opacity={highlight && highlight !== p.key ? 0.2 : 1}
        />
      ))}
      {time >= a && time <= b && <line x1={x(time)} x2={x(time)} y1={T} y2={B} stroke="#161c1f" strokeWidth="1.2" />}
      <circle cx={x(result.start)} cy={B} r="3.5" fill="#161c1f" />
      <TimeAxis a={a} b={b} x={x} y={B} />
    </svg>
  );
});

export const CompositionChart = memo(function CompositionChart({
  point, time, onPick,
}: { point: PointResult; time: number; onPick: (t: number) => void }) {
  const [hover, setHover] = useState<number | null>(null);
  const H = 160;
  const L = 34;
  const T = 10;
  const B = H - 22;
  const { times, surface } = point;
  const a = times[0];
  const b = times[times.length - 1];
  const { areas, max, x } = useMemo(() => {
    const totals = times.map((_, i) => surface.reduce((s, v) => s + v[i], 0));
    const raw = Math.max(5, ...totals) * 1.08;
    const mag = 10 ** Math.floor(Math.log10(raw));
    const max = [1, 1.5, 2, 3, 4, 5, 6, 8, 10].map((m) => m * mag).find((m) => m >= raw) ?? raw;
    const x = (t: number) => L + ((t - a) / (b - a || 1)) * (W - L - 6);
    const y = (v: number) => B - (v / max) * (B - T);
    const base = times.map(() => 0);
    const areas = SPECIES.map((s, k) => {
      const lo = [...base];
      surface[k].forEach((v, i) => (base[i] += v));
      const up = times.map((t, i) => `${i ? "L" : "M"}${x(t).toFixed(1)} ${y(base[i]).toFixed(1)}`).join("");
      const down = times.map((_, i) => times.length - 1 - i)
        .map((i) => `L${x(times[i]).toFixed(1)} ${y(lo[i]).toFixed(1)}`).join("");
      return { key: s.key, color: s.color, d: `${up}${down}Z` };
    });
    return { areas, max, x };
  }, [times, surface, a, b, B]);

  const at = hover ?? time;
  let i = 0;
  times.forEach((t, n) => {
    if (Math.abs(t - at) < Math.abs(times[i] - at)) i = n;
  });
  const total = surface.reduce((s, v) => s + v[i], 0);
  const parts = SPECIES.map((s, k) => ({ s, v: surface[k][i] })).sort((p, q) => q.v - p.v).slice(0, 4);
  const pick = (e: React.PointerEvent<SVGSVGElement>) => {
    const r = e.currentTarget.getBoundingClientRect();
    const px = ((e.clientX - r.left) / r.width) * W;
    return Math.min(b, Math.max(a, a + ((px - L) / (W - L - 6)) * (b - a)));
  };
  return (
    <div>
      <p className="mb-1 flex items-baseline gap-1.5">
        <span className="text-[22px] font-semibold leading-none">{fmtNum(total)}</span>
        <span className="text-[13px] text-soft">µg/m³，{fmtTime(times[i])}</span>
      </p>
      <svg
        viewBox={`0 0 ${W} ${H}`} className="w-full cursor-pointer touch-pan-y" role="img"
        aria-label={`近地面细粒子浓度，当前 ${fmtNum(total)} 微克每立方米`}
        onPointerMove={(e) => setHover(pick(e))} onPointerLeave={() => setHover(null)} onClick={(e) => onPick(pick(e as never))}
      >
        {[0, max / 2, max].map((v) => {
          const py = B - (v / max) * (B - T);
          return (
            <g key={v}>
              <line x1={L} x2={W - 6} y1={py} y2={py} stroke={GRID} />
              <text x={L - 6} y={py + 4} textAnchor="end" fontSize="11" fill={AXIS}>{+v.toPrecision(3)}</text>
            </g>
          );
        })}
        {areas.map((p) => <path key={p.key} d={p.d} fill={p.color} stroke="#fbfcfc" strokeWidth="0.8" />)}
        <line x1={x(Math.min(b, Math.max(a, at)))} x2={x(Math.min(b, Math.max(a, at)))} y1={T} y2={B} stroke="#161c1f" strokeWidth="1.2" />
        <TimeAxis a={a} b={b} x={x} y={B} />
      </svg>
      <ul className="mt-1.5 flex flex-wrap gap-x-3 gap-y-1 text-[13px]">
        {parts.map(({ s, v }) => (
          <li key={s.key} className="flex items-center gap-1.5">
            <span className="size-2.5 rounded-[2px]" style={{ background: s.color }} />
            {s.name}
            <span className="text-soft">{total > 0 ? Math.round((v / total) * 100) : 0}%</span>
          </li>
        ))}
      </ul>
    </div>
  );
});

export const ProfileChart = memo(function ProfileChart({
  profile, enabled,
}: { profile: ProfileResult; enabled: boolean[] }) {
  const H = 190;
  const L = 34;
  const T = 8;
  const B = H - 34;
  const all = profile.values.flat().filter((v): v is number => v != null && v > 0);
  const hi = Math.ceil(Math.log10(Math.max(1, ...all)));
  const lo = hi - 4;
  const x = (v: number) => L + ((Math.max(lo, Math.log10(Math.max(v, 1e-9))) - lo) / (hi - lo)) * (W - L - 10);
  const y = (p: number) => T + (Math.log(p / 250) / Math.log(1020 / 250)) * (B - T);
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="w-full" role="img" aria-label="各类粒子混合比随高度的分布">
      {P_TICKS.map((p) => (
        <g key={p}>
          <line x1={L} x2={W - 10} y1={y(p)} y2={y(p)} stroke={GRID} />
          <text x={L - 6} y={y(p) + 4} textAnchor="end" fontSize="11" fill={AXIS}>{fmtKm(p)}</text>
        </g>
      ))}
      {Array.from({ length: hi - lo + 1 }, (_, i) => lo + i).map((e) => (
        <text key={e} x={x(10 ** e)} y={B + 14} textAnchor="middle" fontSize="11" fill={AXIS}>{+(10 ** e).toPrecision(1)}</text>
      ))}
      <text x={W - 10} y={H - 4} textAnchor="end" fontSize="11" fill={AXIS}>µg/kg（对数）</text>
      {SPECIES.map((s, k) => {
        if (!enabled[k]) return null;
        let pen = false;
        const d = profile.values[k].map((v, l) => {
          if (v == null) return "";
          const c = `${pen ? "L" : "M"}${x(v).toFixed(1)} ${y(profile.levels[l]).toFixed(1)}`;
          pen = true;
          return c;
        }).join("");
        const c = profile.centroid[k];
        return (
          <g key={s.key}>
            <path d={d} fill="none" stroke={s.color} strokeWidth="2" strokeLinejoin="round" />
            {c != null && <circle cx={W - 10 - k * 7} cy={y(c)} r="3" fill={s.color} />}
          </g>
        );
      })}
    </svg>
  );
});
