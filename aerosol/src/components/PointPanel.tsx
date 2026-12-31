"use client";

import { fmtKm, fmtLatLon, fmtTime } from "@/lib/format";
import type { HeightChoice, PointResult, ProfileResult, TrajectoryResult } from "@/lib/model";
import { CompositionChart, HeightChart, ProfileChart } from "./charts";
import { Section, Segmented, Select, Trail } from "./ui";

export interface TraceOptions {
  direction: "backward" | "forward";
  hours: 24 | 48;
  height: HeightChoice;
  group: "species" | "dust";
}

const HEIGHT_OPTIONS: { value: HeightChoice; label: string }[] = [
  { value: "centroid", label: "各自的质量中心高度" },
  { value: "surface", label: "近地面" },
  { value: "925", label: "925 hPa，约 0.8 km" },
  { value: "850", label: "850 hPa，约 1.5 km" },
  { value: "700", label: "700 hPa，约 3 km" },
  { value: "500", label: "500 hPa，约 5.6 km" },
];

export interface Remote<T> {
  data: T | null;
  error: string | null;
  loading: boolean;
}

export default function PointPanel({
  place, start, time, options, trace, point, profile, enabled, highlight, saved, saving, saveError,
  onOptions, onHighlight, onClose, onSave, onRestart, onRetry, onPickTime,
}: {
  place: { lat: number; lon: number; name: string | null };
  start: number;
  time: number;
  options: TraceOptions;
  trace: Remote<TrajectoryResult>;
  point: Remote<PointResult>;
  profile: Remote<ProfileResult>;
  enabled: boolean[];
  highlight: string | null;
  saved: boolean;
  saving: boolean;
  saveError: string | null;
  onOptions: (o: TraceOptions) => void;
  onHighlight: (k: string | null) => void;
  onClose: () => void;
  onSave: () => void;
  onRestart: () => void;
  onRetry: () => void;
  onPickTime: (t: number) => void;
}) {
  const r = trace.data;
  const back = options.direction === "backward";
  const set = (o: Partial<TraceOptions>) => onOptions({ ...options, ...o });
  return (
    <aside aria-label="地点详情" className="bg-panel lg:h-full lg:overflow-y-auto lg:border-l lg:border-line">
      <header className="flex items-start justify-between gap-2 px-4 pb-3 pt-3.5">
        <div className="min-w-0">
          <h2 className="truncate text-[19px] font-semibold leading-snug">{place.name ?? fmtLatLon(place.lat, place.lon)}</h2>
          {place.name && <p className="text-[13px] text-soft">{fmtLatLon(place.lat, place.lon)}</p>}
        </div>
        <button
          type="button" onClick={onClose} aria-label="关闭地点详情"
          className="-mr-1.5 grid size-9 shrink-0 place-items-center rounded-[5px] text-soft hover:bg-wash hover:text-ink"
        >
          <svg width="14" height="14" viewBox="0 0 14 14" stroke="currentColor" strokeWidth="1.8" aria-hidden><path d="M2 2l10 10M12 2L2 12" /></svg>
        </button>
      </header>

      <Section title={back ? "粒子从哪里来" : "粒子到哪里去"}>
        <div className="space-y-2">
          <Segmented
            label="方向" value={options.direction} onChange={(v) => set({ direction: v })}
            options={[{ value: "backward", label: "追溯来源" }, { value: "forward", label: "推演去向" }]}
          />
          <Segmented
            label="时长" value={options.hours} onChange={(v) => set({ hours: v })}
            options={[{ value: 24, label: "24 小时" }, { value: 48, label: "48 小时" }]}
          />
          <Segmented
            label="粒子" value={options.group} onChange={(v) => set({ group: v })}
            options={[{ value: "species", label: "七类物种" }, { value: "dust", label: "沙尘五档粒径" }]}
          />
          <Select label="释放高度" value={options.height} onChange={(v) => set({ height: v })} options={HEIGHT_OPTIONS} />
        </div>

        <div className="mt-3 flex flex-wrap items-center justify-between gap-2 text-[13px]">
          <span className="text-soft">{back ? "到达时刻" : "释放时刻"} {fmtTime(start)}</span>
          {Math.abs(time - start) > 0.5 * 3600_000 && (
            <button type="button" onClick={onRestart} className="underline decoration-line underline-offset-4 hover:decoration-ink">
              改用 {fmtTime(time)}
            </button>
          )}
        </div>

        <div aria-live="polite">
          {trace.loading && <p className="mt-3 text-[13px] text-soft">正在用三维风场计算 {options.group === "dust" ? 45 : 63} 条轨迹…</p>}
          {trace.error && (
            <p className="mt-3 text-[13px] text-alert">
              {trace.error}
              <button type="button" onClick={onRetry} className="ml-2 underline underline-offset-4">重试</button>
            </p>
          )}
        </div>

        {r && (
          <div className={trace.loading ? "opacity-40" : undefined}>
            {r.hours < r.requestedHours && (
              <p className="mt-3 text-[13px] text-soft">受数据时段限制，本次计算了 {r.hours} 小时。</p>
            )}
            {r.heightFallback && (
              <p className="mt-3 text-[13px] text-soft">垂直廓线暂不可用，已改从 850 hPa 释放。</p>
            )}
            <table className="mt-3 w-full text-[13px]">
              <thead>
                <tr className="text-left text-soft">
                  <th className="pb-1 font-normal">粒子</th>
                  <th className="pb-1 text-right font-normal">{back ? "来时 → 到达" : "释放 → 终点"}</th>
                  <th className="pb-1 text-right font-normal">路程</th>
                  <th className="pb-1 text-right font-normal">沉降</th>
                </tr>
              </thead>
              <tbody>
                {r.paths.map((p) => {
                  const m = p.members[0];
                  const s = fmtKm(m[0][2]);
                  const e = fmtKm(m[m.length - 1][2]);
                  const on = highlight === p.key;
                  return (
                    <tr
                      key={p.key} onPointerEnter={() => onHighlight(p.key)} onPointerLeave={() => onHighlight(null)}
                      className={`border-t border-line/70 ${on ? "bg-wash" : ""}`}
                    >
                      <td className="py-1">
                        <button
                          type="button" onFocus={() => onHighlight(p.key)} onBlur={() => onHighlight(null)}
                          onClick={() => onHighlight(p.key)} className="flex items-center gap-1.5 whitespace-nowrap"
                        >
                          <Trail color={p.color} />{p.name}
                        </button>
                      </td>
                      <td className="text-right">{back ? `${e} → ${s}` : `${s} → ${e}`} km</td>
                      <td className="text-right">{p.distanceKm} km</td>
                      <td className="text-right">{p.settling < 1 ? "<1" : Math.round(p.settling)} m/天</td>
                    </tr>
                  );
                })}
              </tbody>
            </table>
            <h3 className="mb-1 mt-4 text-[13px] text-soft">途中高度（km）</h3>
            <HeightChart result={r} time={time} highlight={highlight} />
            <button
              type="button" onClick={onSave} disabled={saved || saving}
              className="mt-2 h-9 w-full rounded-[5px] border border-ink text-[14px] font-medium transition-colors hover:bg-ink hover:text-white disabled:border-line disabled:bg-transparent disabled:text-soft"
            >
              {saved ? "已保存" : saving ? "正在保存…" : "保存这组路径"}
            </button>
            {saveError && <p role="alert" className="mt-2 text-[13px] text-alert">{saveError}</p>}
          </div>
        )}
      </Section>

      <Section title="近地面细粒子">
        {point.data && point.data.times.length > 1 ? (
          <CompositionChart point={point.data} time={time} onPick={onPickTime} />
        ) : (
          <p className={`text-[13px] ${point.error ? "text-alert" : "text-soft"}`}>{point.error ?? "正在读取…"}</p>
        )}
      </Section>

      <Section title="垂直分布" aside={profile.data ? `${fmtTime(profile.data.time)}，高度 km` : undefined}>
        {profile.data ? (
          <>
            <ProfileChart profile={profile.data} enabled={enabled} />
            <p className="mt-1 text-[13px] text-soft">右侧圆点为各类粒子的质量中心高度。</p>
          </>
        ) : (
          <p className={`text-[13px] ${profile.error ? "text-alert" : "text-soft"}`}>{profile.error ?? "正在向 NASA 查询该点的 18 层廓线…"}</p>
        )}
      </Section>
    </aside>
  );
}
