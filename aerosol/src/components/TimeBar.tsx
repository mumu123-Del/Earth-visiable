"use client";

import { fmtDay, fmtTime } from "@/lib/format";
import type { FrameMeta } from "@/lib/model";
import { Segmented } from "./ui";

const HOUR = 3600_000;

export default function TimeBar({
  frames, loaded, time, now, playing, buffering, speed, onTime, onPlay, onSpeed,
}: {
  frames: FrameMeta[];
  loaded: number[];
  time: number;
  now: number;
  playing: boolean;
  buffering: boolean;
  speed: number;
  onTime: (t: number) => void;
  onPlay: (p: boolean) => void;
  onSpeed: (s: number) => void;
}) {
  const a = frames[0]?.time ?? 0;
  const b = frames[frames.length - 1]?.time ?? 1;
  const pct = (t: number) => ((t - a) / (b - a || 1)) * 100;
  const have = new Set(loaded);
  const days: number[] = [];
  const off = 8 * HOUR;
  for (let t = Math.ceil((a + off) / (24 * HOUR)) * 24 * HOUR - off; t < b; t += 24 * HOUR) days.push(t);
  const empty = frames.length < 2;
  const forecast = time > now;

  return (
    <div className="flex flex-wrap items-center gap-x-4 gap-y-2 border-t border-line bg-panel px-4 py-2.5 sm:flex-nowrap">
      <button
        type="button" onClick={() => onPlay(!playing)} disabled={empty} aria-label={playing ? "暂停" : "播放"}
        className="grid size-10 shrink-0 place-items-center rounded-full bg-ink text-white transition-colors hover:bg-[#33424a] disabled:bg-line"
      >
        <svg width="16" height="16" viewBox="0 0 16 16" fill="currentColor" aria-hidden>
          {playing ? <path d="M3.5 2h3v12h-3zM9.5 2h3v12h-3z" /> : <path d="M4 1.8v12.4L14 8z" />}
        </svg>
      </button>
      <div className="w-[136px] shrink-0">
        <div className="text-[17px] font-semibold leading-tight">{empty ? "—" : fmtTime(time)}</div>
        <div className="text-[12px] text-soft">
          {empty ? "等待数据" : buffering ? "正在载入该时次…" : forecast ? "北京时间，预报" : "北京时间，分析"}
        </div>
      </div>
      <div className="relative order-last w-full min-w-0 sm:order-none sm:flex-1">
        <div className="relative mx-[7px] h-7" aria-hidden>
          {/* 分析段实线，预报段斜纹 */}
          {!empty && frames.slice(0, -1).map((f, i) => {
            const next = frames[i + 1];
            const future = f.time >= now - 1.5 * HOUR;
            const ok = have.has(f.time);
            return (
              <span
                key={f.time} className="absolute top-[9px] h-[10px]"
                style={{
                  left: `${pct(f.time)}%`, width: `calc(${pct(next.time) - pct(f.time)}% - 1px)`,
                  background: future
                    ? `repeating-linear-gradient(115deg, ${ok ? "#7d8f97" : "#cbd5d8"} 0 2px, #e6ecee 2px 5px)`
                    : ok ? "#8fa0a7" : "#d3dcdf",
                }}
              />
            );
          })}
          {!empty && now > a && now < b && (
            <span className="absolute top-0 h-7 w-px bg-alert" style={{ left: `${pct(now)}%` }} />
          )}
        </div>
        <input
          type="range" className="time-range absolute inset-x-0 top-0" aria-label="时间" aria-valuetext={fmtTime(time)}
          min={a} max={b} step={HOUR / 4} value={time} disabled={empty} onChange={(e) => onTime(+e.target.value)}
        />
        <div className="relative mx-[7px] h-4 text-[12px] leading-4 text-soft" aria-hidden>
          {days.map((t) => pct(t) < 95 && Math.abs(pct(t) - pct(now)) > 6 && (
            <span key={t} className="absolute border-l border-soft pl-1" style={{ left: `${pct(t)}%` }}>{fmtDay(t)}</span>
          ))}
          {!empty && now > a && now < b && (
            <span className="absolute -translate-x-1/2 bg-panel px-0.5 text-alert" style={{ left: `${pct(now)}%` }}>现在</span>
          )}
        </div>
      </div>
      <div className="ml-auto shrink-0">
        <Segmented
          label="播放速度" hideLabel value={speed} onChange={onSpeed}
          options={[{ value: 0.5, label: "慢" }, { value: 1.5, label: "中" }, { value: 4, label: "快" }]}
        />
      </div>
    </div>
  );
}
