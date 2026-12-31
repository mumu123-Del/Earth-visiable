"use client";

import { useState, type FormEvent } from "react";
import { fmtMass, fmtNum, fmtTime } from "@/lib/format";
import type { Layer } from "@/lib/globe/renderer";
import { SPECIES, type AeronetResponse, type IngestStatus, type SavedItem } from "@/lib/model";
import { PLACES, parsePlace } from "@/lib/places";
import { Section, Segmented, Trail } from "./ui";

export default function ControlPanel(props: {
  enabled: boolean[];
  burden: number[] | null;
  quantum: number[] | null;
  layer: Layer;
  count: number;
  trail: number;
  ingest: IngestStatus | null;
  loadError: string | null;
  showStations: boolean;
  aeronet: AeronetResponse | null;
  aeronetError: string | null;
  saved: SavedItem[];
  onEnabled: (e: boolean[]) => void;
  onLayer: (l: Layer) => void;
  onCount: (n: number) => void;
  onTrail: (h: number) => void;
  onStations: (on: boolean) => void;
  onPlace: (p: { lat: number; lon: number; name: string | null }) => void;
  onOpenSaved: (id: number) => void;
  onDeleteSaved: (id: number) => void;
}) {
  const { enabled, burden, quantum, ingest } = props;
  const [query, setQuery] = useState("");
  const [bad, setBad] = useState(false);
  const all = enabled.every(Boolean);

  const search = (e: FormEvent) => {
    e.preventDefault();
    const p = parsePlace(query);
    setBad(!p);
    if (p) props.onPlace(p);
  };
  const pct = ingest?.total ? Math.round((ingest.done / ingest.total) * 100) : 0;

  return (
    <div className="bg-panel lg:h-full lg:overflow-y-auto lg:border-r lg:border-line">
      <header className="px-4 pb-4 pt-3.5">
        <h1 className="text-[21px] font-bold leading-tight">气溶胶粒子路径</h1>
        <p className="mt-1 text-[13px] text-soft" aria-live="polite">
          {props.loadError ? (
            <span className="text-alert">{props.loadError}</span>
          ) : !ingest ? (
            "正在读取数据目录…"
          ) : ingest.status === "running" ? (
            ingest.total ? `正在从 NASA 更新数据 ${pct}%` : "正在连接 NASA 数据服务…"
          ) : ingest.status === "error" ? (
            <span className="text-alert" title={ingest.message ?? undefined}>部分数据更新失败，5 分钟后自动重试</span>
          ) : (
            `NASA GEOS-FP，更新于 ${fmtTime(ingest.finishedAt ?? 0)}`
          )}
        </p>
        <form onSubmit={search} className="mt-3 flex gap-1.5" role="search">
          <input
            value={query} onChange={(e) => { setQuery(e.target.value); setBad(false); }} list="places"
            aria-label="地点或经纬度" aria-invalid={bad} placeholder="城市，或 39.9, 116.4"
            className="h-9 min-w-0 flex-1 rounded-[5px] border border-line bg-white px-2.5 placeholder:text-[#66757b] hover:border-soft"
          />
          <button type="submit" className="h-9 rounded-[5px] bg-ink px-3.5 text-white hover:bg-[#33424a]">追溯</button>
          <datalist id="places">{PLACES.map((p) => <option key={p[0]} value={p[0]} />)}</datalist>
        </form>
        {bad && <p role="alert" className="mt-1.5 text-[13px] text-alert">没有找到该城市，可改用“纬度, 经度”。</p>}
      </header>

      <Section
        title="粒子"
        aside={all ? "全球总量" : (
          <button type="button" className="underline underline-offset-4 hover:text-ink" onClick={() => props.onEnabled(enabled.map(() => true))}>
            全部显示
          </button>
        )}
      >
        <ul className="-mx-2">
          {SPECIES.map((s, k) => (
            <li key={s.key} className="group relative rounded-[5px] hover:bg-wash">
              <label className="flex items-center gap-2.5 px-2 py-1.5 has-focus-visible:outline-2 has-focus-visible:outline-ink">
                <input
                  type="checkbox" className="sr-only" checked={enabled[k]}
                  onChange={() => {
                    const next = enabled.map((v, i) => (i === k ? !v : v));
                    if (next.some(Boolean)) props.onEnabled(next);
                  }}
                />
                <Trail color={s.color} on={enabled[k]} />
                <span className={`min-w-0 flex-1 leading-tight ${enabled[k] ? "" : "text-soft"}`}>
                  <span className="font-medium">{s.name}</span>
                  <span className="block truncate text-[12px] text-soft">
                    {enabled[k] && quantum?.[k] ? `每粒约 ${fmtMass(quantum[k])}` : s.note}
                  </span>
                </span>
                <span className="text-[13px] group-hover:invisible group-has-[button:focus-visible]:invisible">
                  {burden ? `${fmtNum(burden[k])} Tg` : "—"}
                </span>
              </label>
              <button
                type="button" onClick={() => props.onEnabled(enabled.map((_, i) => i === k))}
                className="absolute right-1.5 top-1/2 -translate-y-1/2 rounded-[3px] bg-panel px-2 py-1 text-[13px] opacity-0 focus-visible:opacity-100 group-hover:opacity-100"
              >
                只看{s.name}
              </button>
            </li>
          ))}
        </ul>
      </Section>

      <Section title="显示">
        <div className="space-y-2">
          <Segmented
            label="底色" value={props.layer} onChange={props.onLayer}
            options={[{ value: "column", label: "整层" }, { value: "surface", label: "近地面" }, { value: "none", label: "无" }]}
          />
          <Segmented
            label="粒子数" value={props.count} onChange={props.onCount}
            options={[{ value: 6144, label: "6 千" }, { value: 12288, label: "1.2 万" }, { value: 24576, label: "2.5 万" }]}
          />
          <Segmented
            label="尾迹" value={props.trail} onChange={props.onTrail}
            options={[{ value: 6, label: "6 时" }, { value: 12, label: "12 时" }, { value: 24, label: "24 时" }]}
          />
        </div>
        <label className="mt-3 flex items-center gap-2">
          <input type="checkbox" checked={props.showStations} onChange={(e) => props.onStations(e.target.checked)} className="size-4 accent-ink" />
          AERONET 地面实测站
        </label>
        {props.showStations && (
          <div className="mt-1.5 text-[13px] text-soft">
            {props.aeronetError ? (
              <p className="text-alert">{props.aeronetError}</p>
            ) : !props.aeronet ? (
              <p>正在读取观测…</p>
            ) : (
              <>
                <p>实心点以细粒子为主，空心点以粗粒子为主，点越大光学厚度越高。</p>
                {props.aeronet.stats && (
                  <p className="mt-1">
                    与 {props.aeronet.stats.n} 个站点日均值相比，模式相关系数 {props.aeronet.stats.r.toFixed(2)}，
                    平均偏差 {props.aeronet.stats.bias > 0 ? "+" : ""}{props.aeronet.stats.bias.toFixed(3)}。
                  </p>
                )}
              </>
            )}
          </div>
        )}
      </Section>

      {props.saved.length > 0 && (
        <Section title="已保存的路径">
          <ul className="-mx-2">
            {props.saved.map((s) => (
              <li key={s.id} className="flex items-center rounded-[5px] hover:bg-wash">
                <button type="button" onClick={() => props.onOpenSaved(s.id)} className="min-w-0 flex-1 px-2 py-1.5 text-left leading-tight">
                  <span className="block truncate">{s.name}</span>
                  <span className="text-[12px] text-soft">{s.direction === "forward" ? "去向" : "来源"}，{fmtTime(s.startTime)}</span>
                </button>
                <button
                  type="button" onClick={() => props.onDeleteSaved(s.id)} aria-label={`删除 ${s.name}`}
                  className="grid size-9 place-items-center rounded-[5px] text-soft hover:text-alert"
                >
                  <svg width="12" height="12" viewBox="0 0 14 14" stroke="currentColor" strokeWidth="1.8" aria-hidden><path d="M2 2l10 10M12 2L2 12" /></svg>
                </button>
              </li>
            ))}
          </ul>
        </Section>
      )}

      <Section title="数据与方法">
        <div className="space-y-2 text-[13px] text-soft">
          <p>
            粒子场来自 <a className="text-ink underline underline-offset-4" href="https://gmao.gsfc.nasa.gov/" target="_blank" rel="noreferrer">NASA GMAO GEOS-FP</a>，
            3 小时一次，原始分辨率 0.25° × 0.3125°。本页浓度抽稀到 0.5° × 0.625°，输送速度抽稀到 1° × 1.25°。过去的时次取自距同化分析 6 小时以内的场，之后为预报。每类粒子按自己的柱质量抽样释放，并按“质量通量 ÷ 柱质量”得到的速度移动。
          </p>
          <p>单点轨迹由 8 层三维风场积分（步长 15 分钟），计入垂直运动与重力沉降，不计湿清除。细线是起点偏移约 0.3° 的 8 个扰动成员，散得越开越不确定。</p>
          <p>
            实测来自 <a className="text-ink underline underline-offset-4" href="https://aeronet.gsfc.nasa.gov/" target="_blank" rel="noreferrer">AERONET</a> 第 3 版日均光学厚度：优先 2.0 级（最终校准、严格质检），延迟期回退 1.5 级（已云剔除），并剔除越界观测。当前等级：{props.aeronet?.level === "lev20" ? "Level 2.0" : "Level 1.5"}。
          </p>
        </div>
      </Section>
    </div>
  );
}
