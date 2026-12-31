"use client";

import { useCallback, useEffect, useRef, useState } from "react";
import { fmtDay, fmtLatLon } from "@/lib/format";
import { Renderer, type Layer } from "@/lib/globe/renderer";
import {
  SPECIES, type AeronetResponse, type FramesResponse, type PointResult, type ProfileResult, type SavedItem,
  type StationObs, type TrajectoryResult,
} from "@/lib/model";
import { nearestPlace } from "@/lib/places";
import ControlPanel from "./ControlPanel";
import PointPanel, { type Remote, type TraceOptions } from "./PointPanel";
import TimeBar from "./TimeBar";
import { Segmented } from "./ui";

interface Place {
  lat: number;
  lon: number;
  name: string | null;
}

async function json<T>(url: string, init?: RequestInit): Promise<T> {
  let res: Response;
  try {
    res = await fetch(url, init);
  } catch (e) {
    if (init?.signal?.aborted) throw e;
    throw new Error("网络连接失败");
  }
  const body = await res.json().catch(() => null);
  if (!res.ok) throw new Error((body as { error?: string } | null)?.error ?? "请求失败");
  return body as T;
}
const idle = <T,>(): Remote<T> => ({ data: null, error: null, loading: false });
const message = (e: unknown) => (e instanceof Error ? e.message : "请求失败");

export default function Explorer() {
  const canvas = useRef<HTMLCanvasElement>(null);
  const overlay = useRef<HTMLCanvasElement>(null);
  const renderer = useRef<Renderer | null>(null);
  const selectRef = useRef<(p: Place) => void>(() => undefined);

  const [catalog, setCatalog] = useState<FramesResponse | null>(null);
  const [catalogError, setCatalogError] = useState<string | null>(null);
  const [mapError, setMapError] = useState<string | null>(null);
  const [frameError, setFrameError] = useState<string | null>(null);
  const [loaded, setLoaded] = useState<number[]>([]);
  const [time, setTime] = useState(0);
  const [now, setNow] = useState(0);
  const [playing, setPlaying] = useState(false);
  const [buffering, setBuffering] = useState(false);
  const [speed, setSpeed] = useState(1.5);
  const [mode, setMode] = useState<"globe" | "flat">("globe");
  const [enabled, setEnabled] = useState(() => SPECIES.map(() => true));
  const [layer, setLayer] = useState<Layer>("column");
  const [count, setCount] = useState(12288);
  const [trail, setTrail] = useState(12);
  const [quantum, setQuantum] = useState<number[] | null>(null);
  const [showStations, setShowStations] = useState(false);
  const [aeronet, setAeronet] = useState<AeronetResponse | null>(null);
  const [aeronetError, setAeronetError] = useState<string | null>(null);
  const [tip, setTip] = useState<{ s: StationObs; x: number; y: number; flip: boolean } | null>(null);
  const [saved, setSaved] = useState<SavedItem[]>([]);

  const [place, setPlace] = useState<Place | null>(null);
  const [start, setStart] = useState(0);
  const [options, setOptions] = useState<TraceOptions>({ direction: "backward", hours: 48, height: "centroid", group: "species" });
  const [trace, setTrace] = useState<Remote<TrajectoryResult>>(idle);
  const [point, setPoint] = useState<Remote<PointResult>>(idle);
  const [profile, setProfile] = useState<Remote<ProfileResult>>(idle);
  const [highlight, setHighlight] = useState<string | null>(null);
  const [isSaved, setIsSaved] = useState(false);
  const [saving, setSaving] = useState(false);
  const [saveError, setSaveError] = useState<string | null>(null);
  const traceAbort = useRef<AbortController | null>(null);
  const pointAbort = useRef<AbortController | null>(null);
  const autoplay = useRef(true);

  /* ---------- 渲染器 ---------- */
  useEffect(() => {
    if (!canvas.current || !overlay.current) return;
    const small = matchMedia("(max-width: 767px)").matches;
    const n = small ? 6144 : 12288;
    let r: Renderer;
    try {
      r = new Renderer(canvas.current, overlay.current, {
        onTime: setTime,
        onPlaying: setPlaying,
        onBuffering: setBuffering,
        onQuantum: setQuantum,
        onSelect: (lat, lon) => selectRef.current({ lat, lon, name: nearestPlace(lat, lon) }),
        onStation: (s, x, y) => setTip(s ? { s, x, y, flip: x > (overlay.current?.clientWidth ?? 0) - 240 } : null),
        onLoaded: setLoaded,
        onError: setFrameError,
      }, n);
    } catch (e) {
      // eslint-disable-next-line react-hooks/set-state-in-effect
      setMapError(message(e));
      return;
    }
    setCount(n);
    renderer.current = r;
    return () => {
      r.destroy();
      renderer.current = null;
    };
  }, []);

  /* ---------- 数据目录：更新期间每 4 秒查询一次 ---------- */
  useEffect(() => {
    let timer = 0;
    let stop = false;
    const poll = async () => {
      let wait = 5 * 60_000;
      try {
        const c = await json<FramesResponse>("/api/frames");
        if (stop) return;
        setCatalog(c);
        setCatalogError(null);
        setNow(Date.now());
        const r = renderer.current;
        if (r && c.frames.length > 1) {
          r.setFrames(c.frames);
          if (autoplay.current) {
            autoplay.current = false;
            setTime(Date.now());
            r.setTime(Date.now());
            r.setPlaying(!matchMedia("(prefers-reduced-motion: reduce)").matches);
          }
        }
        if (c.ingest.status === "running") wait = 4000;
      } catch (e) {
        if (stop) return;
        setCatalogError(message(e));
        wait = 8000;
      }
      timer = window.setTimeout(poll, wait);
    };
    void poll();
    json<SavedItem[]>("/api/saved").then((s) => !stop && setSaved(s)).catch(() => undefined);
    return () => {
      stop = true;
      clearTimeout(timer);
    };
  }, []);

  useEffect(() => renderer.current?.setEnabled(enabled), [enabled]);
  useEffect(() => renderer.current?.setLayer(layer), [layer]);
  useEffect(() => renderer.current?.setCount(count), [count]);
  useEffect(() => renderer.current?.setTrail(trail), [trail]);
  useEffect(() => renderer.current?.setSpeed(speed), [speed]);
  useEffect(() => renderer.current?.setMode(mode), [mode]);
  useEffect(() => renderer.current?.setHighlight(highlight), [highlight]);
  useEffect(() => renderer.current?.setMarker(place), [place]);
  useEffect(() => renderer.current?.setTrajectory(trace.data), [trace.data]);
  useEffect(() => renderer.current?.setStations(showStations ? (aeronet?.stations ?? null) : null), [showStations, aeronet]);

  const toggleStations = (on: boolean) => {
    setShowStations(on);
    if (!on) setTip(null);
    if (on && !aeronet) {
      setAeronetError(null);
      json<AeronetResponse>("/api/aeronet").then(setAeronet).catch((e) => setAeronetError(message(e)));
    }
  };

  /* ---------- 单点追溯 ---------- */
  const runTrace = useCallback(async (p: Place, t: number, o: TraceOptions) => {
    traceAbort.current?.abort();
    const ac = (traceAbort.current = new AbortController());
    setTrace((s) => ({ ...s, loading: true, error: null }));
    setIsSaved(false);
    setSaveError(null);
    try {
      const data = await json<TrajectoryResult>("/api/trajectories", {
        method: "POST", signal: ac.signal, headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ lat: p.lat, lon: p.lon, start: t, ...o }),
      });
      setTrace({ data, error: null, loading: false });
      // 从轨迹的最早时刻开始播放，粒子会沿路径走完全程
      renderer.current?.setTime(Math.min(data.times[0], data.times[data.times.length - 1]));
    } catch (e) {
      if (!ac.signal.aborted) setTrace({ data: null, error: message(e), loading: false });
    }
  }, []);

  const loadPoint = useCallback((p: Place, t: number) => {
    pointAbort.current?.abort();
    const ac = (pointAbort.current = new AbortController());
    const q = `lat=${p.lat.toFixed(3)}&lon=${p.lon.toFixed(3)}`;
    setPoint({ data: null, error: null, loading: true });
    setProfile({ data: null, error: null, loading: true });
    json<PointResult>(`/api/point?${q}`, { signal: ac.signal })
      .then((data) => setPoint({ data, error: null, loading: false }))
      .catch((e) => !ac.signal.aborted && setPoint({ data: null, error: message(e), loading: false }));
    json<ProfileResult>(`/api/profile?${q}&time=${Math.round(t)}`, { signal: ac.signal })
      .then((data) => setProfile({ data, error: null, loading: false }))
      .catch((e) => !ac.signal.aborted && setProfile({ data: null, error: message(e), loading: false }));
  }, []);

  const select = (p: Place, fly = false) => {
    if (!catalog || catalog.frames.length < 2) return;
    // 已有轨迹在播放时，沿用原来的到达时刻，便于比较不同地点
    const t = place && trace.data ? start : time;
    setPlace(p);
    setStart(t);
    setHighlight(null);
    if (fly) renderer.current?.flyTo(p.lon, p.lat);
    setTrace(idle());
    void runTrace(p, t, options);
    loadPoint(p, t);
  };
  useEffect(() => {
    selectRef.current = select;
  });

  const close = () => {
    traceAbort.current?.abort();
    pointAbort.current?.abort();
    setPlace(null);
    setTrace(idle());
    setHighlight(null);
  };

  const save = async () => {
    if (!trace.data || !place) return;
    setSaving(true);
    setSaveError(null);
    const name = `${place.name ?? fmtLatLon(place.lat, place.lon)} ${fmtDay(start)}`;
    try {
      await json("/api/saved", {
        method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ name, result: trace.data }),
      });
      setIsSaved(true);
      setSaved(await json<SavedItem[]>("/api/saved"));
    } catch (e) {
      setSaveError(message(e));
    } finally {
      setSaving(false);
    }
  };
  const openSaved = async (id: number) => {
    try {
      const { result } = await json<{ result: TrajectoryResult }>(`/api/saved/${id}`);
      traceAbort.current?.abort();
      const p = { lat: result.lat, lon: result.lon, name: nearestPlace(result.lat, result.lon) };
      setPlace(p);
      setStart(result.start);
      setOptions({
        direction: result.direction, hours: result.requestedHours <= 24 ? 24 : 48, height: result.height, group: result.group,
      });
      setTrace({ data: result, error: null, loading: false });
      setIsSaved(true);
      setSaveError(null);
      loadPoint(p, result.start);
      renderer.current?.flyTo(p.lon, p.lat);
      renderer.current?.setTime(Math.min(result.times[0], result.times[result.times.length - 1]));
    } catch (e) {
      setFrameError(message(e));
    }
  };
  const deleteSaved = async (id: number) => {
    const before = saved;
    setSaved(saved.filter((s) => s.id !== id));
    const res = await fetch(`/api/saved/${id}`, { method: "DELETE" }).catch(() => null);
    if (!res?.ok) setSaved(before);
  };

  const frames = catalog?.frames ?? [];
  const current = frames.length ? frames.reduce((a, b) => (Math.abs(b.time - time) < Math.abs(a.time - time) ? b : a)) : null;
  const waiting = !mapError && frames.length < 2;
  const seek = (t: number) => renderer.current?.setTime(t);

  return (
    <main
      className={`flex min-h-dvh flex-col lg:grid lg:h-dvh lg:grid-rows-[minmax(0,1fr)] lg:overflow-hidden ${
        place ? "lg:grid-cols-[288px_minmax(0,1fr)_368px]" : "lg:grid-cols-[288px_minmax(0,1fr)]"
      }`}
    >
      <div className="order-3 min-h-0 border-t border-line lg:order-1 lg:border-t-0">
        <ControlPanel
          enabled={enabled} burden={current?.burden ?? null} quantum={quantum} layer={layer} count={count} trail={trail}
          ingest={catalog?.ingest ?? null} loadError={catalogError} showStations={showStations} aeronet={aeronet}
          aeronetError={aeronetError} saved={saved} onEnabled={setEnabled} onLayer={setLayer} onCount={setCount}
          onTrail={setTrail} onStations={toggleStations} onPlace={(p) => select(p, true)} onOpenSaved={openSaved}
          onDeleteSaved={deleteSaved}
        />
      </div>

      <div className="order-1 flex min-h-0 min-w-0 flex-col lg:order-2">
        <div className="relative h-[58dvh] min-h-0 lg:h-auto lg:flex-1">
          <canvas ref={canvas} className="absolute inset-0 size-full" />
          <canvas
            ref={overlay} tabIndex={0} role="application"
            aria-label="气溶胶粒子地图。方向键平移，加减键缩放，回车追溯视野中心的粒子"
            className="map-surface absolute inset-0 size-full touch-none"
          />
          <div className="absolute right-3 top-3 flex items-start gap-2">
            <div className="rounded-[5px] border border-line bg-panel p-[3px]">
              <Segmented
                label="投影" hideLabel value={mode} onChange={setMode}
                options={[{ value: "globe", label: "球面" }, { value: "flat", label: "平面" }]}
              />
            </div>
            <div className="flex flex-col divide-y divide-line overflow-hidden rounded-[5px] border border-line bg-panel">
              {([["放大", 1.4, "M7 2v10M2 7h10"], ["缩小", 1 / 1.4, "M2 7h10"]] as const).map(([l, f, d]) => (
                <button key={l} type="button" aria-label={l} onClick={() => renderer.current?.zoomBy(f)} className="grid size-9 place-items-center hover:bg-wash focus-visible:-outline-offset-2">
                  <svg width="14" height="14" viewBox="0 0 14 14" stroke="currentColor" strokeWidth="1.8" aria-hidden><path d={d} /></svg>
                </button>
              ))}
            </div>
          </div>
          {tip && (
            <div
              className="pointer-events-none absolute z-10 w-max max-w-[220px] rounded-[5px] bg-ink px-3 py-2 text-[13px] leading-snug text-white"
              style={{ left: Math.max(8, tip.x + 14), top: Math.max(8, tip.y - 14), transform: tip.flip ? "translateX(calc(-100% - 28px))" : undefined }}
            >
              <div className="font-semibold">{tip.s.site.replaceAll("_", " ")}</div>
              <div>实测光学厚度 {tip.s.aod550.toFixed(2)}（{tip.s.day.slice(5)}）</div>
              {tip.s.model != null && <div>GEOS-FP 同日 {tip.s.model.toFixed(2)}</div>}
              {tip.s.angstrom != null && <div>Ångström 指数 {tip.s.angstrom.toFixed(2)}</div>}
            </div>
          )}
          {(mapError || waiting) && (
            <div className="pointer-events-none absolute inset-0 grid place-items-center p-6">
              <p className={`max-w-sm rounded-[5px] border border-line bg-panel px-4 py-3 text-center ${mapError ? "text-alert" : ""}`} role="status">
                {mapError ?? (catalogError
                  ? `${catalogError}，正在重试`
                  : catalog?.ingest.status === "error"
                    ? "NASA 数据服务暂时没有响应，稍后会自动重试"
                    : "首次启动，正在从 NASA 下载粒子场。第一批时次就绪后会自动开始播放。")}
              </p>
            </div>
          )}
          {!waiting && !mapError && (frameError || !place) && (
            <p className={`pointer-events-none absolute bottom-3 left-1/2 w-max max-w-[92%] -translate-x-1/2 rounded-[5px] border border-line bg-panel px-3 py-1.5 text-center text-[13px] ${frameError ? "text-alert" : "text-soft"}`} role="status">
              {frameError ?? "点击任意位置，追溯那里的粒子从哪里来"}
            </p>
          )}
        </div>
        <TimeBar
          frames={frames} loaded={loaded} time={time} now={now} playing={playing} buffering={buffering} speed={speed}
          onTime={seek} onPlay={(p) => renderer.current?.setPlaying(p)} onSpeed={setSpeed}
        />
      </div>

      {place && (
        <div className="order-2 min-h-0 lg:order-3">
          <PointPanel
            place={place} start={start} time={time} options={options} trace={trace} point={point} profile={profile}
            enabled={enabled} highlight={highlight} saved={isSaved} saving={saving} saveError={saveError}
            onOptions={(o) => { setOptions(o); setHighlight(null); void runTrace(place, start, o); }}
            onHighlight={setHighlight} onClose={close} onSave={save}
            onRestart={() => { setStart(time); void runTrace(place, time, options); loadPoint(place, time); }}
            onRetry={() => void runTrace(place, start, options)} onPickTime={seek}
          />
        </div>
      )}
    </main>
  );
}
