import { useCallback, useEffect, useMemo, useRef, useState } from 'react';
import { Maximize2, Minus, Plus, RotateCcw } from 'lucide-react';
import { ControlMenu } from './components/ControlMenu';
import { EarthViewport, type EarthViewportHandle } from './components/EarthViewport';
import { AboutModal, DateChooserModal, SettingsModal } from './components/Modals';
import { SatellitePanel } from './components/SatellitePanel';
import { SpotlightPanel } from './components/SpotlightPanel';
import { DEFAULT_SETTINGS, DEFAULT_STATE, MODES, OVERLAYS, getOverlayScalar, getTextValue } from './data/layers';
import {
  fetchAirField, fetchAurora, fetchMarineField, fetchSpotlight, fetchWeatherField, fetchWildfires,
  loadCachedField,
  sampleAir, sampleAurora, sampleMarine, sampleWeather,
} from './services/earthData';
import { DATA_SOURCES } from './services/provenance';
import type { AuroraGrid, DataProvenance, EarthSettings, EarthState, Era5Spotlight, FirePoint, GeoField, ModeId, SpotlightData } from './types';
import { formatCoord } from './data/layers';
import { loadSettings, loadStateFromHash, saveSettings, serializeStateToHash } from './utils/urlState';
import {
  clampToEra5Range, era5SupportsOverlay, fetchEra5Availability, fetchEra5Scalar,
  fetchEra5Wind, maxEra5Time, sampleEra5Scalar, sampleEra5Wind,
  type Era5Availability, type Era5ScalarGrid, type Era5WindGrid,
} from './services/arcoEra5';

export default function App() {
  const [state, setState] = useState<EarthState>(() => loadStateFromHash());
  const [settings, setSettings] = useState<EarthSettings>(() => loadSettings());
  const [surfaceWeather, setSurfaceWeather] = useState<GeoField | null>(() =>
    loadCachedField('weather', 10, 'surface', true, new Date().toISOString()));
  const [levelWeather, setLevelWeather] = useState<GeoField | null>(null);
  const [marineField, setMarineField] = useState<GeoField | null>(() =>
    loadCachedField('marine', 10, 'surface', true, new Date().toISOString()));
  const [airField, setAirField] = useState<GeoField | null>(() =>
    loadCachedField('air', 12, 'surface', true, new Date().toISOString()));
  const [aurora, setAurora] = useState<AuroraGrid | null>(null);
  const [era5Wind, setEra5Wind] = useState<Era5WindGrid | null>(null);
  const [era5Scalar, setEra5Scalar] = useState<Era5ScalarGrid | null>(null);
  const [era5ScalarStatus, setEra5ScalarStatus] = useState<string>('');
  const [era5Status, setEra5Status] = useState<string>('');
  const [era5Avail, setEra5Avail] = useState<Era5Availability | null>(null);

  // 启动时读取一次 ARCO 元数据：日期面板与「来源」行都要显示 ERA5 起止范围
  useEffect(() => {
    const controller = new AbortController();
    fetchEra5Availability(controller.signal)
      .then(setEra5Avail)
      .catch(() => { /* 元数据读不到时面板回落到 1940-01-01 常量 */ });
    return () => controller.abort();
  }, []);
  const [fires, setFires] = useState<FirePoint[]>([]);
  const [spotlightData, setSpotlightData] = useState<SpotlightData | null>(null);
  const [spotlightLoading, setSpotlightLoading] = useState(false);
  const [progress, setProgress] = useState<{ value: number; status: string; error?: string }>({ value: 0.14, status: '正在连接全球模式数据…' });
  const [retryKey, setRetryKey] = useState(0);

  // ---- ARCO-ERA5 0.25° 风场（再分析，逐小时全球网格）----
  useEffect(() => {
    if (settings.windSource !== 'era5' || state.animation !== 'wind') {
      setEra5Wind(null);
      setEra5Status('');
      return;
    }
    const controller = new AbortController();
    let cancelled = false;
    (async () => {
      setEra5Status('正在读取 ERA5 再分析网格…');
      try {
        const avail: Era5Availability = await fetchEra5Availability(controller.signal);
        const target = state.isNow ? maxEra5Time(avail) : state.timestamp;
        const clamped = clampToEra5Range(target, avail);
        if (!state.isNow && Date.parse(clamped) !== Date.parse(state.timestamp)) {
          // 超出再分析范围：把时间轴挪到最新可用整点，并明确告知
          setNoticeBanner(
            `ERA5 再分析只到 ${avail.provisionalStop}（ERA5T 初判），已自动切换到 ${clamped.slice(0, 16).replace('T', ' ')} UTC。`
          );
          setState(prev => ({ ...prev, isNow: false, timestamp: clamped }));
        }
        const grid = await fetchEra5Wind(clamped, controller.signal);
        if (cancelled) return;
        setEra5Wind(grid);
        setEra5Status('');
      } catch (err) {
        if (cancelled || controller.signal.aborted) return;
        setEra5Wind(null);
        setEra5Status(err instanceof Error ? err.message : 'ERA5 取数失败');
        setProgress(p => ({ ...p, error: err instanceof Error ? err.message : 'ERA5 取数失败' }));
      }
    })();
    return () => { cancelled = true; controller.abort(); };
  }, [settings.windSource, state.animation, state.isNow, state.timestamp, retryKey]);

  // ---- ARCO-ERA5 标量图层（温度 / 气压 / 云水量 / 湿度 / 露点 / 可降水量 / CAPE / 风功率）----
  useEffect(() => {
    const supported = settings.windSource === 'era5'
      && era5SupportsOverlay(state.overlay, state.level);
    if (!supported) {
      setEra5Scalar(null);
      setEra5ScalarStatus('');
      return;
    }
    const controller = new AbortController();
    let cancelled = false;
    (async () => {
      setEra5ScalarStatus('正在读取 ERA5 标量网格…');
      try {
        const avail = await fetchEra5Availability(controller.signal);
        const target = state.isNow ? maxEra5Time(avail) : state.timestamp;
        const clamped = clampToEra5Range(target, avail);
        const grid = await fetchEra5Scalar(state.overlay, clamped, controller.signal);
        if (cancelled) return;
        setEra5Scalar(grid);
        setEra5ScalarStatus('');
      } catch (err) {
        if (cancelled || controller.signal.aborted) return;
        setEra5Scalar(null);
        setEra5ScalarStatus(err instanceof Error ? err.message : 'ERA5 标量取数失败');
      }
    })();
    return () => { cancelled = true; controller.abort(); };
  }, [settings.windSource, state.overlay, state.level, state.isNow, state.timestamp, retryKey]);

  const [noticeBanner, setNoticeBanner] = useState<string | null>(null);
  const [modal, setModal] = useState<'date' | 'settings' | 'about' | 'satellite' | null>(null);
  const [hoverCoords, setHoverCoords] = useState<[number, number] | null>(null);
  const [colorbarValue, setColorbarValue] = useState<number | null>(null);
  const viewportRef = useRef<EarthViewportHandle>(null);
  const apiAbortRef = useRef<AbortController | null>(null);
  const spotlightAbortRef = useRef<AbortController | null>(null);
  const toastTimerRef = useRef<number | null>(null);
  const loadedSurfaceSignatureRef = useRef<string | null>(null);

  const patchState = useCallback((patch: Partial<EarthState>) => {
    setState(prev => ({ ...prev, ...patch }));
  }, []);

  const patchSettings = useCallback((patch: Partial<EarthSettings>) => {
    setSettings(prev => {
      const next = { ...prev, ...patch };
      saveSettings(next);
      return next;
    });
  }, []);

  const showToast = useCallback((msg: string, duration = 3600) => {
    setNoticeBanner(msg);
    if (toastTimerRef.current) window.clearTimeout(toastTimerRef.current);
    toastTimerRef.current = window.setTimeout(() => setNoticeBanner(null), duration);
  }, []);

  // Persist current view to URL hash
  useEffect(() => {
    const hash = serializeStateToHash(state);
    if (window.location.hash !== hash) window.history.replaceState(null, '', hash);
  }, [state]);

  // Listen to browser back/forward hash changes
  useEffect(() => {
    const onHash = () => {
      const parsed = loadStateFromHash();
      setState({ ...parsed, menuOpen: false });
      if (parsed.spotlight) setSpotlightData(null);
    };
    window.addEventListener('hashchange', onHash);
    return () => window.removeEventListener('hashchange', onHash);
  }, []);

  const overlayDef = OVERLAYS[state.overlay] ?? OVERLAYS.wind;
  const activeWeather = useMemo(() => {
    if (state.mode === 'air' && state.level !== 'surface' && levelWeather && levelWeather.level === state.level) {
      return levelWeather;
    }
    return surfaceWeather;
  }, [surfaceWeather, levelWeather, state.mode, state.level]);

  const gridStep = state.hd ? 5 : 10;
  const airStep = state.hd ? 6 : 12;
  const marineStep = state.hd ? 5 : 10;

  // Core global data fetching: weather, marine, air, aurora
  useEffect(() => {
    const controller = new AbortController();
    apiAbortRef.current?.abort();
    apiAbortRef.current = controller;
    const { mode, overlay, animation, level, isNow, timestamp } = state;

    const needsWeather = mode === 'air' || mode === 'chem' || mode === 'particulates' || animation === 'wind';
    const needsMarine = mode === 'ocean' || mode === 'bio' || animation === 'currents' || animation === 'primary_waves';
    const needsAir = mode === 'chem' || mode === 'particulates';
    const needsAurora = mode === 'space' || overlay === 'aurora';
    const needsLevel = mode === 'air' && level !== 'surface';

    const isHistorical = !isNow && Date.parse(timestamp) < Date.now() - 7 * 86400000;
    const effectiveWeatherStep = isHistorical ? Math.min(gridStep, 10) : gridStep;
    const surfaceSignature = `surface:${effectiveWeatherStep}:${isNow ? 'now' : timestamp.slice(0, 13)}`;

    setProgress(prev => ({ ...prev, value: Math.max(prev.value, 0.22), status: isNow ? '正在加载全球实时数据…' : `正在加载 ${timestamp.slice(0, 16).replace('T', ' ')} UTC 数据…` }));

    if (needsWeather && loadedSurfaceSignatureRef.current !== surfaceSignature) {
      if (isNow && surfaceWeather && surfaceWeather.latStep === effectiveWeatherStep) {
        loadedSurfaceSignatureRef.current = surfaceSignature;
        setProgress(p => ({ ...p, value: 0.65, status: '实时气象数据已就绪', error: undefined }));
      } else {
        fetchWeatherField({ step: effectiveWeatherStep, level: 'surface', isNow, timestamp, signal: controller.signal })
          .then(field => {
            if (controller.signal.aborted) return;
            loadedSurfaceSignatureRef.current = surfaceSignature;
            setSurfaceWeather(field);
            setProgress(p => ({ ...p, value: 0.65, status: '实时气象数据已就绪', error: undefined }));
          })
          .catch(err => {
            if (controller.signal.aborted) return;
            setSurfaceWeather(null);
            setProgress(p => ({
              ...p, value: 0.8,
              status: '气象数据获取失败（不使用合成替代数据）',
              error: err instanceof Error ? err.message : String(err),
            }));
          });
      }
    }

    if (needsLevel) {
      if (!levelWeather || levelWeather.level !== level || levelWeather.latStep !== effectiveWeatherStep) {
        setProgress(p => ({ ...p, value: 0.45, status: `正在加载 ${level} 等压面数据…` }));
        fetchWeatherField({ step: effectiveWeatherStep, level, isNow, timestamp, signal: controller.signal })
          .then(field => {
            if (controller.signal.aborted) return;
            setLevelWeather(field);
            setProgress(p => ({ ...p, value: 0.85, status: `${level} 气压层已就绪`, error: undefined }));
          })
          .catch(err => {
            if (controller.signal.aborted) return;
            setLevelWeather(null);
            setProgress(p => ({
              ...p, value: 0.85,
              status: `${level} 气压层加载失败（不使用合成替代数据）`,
              error: err instanceof Error ? err.message : String(err),
            }));
          });
      }
    }

    if (needsMarine) {
      if (!marineField || marineField.latStep !== marineStep || (!isNow && marineField.validTime.slice(0, 16) !== timestamp.slice(0, 16))) {
        setProgress(p => ({ ...p, value: 0.42, status: '正在加载海洋洋流、波浪与海温…' }));
        fetchMarineField({ step: marineStep, isNow, timestamp, signal: controller.signal })
          .then(field => {
            if (controller.signal.aborted) return;
            setMarineField(field);
            setProgress(p => ({ ...p, value: 0.85, status: '海洋模式数据已就绪', error: undefined }));
          })
          .catch(err => {
            if (controller.signal.aborted) return;
            setMarineField(null);
            setProgress(p => ({
              ...p, value: 0.85,
              status: '海洋数据获取失败（不使用合成替代数据）',
              error: err instanceof Error ? err.message : String(err),
            }));
          });
      }
    }

    if (needsAir) {
      if (!airField || airField.latStep !== airStep || (!isNow && airField.validTime.slice(0, 16) !== timestamp.slice(0, 16))) {
        setProgress(p => ({ ...p, value: 0.42, status: '正在加载 CAMS 大气成分与颗粒物…' }));
        fetchAirField({ step: airStep, isNow, timestamp, signal: controller.signal })
          .then(field => {
            if (controller.signal.aborted) return;
            setAirField(field);
            setProgress(p => ({ ...p, value: 0.85, status: 'CAMS 大气数据已就绪', error: undefined }));
          })
          .catch(err => {
            if (controller.signal.aborted) return;
            setAirField(null);
            setProgress(p => ({
              ...p, value: 0.85,
              status: 'CAMS 数据获取失败（不使用合成替代数据）',
              error: err instanceof Error ? err.message : String(err),
            }));
          });
      }
    }

    if (needsAurora && !aurora) {
      setProgress(p => ({ ...p, value: 0.5, status: '正在加载 NOAA OVATION 极光…' }));
      fetchAurora(controller.signal)
        .then(data => {
          if (controller.signal.aborted) return;
          setAurora(data);
          setProgress(p => ({ ...p, value: 0.95, status: 'NOAA 实时极光已就绪' }));
        })
        .catch(() => { if (!controller.signal.aborted) showToast('极光数据暂不可用'); });
    }

    const doneTimer = window.setTimeout(() => {
      if (!controller.signal.aborted) setProgress(p => ({ ...p, value: 1, status: '' }));
    }, 6000);
    return () => {
      controller.abort();
      window.clearTimeout(doneTimer);
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [state.mode, state.overlay, state.animation, state.level, state.isNow, state.timestamp, gridStep, airStep, marineStep, retryKey]);

  // Fetch NASA wildfires lazily when bio annotation enabled
  useEffect(() => {
    if (state.annotation !== 'fires' || fires.length > 0) return;
    fetchWildfires().then(setFires).catch(() => showToast('NASA 活跃火点数据暂不可用'));
  }, [state.annotation, fires.length, showToast]);

  // ERA5 模式下，打点面板直接采样已加载的 ERA5 网格：与图面完全一致，且零额外请求
  const era5Spotlight = useMemo<Era5Spotlight | null>(() => {
    if (!state.spotlight || settings.windSource !== 'era5') return null;
    const [lon, lat] = state.spotlight;
    const out: Era5Spotlight = {};

    if (era5Wind) {
      const { u, v, speed } = sampleEra5Wind(era5Wind, lon, lat);
      if (Number.isFinite(speed)) {
        out.windSpeed = speed;
        // u 东向、v 北向 → 气象风向（风的来向）
        out.windDirection = (Math.atan2(-u, -v) * 180 / Math.PI + 360) % 360;
        out.validTime = era5Wind.validTime;
        out.provisional = era5Wind.provisional;
      }
    }

    if (era5Scalar && era5SupportsOverlay(state.overlay, state.level)) {
      const value = sampleEra5Scalar(era5Scalar, lon, lat);
      if (Number.isFinite(value)) {
        const def = OVERLAYS[state.overlay];
        out.scalarValue = value;
        out.scalarUnit = era5Scalar.unit;
        out.scalarLabel = def?.label ?? state.overlay;
        out.scalarDerived = era5Scalar.derived;
        out.validTime = out.validTime ?? era5Scalar.validTime;
        out.provisional = out.provisional ?? era5Scalar.provisional;
      }
    }

    return Object.keys(out).length ? out : null;
  }, [state.spotlight, settings.windSource, era5Wind, era5Scalar, state.overlay, state.level]);

  // Fetch spotlight point data on click
  useEffect(() => {
    if (!state.spotlight) {
      setSpotlightData(null);
      return;
    }
    spotlightAbortRef.current?.abort();
    const controller = new AbortController();
    spotlightAbortRef.current = controller;
    setSpotlightLoading(true);
    setSpotlightData(null);
    fetchSpotlight(state.spotlight[0], state.spotlight[1], state.level, controller.signal)
      .then(data => {
        if (!controller.signal.aborted) {
          setSpotlightData({
            ...data,
            lon: state.spotlight![0],
            lat: state.spotlight![1],
            elevation: data.elevation,
            gridLat: data.gridLat,
            gridLon: data.gridLon,
            fetchedAt: Date.now(),
          });
          setSpotlightLoading(false);
        }
      })
      .catch(err => {
        if (!controller.signal.aborted) {
          setSpotlightLoading(false);
          showToast(`位置数据加载失败：${err instanceof Error ? err.message : String(err)}`);
        }
      });
    return () => controller.abort();
  }, [state.spotlight?.[0], state.spotlight?.[1], state.level, showToast]);

  const handleModeChange = useCallback((mode: ModeId) => {
    const def = MODES.find(m => m.id === mode);
    if (!def) return;
    setState(prev => ({
      ...prev,
      mode,
      overlay: def.defaultOverlay,
      animation: def.defaultAnimation,
      level: mode === 'air' ? prev.level : 'surface',
      animationEnabled: mode === 'space' ? false : true,
      annotation: mode === 'bio' ? prev.annotation : 'none',
    }));
  }, []);

  const handleStepTime = useCallback((step: -2 | -1 | 1 | 2) => {
    setState(prev => {
      const base = prev.isNow ? Date.now() : Date.parse(prev.timestamp);
      let deltaMs = 3 * 3600000;
      if (prev.mode === 'ocean' || prev.mode === 'bio') deltaMs = Math.abs(step) === 2 ? 5 * 86400000 : 86400000;
      else if (prev.mode === 'space') deltaMs = Math.abs(step) === 2 ? 3600000 : 5 * 60000;
      else if (prev.mode === 'chem' || prev.mode === 'particulates') deltaMs = Math.abs(step) === 2 ? 8 * 3600000 : 3600000;
      else deltaMs = Math.abs(step) === 2 ? 86400000 : 3 * 3600000;
      const nextIso = new Date(base + step * deltaMs).toISOString();
      return { ...prev, isNow: false, timestamp: nextIso };
    });
  }, []);

  const handleLocate = useCallback(() => {
    if (!navigator.geolocation) {
      showToast('当前浏览器不支持地理定位');
      return;
    }
    showToast('正在请求当前位置…', 2000);
    navigator.geolocation.getCurrentPosition(
      pos => {
        setState(prev => ({ ...prev, center: [pos.coords.longitude, pos.coords.latitude], zoom: prev.zoom < 1.3 ? 1.85 : prev.zoom, projection: 'orthographic' }));
        showToast(`已定位到 ${formatCoord(pos.coords.longitude, pos.coords.latitude)}`);
      },
      () => showToast('未能获取定位权限，请检查浏览器设置'),
      { enableHighAccuracy: false, timeout: 8000 },
    );
  }, [showToast]);

  const handleShare = useCallback(async () => {
    const url = `${window.location.origin}${window.location.pathname}${serializeStateToHash(state)}`;
    try {
      await navigator.clipboard.writeText(url);
      showToast('已复制当前地球视图的分享链接');
    } catch {
      window.prompt('复制以下分享链接：', url);
    }
  }, [state, showToast]);

  const handleSnapshot = useCallback(() => {
    const dataUrl = viewportRef.current?.exportSnapshot();
    if (!dataUrl) {
      showToast('快照导出失败');
      return;
    }
    const link = document.createElement('a');
    link.href = dataUrl;
    link.download = `earth-visiable-${state.mode}-${Date.now()}.png`;
    link.click();
    showToast('已保存当前地球快照 PNG');
  }, [state.mode, showToast]);

  const handleFullscreen = useCallback(() => {
    if (document.fullscreenElement) document.exitFullscreen().catch(() => {});
    else document.documentElement.requestFullscreen?.().catch(() => showToast('浏览器不允许全屏模式'));
  }, [showToast]);

  // Keyboard shortcuts
  useEffect(() => {
    const onKeyDown = (e: KeyboardEvent) => {
      const tag = (e.target as HTMLElement)?.tagName;
      if (tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT') return;
      if (e.key === 'Escape') {
        setModal(null);
        setState(prev => ({ ...prev, menuOpen: false }));
      } else if (e.code === 'Space') {
        e.preventDefault();
        setState(prev => ({ ...prev, animationEnabled: !prev.animationEnabled }));
      } else if (e.key === 'ArrowLeft') {
        e.preventDefault();
        handleStepTime(e.shiftKey ? -2 : -1);
      } else if (e.key === 'ArrowRight') {
        e.preventDefault();
        handleStepTime(e.shiftKey ? 2 : 1);
      } else if (e.key.toLowerCase() === 'g') {
        setState(prev => ({ ...prev, showGrid: !prev.showGrid }));
      } else if (e.key.toLowerCase() === 'h') {
        setState(prev => ({ ...prev, hd: !prev.hd }));
      } else if (e.key === '+' || e.key === '=') {
        setState(prev => ({ ...prev, zoom: Math.min(5, prev.zoom * 1.3) }));
      } else if (e.key === '-') {
        setState(prev => ({ ...prev, zoom: Math.max(0.5, prev.zoom / 1.3) }));
      }
    };
    window.addEventListener('keydown', onKeyDown);
    return () => window.removeEventListener('keydown', onKeyDown);
  }, [handleStepTime]);

  const handleHover = useCallback((coords: [number, number] | null) => setHoverCoords(coords), []);

  const hoverScalar = useMemo(() => {
    if (!hoverCoords) return null;
    if (state.overlay === 'aurora') return `${(sampleAurora(aurora, hoverCoords[0], hoverCoords[1]) * 100).toFixed(0)} %`;
    const w = sampleWeather(activeWeather, hoverCoords[0], hoverCoords[1]) ?? sampleWeather(surfaceWeather, hoverCoords[0], hoverCoords[1]) ?? undefined;
    const m = sampleMarine(marineField, hoverCoords[0], hoverCoords[1]) ?? undefined;
    const a = sampleAir(airField, hoverCoords[0], hoverCoords[1]) ?? undefined;
    const scalar = getOverlayScalar(w, m, a, state.overlay, state.level);
    return Number.isFinite(scalar) ? getTextValue(state.overlay, scalar, state.level, settings) : null;
  }, [hoverCoords, activeWeather, surfaceWeather, marineField, airField, state.overlay, state.level, aurora, settings]);

  const overlayQualifier = state.mode === 'air' || state.overlay === 'wind'
    ? ` @ ${state.level === 'surface' ? '地表' : state.level}`
    : '';
  const isLive = state.mode === 'air' || state.mode === 'chem' || state.mode === 'particulates'
    ? Boolean(surfaceWeather?.provenance)
    : state.mode === 'ocean' || state.mode === 'bio'
      ? Boolean(marineField?.provenance)
      : Boolean(aurora);

  const era5Active = settings.windSource === 'era5'
    && (era5Scalar !== null || (state.animation === 'wind' && era5Wind !== null));

  const activeProvenance: DataProvenance | undefined = era5Active
    ? DATA_SOURCES.arcoEra5
    : state.mode === 'ocean' || state.mode === 'bio' ? marineField?.provenance
    : state.mode === 'space' ? DATA_SOURCES.aurora
    : state.mode === 'chem' || state.mode === 'particulates' ? airField?.provenance
    : (state.level !== 'surface' ? levelWeather?.provenance : undefined) ?? surfaceWeather?.provenance;

  return (
    <div className="earth-app">
      <EarthViewport
        ref={viewportRef}
        state={state}
        settings={settings}
        weatherField={activeWeather}
        marineField={marineField}
        airField={airField}
        aurora={aurora}
        era5Wind={era5Wind}
        era5Scalar={era5Scalar}
        fires={fires}
        onMapClick={(lon, lat) => patchState({ spotlight: [lon, lat] })}
        onCenterChange={center => patchState({ center })}
        onPanChange={pan => patchState({ pan })}
        onZoomChange={zoom => patchState({ zoom })}
        onHoverChange={handleHover}
      />

      {/* Top centered info bar matching earth.nullschool.net */}
      <header className="infobar-container">
        <div className="infobar">
          <button className="info-date" onClick={() => setModal('date')} title="点击选择日期">
            <span>{state.isNow ? new Date().toLocaleDateString('zh-CN', { timeZone: settings.useLocalTime ? undefined : 'UTC' }).replace(/\//g, '-') : (settings.useLocalTime ? new Date(state.timestamp).toLocaleString('zh-CN', { hour12: false }).replace(/\//g, '-') : `${state.timestamp.slice(0, 16).replace('T', ' ')} UTC`)}</span>
            <span className="info-live-dot" data-live={isLive ? '1' : '0'} title={isLive ? '实时模式数据' : '数据加载中或参考场'} />
          </button>
          {settings.windSource === 'era5' && (
            <span
              className="info-era5"
              title={[
                era5Scalar ? `图层变量：${era5Scalar.variables.join(' + ')}（${era5Scalar.unit}）` : null,
                era5Scalar?.derived ? `推算方式：${era5Scalar.derived}` : null,
                era5Wind ? `风场：${era5Wind.source}` : null,
                (era5Wind ?? era5Scalar)?.provisional ? 'ERA5T 初判数据（未经最终质控）' : '定稿 ERA5',
                `有效时刻 ${(era5Wind ?? era5Scalar)?.validTime ?? ''}`,
                era5ScalarStatus || era5Status || null,
              ].filter(Boolean).join(' · ')}
            >
              ERA5 0.25°{era5Wind?.provisional ? ' · 初判' : ''}
            </span>
          )}
          <button className="info-satellite" onClick={() => setModal('satellite')} title="查看国家卫星气象中心 FY-4B 实况云图">风云卫星云图</button>
          <span className="info-sep" />
          <div className="info-overlay">
            <strong>{overlayDef.fullName}</strong><span>{overlayQualifier}</span>
            {colorbarValue !== null && !overlayDef.category && <span className="info-colorbar-val">· 色标 {colorbarValue.toFixed(overlayDef.decimals ?? 1)} {overlayDef.unit}</span>}
          </div>
          {hoverCoords && (
            <>
              <span className="info-sep" />
              <span className="info-hover">{formatCoord(hoverCoords[0], hoverCoords[1])}{hoverScalar ? ` · ${hoverScalar}` : ''}</span>
            </>
          )}
        </div>
      </header>

      {/* Bottom-left stacked spotlight and menu */}
      <div className="left-stack">
        <SpotlightPanel
          era5={era5Spotlight}
          state={state}
          settings={settings}
          data={spotlightData}
          loading={spotlightLoading}
          onSelectPoint={(lon, lat) => patchState({ spotlight: [lon, lat] })}
          onClose={() => patchState({ spotlight: null })}
          onSelectOverlay={(overlay, mode) => patchState({ overlay, ...(mode ? { mode } : {}) })}
          onCycleWindUnit={() => {
            const units: EarthSettings['windUnit'][] = ['km/h', 'm/s', 'kn', 'mph'];
            patchSettings({ windUnit: units[(units.indexOf(settings.windUnit) + 1) % units.length] });
          }}
          onCycleTempUnit={() => {
            const units: EarthSettings['tempUnit'][] = ['°C', '°F', 'K'];
            patchSettings({ tempUnit: units[(units.indexOf(settings.tempUnit) + 1) % units.length] });
          }}
        />

        {state.menuOpen && (
          <ControlMenu
            era5Avail={era5Avail}
            state={state}
            settings={settings}
            progress={progress}
            sourceOverride={era5Active
              ? `Copernicus ERA5（ARCO）· 0.25° 逐小时${era5Scalar ? ` · ${era5Scalar.variables.join(' + ')}${era5Scalar.derived ? '（' + era5Scalar.derived + '）' : ''}` : ''}`
              : null}
            onPatch={patchState}
            onModeChange={handleModeChange}
            onUpdateSettings={patchSettings}
            onStepTime={handleStepTime}
            onLocate={handleLocate}
            onOpenDate={() => setModal('date')}
            onOpenSettings={() => setModal('settings')}
            onOpenAbout={() => setModal('about')}
            onShare={handleShare}
            onSnapshot={handleSnapshot}
            onFullscreen={handleFullscreen}
            onColorbarHover={setColorbarValue}
          />
        )}

        <div className="earth-bar">
          <button className="earth-toggle" onClick={() => patchState({ menuOpen: !state.menuOpen })} aria-expanded={state.menuOpen} aria-label="显示或隐藏控制菜单">
            <span>Earth-visiable</span>
            <span className="menu-bars"><i /><i /><i /></span>
          </button>
          {(progress.value < 1 || progress.status) && (
            <div className="load-meter" title={progress.status || '数据加载中'}>
              <div className="load-meter-fill" style={{ width: `${Math.round(progress.value * 100)}%` }} />
            </div>
          )}
          <button className="level-pill" onClick={() => patchState({ level: state.level === 'surface' ? '250hPa' : 'surface', mode: 'air', overlay: state.overlay === 'currents' ? 'wind' : state.overlay })} title="快速切换地表 / 250 hPa 急流层">
            {state.level === 'surface' ? 'SFC' : state.level}
          </button>
        </div>
      </div>

      {/* Subtle right-side zoom controls */}
      <div className="zoom-tools" aria-label="缩放工具">
        <button onClick={() => patchState({ zoom: Math.min(5, state.zoom * 1.35) })} title="放大 (+)"><Plus size={15} /></button>
        <button onClick={() => patchState({ zoom: Math.max(0.5, state.zoom / 1.35) })} title="缩小 (-)"><Minus size={15} /></button>
        <button onClick={() => patchState({ zoom: 1, pan: [0, 0], center: [121, 27] })} title="重置视角"><RotateCcw size={14} /></button>
        <button onClick={handleFullscreen} title="全屏显示"><Maximize2 size={14} /></button>
      </div>

      {/* Toast notification */}
      {noticeBanner && <div className="toast-notice" role="status">{noticeBanner}</div>}

      {/* Explicit failure state: no synthetic or stale snapshot substitution */}
      {progress.error && (
        <div className="data-error-banner" role="alert">
          <span>{progress.status} · {progress.error}</span>
          <button onClick={() => setRetryKey(k => k + 1)}>重试</button>
        </div>
      )}

      {activeProvenance && (
        <div className="data-provenance" title={`${activeProvenance.dataset} · ${activeProvenance.resolution} · ${activeProvenance.license}${activeProvenance.note ? ` · ${activeProvenance.note}` : ''}`}>
          <a href={activeProvenance.url} target="_blank" rel="noreferrer">{activeProvenance.provider}</a>
          <span className="provenance-dataset">· {activeProvenance.dataset}</span>
        </div>
      )}

      {/* Modals */}
      {modal === 'date' && <DateChooserModal state={state} era5Avail={era5Avail} onSelectDate={iso => patchState({ isNow: false, timestamp: iso })} onClose={() => setModal(null)} />}
      {modal === 'settings' && (
        <SettingsModal
          settings={settings}
          state={state}
          onUpdateSettings={patchSettings}
          onUpdateState={patchState}
          onClose={() => setModal(null)}
          onReset={() => { setSettings(DEFAULT_SETTINGS); setState(DEFAULT_STATE); saveSettings(DEFAULT_SETTINGS); showToast('已恢复默认设置与视图'); }}
        />
      )}
      {modal === 'about' && <AboutModal onClose={() => setModal(null)} />}
      {modal === 'satellite' && <SatellitePanel onClose={() => setModal(null)} />}
    </div>
  );
}
