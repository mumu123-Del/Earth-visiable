import { useEffect, useRef, useState } from 'react';
import { Calendar, ChevronLeft, ChevronRight, ChevronsLeft, ChevronsRight, Crosshair, Download, Maximize2, Pause, Play, Settings2, Share2, X } from 'lucide-react';
import { ANIMATIONS, LEVELS, MODES, OVERLAYS, PROJECTIONS } from '../data/layers';
import type { EarthSettings, EarthState, ModeId } from '../types';
import { drawColorbar } from '../utils/color';
import type { Era5Availability } from '../services/arcoEra5';

interface ControlMenuProps {
  state: EarthState;
  settings: EarthSettings;
  progress: { value: number; status: string };
  onPatch: (patch: Partial<EarthState>) => void;
  onModeChange: (mode: ModeId) => void;
  onUpdateSettings: (patch: Partial<EarthSettings>) => void;
  onStepTime: (step: -2 | -1 | 1 | 2) => void;
  onLocate: () => void;
  onOpenDate: () => void;
  onOpenSettings: () => void;
  onOpenAbout: () => void;
  onShare: () => void;
  onSnapshot: () => void;
  onFullscreen: () => void;
  era5Avail?: Era5Availability | null;
  onColorbarHover: (value: number | null) => void;
  /** 当前图层若来自 ARCO-ERA5，用它覆盖默认的数据源说明 */
  sourceOverride?: string | null;
}

function timeStepLabels(mode: ModeId): [string, string, string, string] {
  if (mode === 'ocean' || mode === 'bio') return ['-5 天', '-1 天', '+1 天', '+5 天'];
  if (mode === 'space') return ['-1 小时', '-5 分钟', '+5 分钟', '+1 小时'];
  if (mode === 'chem' || mode === 'particulates') return ['-8 小时', '-1 小时', '+1 小时', '+8 小时'];
  return ['-1 天', '-3 小时', '+3 小时', '+1 天'];
}

function formatDisplayDate(iso: string, useLocal: boolean, isNow: boolean): string {
  if (isNow) {
    const d = new Date();
    return useLocal ? d.toLocaleString('zh-CN', { hour12: false }).replace(/\//g, '-') : `${d.toISOString().slice(0, 16).replace('T', ' ')} UTC`;
  }
  const d = new Date(iso);
  if (Number.isNaN(d.getTime())) return iso;
  return useLocal ? d.toLocaleString('zh-CN', { hour12: false }).replace(/\//g, '-') : `${d.toISOString().slice(0, 16).replace('T', ' ')} UTC`;
}

export function ControlMenu({
  state, settings, progress, onPatch, onModeChange, onUpdateSettings, onStepTime,
  onLocate, onOpenDate, onOpenSettings, onOpenAbout, onShare, onSnapshot, onFullscreen, onColorbarHover,
  sourceOverride, era5Avail,
}: ControlMenuProps) {
  const currentMode = MODES.find(m => m.id === state.mode) ?? MODES[0];
  const overlayDef = OVERLAYS[state.overlay];
  const colorbarRef = useRef<HTMLCanvasElement>(null);
  const [cursorPct, setCursorPct] = useState<number | null>(null);
  const [hoverTip, setHoverTip] = useState('');

  useEffect(() => {
    if (colorbarRef.current) drawColorbar(colorbarRef.current, overlayDef);
  }, [overlayDef]);

  const handleColorbarMove = (e: React.PointerEvent<HTMLCanvasElement>) => {
    const rect = e.currentTarget.getBoundingClientRect();
    const frac = Math.max(0, Math.min(1, (e.clientX - rect.left) / Math.max(1, rect.width)));
    setCursorPct(frac * 100);
    const logScale = overlayDef.max / Math.max(1e-6, Math.abs(overlayDef.min || overlayDef.max * 0.02)) > 180 && overlayDef.min >= 0;
    const val = logScale && overlayDef.min > 0
      ? overlayDef.min * Math.pow(overlayDef.max / overlayDef.min, frac)
      : overlayDef.min + frac * (overlayDef.max - overlayDef.min);
    onColorbarHover(val);
  };

  const navLabels = timeStepLabels(state.mode);
  // Ensure valid overlay when switching mode externally
  const modeOverlay = currentMode.overlays.includes(state.overlay) ? state.overlay : currentMode.defaultOverlay;
  void modeOverlay;

  return (
    <div id="menu" className="ctrl-menu card" role="dialog" aria-label="地球控制台">
      <div className="menu-panel">
        {/* Date Row */}
        <div className="menu-row">
          <div className="row-label">日期</div>
          <div className="row-sep" />
          <button className="menu-text-btn date-display" onClick={onOpenDate} title="选择历史或预报日期">
            {formatDisplayDate(state.timestamp, settings.useLocalTime, state.isNow)}
          </button>
          <button className="menu-icon-btn" onClick={() => onUpdateSettings({ useLocalTime: !settings.useLocalTime })} title="切换本地时间 / UTC">
            {settings.useLocalTime ? '本地' : 'UTC'}
          </button>
        </div>
        <div className={`era5-range-row ${settings.windSource === 'era5' ? 'active' : ''}`}>
          <span className="era5-range-label">ERA5 范围</span>
          <span className="era5-range-value">
            {era5Avail ? `${era5Avail.start} → ${era5Avail.finalStop}` : '1940-01-01 → 读取中…'}
          </span>
          {era5Avail && <span className="era5-range-note">ERA5T 至 {era5Avail.provisionalStop}</span>}
        </div>

        {/* Data Row */}
        <div className="menu-row">
          <div className="row-label">数据</div>
          <div className="row-sep" />
          <div className="menu-field">
            <strong>{overlayDef.fullName}</strong>
            {(state.mode === 'air' || overlayDef.id === 'wind') && (
              <span className="field-sub"> @ {state.level === 'surface' ? '地表' : state.level}</span>
            )}
            <span className="field-hint" title={overlayDef.description}>{overlayDef.description}</span>
          </div>
        </div>

        {/* Source Row */}
        <div className="menu-row">
          <div className="row-label">来源</div>
          <div className="row-sep" />
          <div className="menu-field source-field">{sourceOverride ?? overlayDef.source}</div>
        </div>

        {/* Color Scale Row */}
        <div className="menu-row">
          <div className="row-label">色标</div>
          <div className="row-sep" />
          <div className="colorbar-wrap" onPointerLeave={() => { setCursorPct(null); onColorbarHover(null); }}>
            <canvas
              ref={colorbarRef}
              className="colorbar-canvas"
              onPointerMove={handleColorbarMove}
              aria-label={`${overlayDef.fullName}色标`}
            />
            {cursorPct !== null && <div className="colorbar-cursor" style={{ left: `${cursorPct}%` }} />}
            {overlayDef.category && (
              <div className="colorbar-categories">
                {['正常', '观察', '警报', '1级', '2级', '3级', '4级', '5级'].map(c => <span key={c}>{c}</span>)}
              </div>
            )}
          </div>
        </div>

        {/* Control Row */}
        <div className="menu-row control-row">
          <div className="row-label">控制</div>
          <div className="row-sep" />
          <div className="menu-bunch">
            <button className="ctrl-btn" onClick={() => onPatch({ isNow: true, timestamp: new Date().toISOString() })} title="回到当前实时状况">现在</button>
            <button className="ctrl-btn icon-only" onClick={onOpenDate} title="选择日期"><Calendar size={14} /></button>
            <span className="inline-sep" />
            <button className="ctrl-btn icon-only" onClick={() => onStepTime(-2)} title={navLabels[0]}><ChevronsLeft size={14} /></button>
            <button className="ctrl-btn icon-only" onClick={() => onStepTime(-1)} title={navLabels[1]}><ChevronLeft size={14} /></button>
            <button className="ctrl-btn icon-only" onClick={() => onStepTime(1)} title={navLabels[2]}><ChevronRight size={14} /></button>
            <button className="ctrl-btn icon-only" onClick={() => onStepTime(2)} title={navLabels[3]}><ChevronsRight size={14} /></button>
            <span className="inline-sep" />
            <button className={`ctrl-btn ${state.showGrid ? 'selected' : ''}`} onClick={() => onPatch({ showGrid: !state.showGrid })} title="显示/隐藏经纬网格">网格</button>
            <button className={`ctrl-btn icon-only ${state.animationEnabled ? 'selected' : ''}`} onClick={() => onPatch({ animationEnabled: !state.animationEnabled })} title="播放/停止动态流线">
              {state.animationEnabled ? <Pause size={13} /> : <Play size={13} />}
            </button>
            <button className={`ctrl-btn ${state.hd ? 'selected' : ''}`} onClick={() => onPatch({ hd: !state.hd })} title="切换高清数据网格与地图细节">高清</button>
            <button
              className={`ctrl-btn ${settings.windSource === 'era5' ? 'selected' : ''}`}
              onClick={() => onUpdateSettings({ windSource: settings.windSource === 'era5' ? 'model' : 'era5' })}
              title={(
                settings.windSource === 'era5'
                  ? '当前风场来自 Copernicus ERA5（ARCO）0.25° 再分析网格，点击切回 Open-Meteo 模式数据'
                  : '当前风场来自 Open-Meteo 模式点网格（5°/10°），点击切换到 ERA5 0.25° 再分析网格'
              ) + (era5Avail
                ? `。ERA5 可用 ${era5Avail.start} → ${era5Avail.finalStop}（ERA5T 初判至 ${era5Avail.provisionalStop}）`
                : '')}
            >ERA5 0.25°</button>
            <button className="ctrl-btn icon-only" onClick={onLocate} title="飞往我的当前位置"><Crosshair size={14} /></button>
          </div>
        </div>

        {/* Modes Row */}
        <div className="menu-row">
          <div className="row-label">模式</div>
          <div className="row-sep" />
          <div className="menu-bunch" role="tablist">
            {MODES.map(m => (
              <button
                key={m.id}
                role="tab"
                aria-selected={state.mode === m.id}
                className={`ctrl-btn ${state.mode === m.id ? 'selected' : ''}`}
                onClick={() => onModeChange(m.id)}
                title={m.desc}
                onMouseEnter={() => setHoverTip(m.desc)}
              >{m.label}</button>
            ))}
          </div>
        </div>

        {/* Animation Row */}
        <div className="menu-row">
          <div className="row-label">动画</div>
          <div className="row-sep" />
          <div className="menu-bunch">
            {ANIMATIONS.map(a => (
              <button
                key={a.id}
                className={`ctrl-btn ${state.animation === a.id ? 'selected' : ''}`}
                onClick={() => onPatch({ animation: a.id })}
                title={a.title}
                onMouseEnter={() => setHoverTip(a.title)}
              >{a.label}</button>
            ))}
          </div>
        </div>

        {/* Air Height Row */}
        {state.mode === 'air' && (
          <div className="menu-row">
            <div className="row-label">高度</div>
            <div className="row-sep" />
            <div className="menu-bunch level-bunch">
              {LEVELS.map(l => (
                <button
                  key={l.id}
                  className={`ctrl-btn ${state.level === l.id ? 'selected' : ''}`}
                  onClick={() => onPatch({ level: l.id })}
                  title={`${l.desc}（约 ${l.altitude}）`}
                  onMouseEnter={() => setHoverTip(`${l.desc} · 约 ${l.altitude}`)}
                >{l.label}</button>
              ))}
            </div>
            <span className="hpa-label">hPa</span>
          </div>
        )}

        {/* Overlays Row */}
        <div className="menu-row overlay-row">
          <div className="row-label">图层</div>
          <div className="row-sep" />
          <div className="menu-bunch">
            {currentMode.overlays.map(id => {
              const def = OVERLAYS[id];
              return (
                <button
                  key={id}
                  className={`ctrl-btn ${state.overlay === id ? 'selected' : ''}`}
                  onClick={() => onPatch({ overlay: id })}
                  title={def.description}
                  onMouseEnter={() => setHoverTip(`${def.fullName} — ${def.description}`)}
                >{def.label}</button>
              );
            })}
          </div>
        </div>

        {/* Bio annotations row */}
        {state.mode === 'bio' && (
          <div className="menu-row">
            <div className="row-label">注释</div>
            <div className="row-sep" />
            <div className="menu-bunch">
              <button className={`ctrl-btn ${state.annotation === 'fires' ? 'selected' : ''}`} onClick={() => onPatch({ annotation: state.annotation === 'fires' ? 'none' : 'fires' })} title="NASA FIRMS / EONET 活跃火点">火点</button>
              <button className={`ctrl-btn ${state.annotation === 'none' ? 'selected' : ''}`} onClick={() => onPatch({ annotation: 'none' })} title="关闭注释">无</button>
            </div>
          </div>
        )}

        {/* Projection Row */}
        <div className="menu-row">
          <div className="row-label">投影</div>
          <div className="row-sep" />
          <div className="menu-bunch">
            {PROJECTIONS.map(p => (
              <button
                key={p.id}
                className={`ctrl-btn ${state.projection === p.id ? 'selected' : ''}`}
                onClick={() => onPatch({ projection: p.id, pan: [0, 0] })}
                title={p.label}
                onMouseEnter={() => setHoverTip(p.label)}
              >{p.short}</button>
            ))}
          </div>
        </div>

        {/* Footer Actions */}
        <div className="menu-footer">
          <div className="menu-footer-links">
            <button className="footer-btn" onClick={onOpenSettings} title="显示与单位设置"><Settings2 size={13} /> <span>设置</span></button>
            <button className="footer-btn" onClick={onSnapshot} title="保存当前地球画面为 PNG"><Download size={13} /> <span>快照</span></button>
            <button className="footer-btn" onClick={onShare} title="复制当前视图分享链接"><Share2 size={13} /> <span>分享</span></button>
            <button className="footer-btn" onClick={onFullscreen} title="切换全屏"><Maximize2 size={13} /> <span>全屏</span></button>
            <button className="footer-btn" onClick={onOpenAbout} title="数据来源与说明"><span>关于</span></button>
          </div>
          <div className="menu-footer-meta">
            <span className="menu-origin-note" title="本项目仿照 earth.nullschool.net 的界面设计独立实现，非官方版本；针对国内网络访问做了优化">
              仿 earth.nullschool.net · 国内加速版
            </span>
            {progress.status && <span className="menu-load-status" title={progress.status}>{progress.status}</span>}
            <button className="footer-close" onClick={() => onPatch({ menuOpen: false })} title="收起面板"><X size={14} /></button>
          </div>
        </div>
        {hoverTip && <div className="menu-hover-tip">{hoverTip}</div>}
      </div>
    </div>
  );
}
