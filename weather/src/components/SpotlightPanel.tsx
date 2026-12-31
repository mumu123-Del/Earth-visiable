import { useState } from 'react';
import { ArrowUpRight, Crosshair, MapPin, X } from 'lucide-react';
import { nearestCity } from '../data/geo';
import { formatTemp, formatWind, getOverlayScalar, OVERLAYS } from '../data/layers';
import type { EarthSettings, EarthState, Era5Spotlight, OverlayId, SpotlightData } from '../types';

interface SpotlightPanelProps {
  state: EarthState;
  settings: EarthSettings;
  data: SpotlightData | null;
  loading: boolean;
  onSelectPoint: (lon: number, lat: number) => void;
  onClose: () => void;
  onSelectOverlay: (overlay: OverlayId, mode?: EarthState['mode']) => void;
  onCycleWindUnit: () => void;
  onCycleTempUnit: () => void;
  /** ERA5 模式下由已加载网格采样的点位值（与地图同源，零额外请求） */
  era5?: Era5Spotlight | null;
}

export function SpotlightPanel({
  state, settings, data, loading, onSelectPoint, onClose, onSelectOverlay, onCycleWindUnit, onCycleTempUnit, era5,
}: SpotlightPanelProps) {
  const [editing, setEditing] = useState(false);
  const [lonInput, setLonInput] = useState(state.spotlight?.[0].toFixed(2) ?? '121.47');
  const [latInput, setLatInput] = useState(state.spotlight?.[1].toFixed(2) ?? '31.23');

  if (!state.spotlight) return null;
  const [lon, lat] = state.spotlight;
  const level = state.level;
  const w = data?.weather;
  const m = data?.marine;
  const a = data?.air;

  const submitCoords = (e: React.FormEvent) => {
    e.preventDefault();
    const parsedLon = Number(lonInput);
    const parsedLat = Number(latInput);
    if (Number.isFinite(parsedLon) && Number.isFinite(parsedLat)) {
      const clampedLon = Math.max(-180, Math.min(180, parsedLon));
      const clampedLat = Math.max(-85, Math.min(85, parsedLat));
      onSelectPoint(clampedLon, clampedLat);
      setEditing(false);
    }
  };

  const windVal = w ? getOverlayScalar(w, m, a, 'wind', level) : NaN;
  const tempVal = w ? getOverlayScalar(w, m, a, 'temp', level) : NaN;
  const rhVal = w ? getOverlayScalar(w, m, a, 'relative_humidity', level) : NaN;
  const dewVal = w ? getOverlayScalar(w, m, a, 'dew_point_temp', level) : NaN;
  const capeVal = w ? getOverlayScalar(w, m, a, 'cape', level) : NaN;
  const pressureVal = w ? getOverlayScalar(w, m, a, 'mean_sea_level_pressure', level) : NaN;
  const precipVal = w ? getOverlayScalar(w, m, a, 'precip_3hr', level) : NaN;
  const sstVal = m ? getOverlayScalar(w, m, a, 'sea_surface_temp', level) : NaN;
  const waveVal = m ? getOverlayScalar(w, m, a, 'significant_wave_height', level) : NaN;
  const pmVal = a ? getOverlayScalar(w, m, a, 'pm2.5', level) : NaN;
  const co2Val = a ? getOverlayScalar(w, m, a, 'co2sc', level) : NaN;

  return (
    <div className="spotlight-panel card" role="region" aria-label="指定位置气象详情">
      <div className="spotlight-header">
        <div className="spotlight-title">
          <MapPin size={13} className="spotlight-pin" />
          <button className="spotlight-coord-btn" onClick={() => { setLonInput(lon.toFixed(2)); setLatInput(lat.toFixed(2)); setEditing(!editing); }} title="编辑经纬度">
            {lat.toFixed(2)}°{lat >= 0 ? 'N' : 'S'}, {Math.abs(lon).toFixed(2)}°{lon >= 0 ? 'E' : 'W'}
          </button>
          <span className="spotlight-city">{nearestCity(lon, lat)}</span>
          {loading && <span className="spotlight-spinner" />}
        </div>
        <button className="spotlight-close" onClick={onClose} title="关闭位置面板"><X size={14} /></button>
      </div>

      {editing && (
        <form className="spotlight-edit" onSubmit={submitCoords}>
          <label>经度 <input value={lonInput} onChange={e => setLonInput(e.target.value)} type="number" step="0.01" /></label>
          <label>纬度 <input value={latInput} onChange={e => setLatInput(e.target.value)} type="number" step="0.01" /></label>
          <button type="submit"><Crosshair size={12} /> 定位</button>
        </form>
      )}

      {data && (Number.isFinite(data.elevation) || Number.isFinite(data.gridLat)) && (
        <div className="spotlight-gridinfo">
          {Number.isFinite(data.elevation) && <span>格点海拔 <b>{Math.round(data.elevation as number)} m</b></span>}
          {Number.isFinite(data.gridLat) && Number.isFinite(data.gridLon) && (
            <span>
              最近网格点 {(data.gridLat as number).toFixed(2)}°,
              {(data.gridLon as number).toFixed(2)}°
            </span>
          )}
        </div>
      )}

      {era5 && (
        <div className="spotlight-era5">
          <div className="spotlight-era5-head">
            <span className="spotlight-era5-tag">ERA5 网格</span>
            <span>与地图同源 · 已加载网格直接采样</span>
          </div>
          <div className="spotlight-era5-rows">
            {Number.isFinite(era5.windSpeed) && (
              <div className="spotlight-era5-row">
                <span>风 @ 10 m</span>
                <b>{formatWind(era5.windSpeed as number, settings.windUnit)}</b>
                <em>{Number.isFinite(era5.windDirection) ? `${Math.round(era5.windDirection as number)}°` : ''}</em>
              </div>
            )}
            {Number.isFinite(era5.scalarValue) && (
              <div className="spotlight-era5-row">
                <span>{era5.scalarLabel}</span>
                <b>
                  {(era5.scalarValue as number).toFixed(Math.abs(era5.scalarValue as number) >= 100 ? 0 : 1)}
                  {' '}{era5.scalarUnit}
                </b>
                {era5.scalarDerived && <em title={era5.scalarDerived}>推算</em>}
              </div>
            )}
          </div>
          {(era5.validTime || era5.provisional) && (
            <div className="spotlight-era5-foot">
              {era5.validTime && <span>有效时刻 {era5.validTime.slice(0, 16).replace('T', ' ')} UTC</span>}
              {era5.provisional && <span>ERA5T 初判</span>}
            </div>
          )}
        </div>
      )}

      {!data && !loading && !era5 && (
        <div className="spotlight-empty">正在获取该坐标的实时数据…</div>
      )}

      {data && (
        <div className="spotlight-rows">
          <SpotlightMetric
            label={`风 @ ${level === 'surface' ? '地表' : level}`} value={formatWind(windVal, settings.windUnit)}
            unit={settings.windUnit} onUnit={onCycleWindUnit} onClick={() => onSelectOverlay('wind', 'air')}
          />
          <SpotlightMetric
            label={`气温 @ ${level === 'surface' ? '地表' : level}`} value={formatTemp(tempVal, settings.tempUnit)}
            unit={settings.tempUnit} onUnit={onCycleTempUnit} onClick={() => onSelectOverlay('temp', 'air')}
          />
          <SpotlightMetric
            label={`湿度 @ ${level === 'surface' ? '地表' : level}`} value={Number.isFinite(rhVal) ? `${rhVal.toFixed(0)} %` : '—'}
            onClick={() => onSelectOverlay('relative_humidity', 'air')}
          />
          <SpotlightMetric
            label="露点温度" value={formatTemp(dewVal, settings.tempUnit)}
            onClick={() => onSelectOverlay('dew_point_temp', 'air')}
          />
          <SpotlightMetric
            label="海平面气压 / 3h降水" value={`${Number.isFinite(pressureVal) ? pressureVal.toFixed(0) + ' hPa' : '—'}  ·  ${Number.isFinite(precipVal) ? precipVal.toFixed(1) + ' mm' : '—'}`}
            onClick={() => onSelectOverlay('mean_sea_level_pressure', 'air')}
          />
          <SpotlightMetric
            label="CAPE 对流有效位能" value={Number.isFinite(capeVal) ? `${capeVal.toFixed(0)} J/kg` : '—'}
            onClick={() => onSelectOverlay('cape', 'air')}
          />
          {m && (
            <>
              <SpotlightMetric
                label="海面温度 / 有效波高" value={`${formatTemp(sstVal, settings.tempUnit)}  ·  ${Number.isFinite(waveVal) ? waveVal.toFixed(2) + ' m' : '—'}`}
                onClick={() => onSelectOverlay('sea_surface_temp', 'ocean')}
              />
              <SpotlightMetric
                label="洋流速度" value={Number.isFinite(m.currentSpeed) ? formatWind(m.currentSpeed, settings.windUnit) : '—'}
                onClick={() => onSelectOverlay('currents', 'ocean')}
              />
            </>
          )}
          {a && (
            <>
              <SpotlightMetric
                label="PM₂.₅ / 美国 AQI" value={`${Number.isFinite(pmVal) ? pmVal.toFixed(1) + ' μg/m³' : '—'}  ·  ${Number.isFinite(a.aqi) ? a.aqi.toFixed(0) : '—'}`}
                onClick={() => onSelectOverlay('pm2.5', 'particulates')}
              />
              <SpotlightMetric
                label="地表 CO₂" value={Number.isFinite(co2Val) ? `${co2Val.toFixed(0)} ppm` : '—'}
                onClick={() => onSelectOverlay('co2sc', 'chem')}
              />
            </>
          )}
        </div>
      )}
      <div className="spotlight-footer">
        <span>{OVERLAYS[state.overlay].fullName}</span>
        <span>点击指标可切换图层</span>
      </div>
    </div>
  );
}

function SpotlightMetric({ label, value, unit, onUnit, onClick }: { label: string; value: string; unit?: string; onUnit?: () => void; onClick?: () => void }) {
  return (
    <div className="spotlight-metric">
      <button className="metric-label" onClick={onClick} title={`切换至${label}图层`}>
        <span>{label}</span><ArrowUpRight size={11} />
      </button>
      <span className="metric-sep" />
      <span className="metric-value">{value}</span>
      {onUnit && unit && <button className="metric-unit" onClick={onUnit} title="切换单位">{unit}</button>}
    </div>
  );
}
