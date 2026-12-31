import { forwardRef, useEffect, useImperativeHandle, useMemo, useRef, useState } from 'react';
import { geoGraticule, geoPath } from 'd3-geo';
import { GEO_DATA, MAJOR_LAKES } from '../data/geo';
import { sampleVector } from '../services/earthData';
import { sampleEra5Wind, type Era5ScalarGrid, type Era5WindGrid } from '../services/arcoEra5';
import { ParticleEngine } from '../rendering/particles';
import { renderOverlay } from '../rendering/overlayRenderer';
import type { EarthSettings, EarthState, FirePoint, GeoField, AuroraGrid } from '../types';
import { createProjection, isGlobeProjection } from '../utils/projection';

interface EarthViewportProps {
  state: EarthState;
  settings: EarthSettings;
  weatherField: GeoField | null;
  marineField: GeoField | null;
  airField: GeoField | null;
  aurora: AuroraGrid | null;
  era5Wind: Era5WindGrid | null;
  era5Scalar: Era5ScalarGrid | null;
  fires: FirePoint[];
  onMapClick: (lon: number, lat: number) => void;
  onCenterChange: (center: [number, number]) => void;
  onPanChange: (pan: [number, number]) => void;
  onZoomChange: (zoom: number) => void;
  onHoverChange?: (coords: [number, number] | null) => void;
}

export interface EarthViewportHandle {
  exportSnapshot: () => string | null;
  clearParticles: () => void;
}

const graticule = geoGraticule().step([15, 15])();

export const EarthViewport = forwardRef<EarthViewportHandle, EarthViewportProps>(function EarthViewport({
  state, settings, weatherField, marineField, airField, aurora, era5Wind, era5Scalar, fires,
  onMapClick, onCenterChange, onPanChange, onZoomChange, onHoverChange,
}, ref) {
  const containerRef = useRef<HTMLDivElement>(null);
  const overlayCanvasRef = useRef<HTMLCanvasElement>(null);
  const particleCanvasRef = useRef<HTMLCanvasElement>(null);
  const offscreenRef = useRef<HTMLCanvasElement | null>(null);
  const particleEngineRef = useRef<ParticleEngine | null>(null);
  const [size, setSize] = useState({ width: window.innerWidth, height: window.innerHeight });
  const [dragging, setDragging] = useState(false);
  const pointerMap = useRef(new Map<number, { x: number; y: number }>());
  const gestureRef = useRef<{
    startX: number; startY: number; startCenter: [number, number]; startPan: [number, number];
    moved: boolean; pinchDist?: number; pinchZoom?: number;
  } | null>(null);
  const stateRef = useRef({ state, settings, weatherField, marineField, airField, aurora, era5Wind });
  stateRef.current = { state, settings, weatherField, marineField, airField, aurora, era5Wind };

  useEffect(() => {
    const el = containerRef.current;
    if (!el) return;
    const ro = new ResizeObserver(([entry]) => {
      const w = Math.max(1, Math.round(entry.contentRect.width));
      const h = Math.max(1, Math.round(entry.contentRect.height));
      setSize({ width: w, height: h });
    });
    ro.observe(el);
    return () => ro.disconnect();
  }, []);

  const globe = isGlobeProjection(state.projection);
  const projection = useMemo(
    () => createProjection(state.projection, size.width, size.height, state.center, state.zoom, state.pan),
    [state.projection, size.width, size.height, state.center, state.zoom, state.pan],
  );

  const detailedMap = settings.mapDetail === 'detailed' || state.hd || state.zoom > 1.75;
  const landCollection = !dragging && detailedMap ? GEO_DATA.land50 : GEO_DATA.land110;
  const bordersGeo = !dragging && detailedMap ? GEO_DATA.borders50 : GEO_DATA.borders110;

  const basePaths = useMemo(() => {
    const pathGen = geoPath(projection);
    let sphere = '';
    let land = '';
    let borders = '';
    let lakes = '';
    let graticulePath = '';
    try { sphere = pathGen({ type: 'Sphere' }) ?? ''; } catch { /* ignore */ }
    try { land = pathGen(landCollection) ?? ''; } catch { /* ignore */ }
    try { if (settings.showBorders) borders = pathGen(bordersGeo) ?? ''; } catch { /* ignore */ }
    try { if (settings.showLakes) lakes = pathGen(MAJOR_LAKES) ?? ''; } catch { /* ignore */ }
    try { if (state.showGrid) graticulePath = pathGen(graticule) ?? ''; } catch { /* ignore */ }
    return { sphere, land, borders, lakes, graticulePath };
  }, [projection, landCollection, bordersGeo, settings.showBorders, settings.showLakes, state.showGrid]);

  // Particle engine setup
  useEffect(() => {
    const canvas = particleCanvasRef.current;
    if (!canvas) return;
    const engine = new ParticleEngine(canvas, settings.particleDensity);
    engine.resize(size.width, size.height);
    particleEngineRef.current = engine;
    return () => { particleEngineRef.current = null; };
  }, []);

  useEffect(() => {
    particleEngineRef.current?.resize(size.width, size.height);
  }, [size.width, size.height]);

  useEffect(() => {
    particleEngineRef.current?.setDensity(settings.particleDensity);
  }, [settings.particleDensity]);

  useEffect(() => {
    particleEngineRef.current?.clear();
  }, [state.projection, state.center, state.zoom, state.pan, state.animation, state.level]);

  // Render overlay whenever field, projection, or settings change
  useEffect(() => {
    const canvas = overlayCanvasRef.current;
    if (!canvas) return;
    canvas.width = size.width;
    canvas.height = size.height;
    if (!offscreenRef.current) offscreenRef.current = document.createElement('canvas');
    renderOverlay({
      canvas,
      offscreen: offscreenRef.current,
      projection,
      width: size.width,
      height: size.height,
      isGlobe: globe,
      overlay: state.overlay,
      level: state.level,
      weather: weatherField,
      marine: marineField,
      air: airField,
      aurora,
      era5Scalar,
      opacity: settings.overlayOpacity,
    });
  }, [projection, size.width, size.height, globe, state.overlay, state.level, weatherField, marineField, airField, aurora, era5Scalar, settings.overlayOpacity]);

  // Particle animation loop
  useEffect(() => {
    let raf = 0;
    let frame = 0;
    const tick = (now: number) => {
      const engine = particleEngineRef.current;
      if (engine) {
        const s = stateRef.current;
        const isSpace = s.state.mode === 'space';
        if (s.state.animationEnabled && !isSpace) {
          const activeField = s.state.animation === 'currents' || s.state.animation === 'primary_waves'
            ? s.marineField
            : s.weatherField;
          engine.render({
            projection,
            globe: isGlobeProjection(s.state.projection),
            center: s.state.center,
            zoom: s.state.zoom,
            width: size.width,
            height: size.height,
            animation: s.state.animation,
            level: s.state.level,
            getVector: (lon, lat, anim, level) => {
              // ERA5 0.25° 网格优先（双线性插值），其余动画/图层仍用模式点网格
              if (anim === 'wind' && s.era5Wind) {
                const { u, v, speed } = sampleEra5Wind(s.era5Wind, lon, lat);
                return { u, v, scalar: speed };
              }
              return sampleVector(activeField, lon, lat, anim, level);
            },
            getColorBucket: (scalar, anim) => {
              if (anim === 'currents') return Math.max(0, Math.min(8, Math.floor(scalar * 7.2)));
              if (anim === 'primary_waves') return Math.max(0, Math.min(8, Math.floor((scalar - 4) * 0.8)));
              return Math.max(0, Math.min(8, Math.floor((scalar - 1) / 3.6)));
            },
          }, true, s.settings.playbackSpeed, now);
        }
      }
      frame++;
      // Gentle auto rotation every ~2.5 seconds
      if (frame % 75 === 0 && settings.autoRotate && !gestureRef.current && isGlobeProjection(stateRef.current.state.projection)) {
        const c = stateRef.current.state.center;
        const nextLon = ((c[0] + 0.75 + 540) % 360) - 180;
        onCenterChange([nextLon, c[1]]);
      }
      raf = requestAnimationFrame(tick);
    };
    raf = requestAnimationFrame(tick);
    return () => cancelAnimationFrame(raf);
  }, [projection, size.width, size.height, settings.autoRotate, onCenterChange]);

  // Expose snapshot compositing
  useImperativeHandle(ref, () => ({
    clearParticles: () => particleEngineRef.current?.clear(),
    exportSnapshot: () => {
      try {
        const out = document.createElement('canvas');
        out.width = size.width;
        out.height = size.height;
        const ctx = out.getContext('2d');
        if (!ctx) return null;
        ctx.fillStyle = '#000005';
        ctx.fillRect(0, 0, out.width, out.height);
        if (basePaths.sphere) {
          const p = new Path2D(basePaths.sphere);
          const grad = ctx.createRadialGradient(size.width / 2, size.height / 2, 10, size.width / 2, size.height / 2, Math.min(size.width, size.height) * 0.5);
          grad.addColorStop(0, '#0c224b');
          grad.addColorStop(1, '#030a1c');
          ctx.fillStyle = grad;
          ctx.fill(p);
        }
        if (overlayCanvasRef.current) ctx.drawImage(overlayCanvasRef.current, 0, 0, size.width, size.height);
        if (particleCanvasRef.current) ctx.drawImage(particleCanvasRef.current, 0, 0, size.width, size.height);
        if (basePaths.land) {
          const lp = new Path2D(basePaths.land);
          const isOcean = state.mode === 'ocean' || state.mode === 'bio';
          ctx.fillStyle = isOcean ? 'rgba(11, 14, 27, 0.92)' : 'rgba(9, 14, 28, 0.48)';
          ctx.fill(lp);
          ctx.strokeStyle = 'rgba(125, 184, 255, 0.78)';
          ctx.lineWidth = 0.8;
          ctx.stroke(lp);
        }
        if (basePaths.borders) {
          ctx.strokeStyle = 'rgba(105, 151, 210, 0.45)';
          ctx.lineWidth = 0.5;
          ctx.stroke(new Path2D(basePaths.borders));
        }
        ctx.font = '13px sans-serif';
        ctx.fillStyle = 'rgba(255,255,255,.8)';
        ctx.fillText(`earth · ${state.mode.toUpperCase()} · ${new Date().toISOString().slice(0, 16).replace('T', ' ')} UTC`, 18, out.height - 18);
        return out.toDataURL('image/png');
      } catch {
        return null;
      }
    },
  }), [basePaths, size, state]);

  const getGeoCoords = (x: number, y: number): [number, number] | null => {
    const inv = projection.invert?.([x, y]);
    if (!inv || !Number.isFinite(inv[0]) || !Number.isFinite(inv[1])) return null;
    const lon = ((inv[0] + 540) % 360) - 180;
    const lat = inv[1];
    if (lat < -89.5 || lat > 89.5) return null;
    if (globe) {
      const dot = Math.sin(lat * Math.PI / 180) * Math.sin(state.center[1] * Math.PI / 180)
        + Math.cos(lat * Math.PI / 180) * Math.cos(state.center[1] * Math.PI / 180) * Math.cos((lon - state.center[0]) * Math.PI / 180);
      if (dot < 0) return null;
    }
    return [lon, lat];
  };

  const handlePointerDown = (e: React.PointerEvent<HTMLDivElement>) => {
    if (e.button !== 0 && e.pointerType === 'mouse') return;
    e.currentTarget.setPointerCapture(e.pointerId);
    pointerMap.current.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (pointerMap.current.size === 1) {
      gestureRef.current = {
        startX: e.clientX, startY: e.clientY,
        startCenter: [...state.center] as [number, number],
        startPan: [...state.pan] as [number, number],
        moved: false,
      };
    } else if (pointerMap.current.size === 2) {
      const pts = Array.from(pointerMap.current.values());
      gestureRef.current = {
        startX: e.clientX, startY: e.clientY,
        startCenter: [...state.center] as [number, number],
        startPan: [...state.pan] as [number, number],
        moved: true,
        pinchDist: Math.hypot(pts[0].x - pts[1].x, pts[0].y - pts[1].y),
        pinchZoom: state.zoom,
      };
    }
  };

  const handlePointerMove = (e: React.PointerEvent<HTMLDivElement>) => {
    if (pointerMap.current.has(e.pointerId)) {
      pointerMap.current.set(e.pointerId, { x: e.clientX, y: e.clientY });
    }
    const g = gestureRef.current;
    if (g && pointerMap.current.size >= 2 && g.pinchDist) {
      const pts = Array.from(pointerMap.current.values());
      const dist = Math.hypot(pts[0].x - pts[1].x, pts[0].y - pts[1].y);
      const nextZoom = Math.max(0.5, Math.min(5, (g.pinchZoom ?? 1) * dist / g.pinchDist));
      onZoomChange(nextZoom);
      return;
    }
    if (g && pointerMap.current.size === 1) {
      const dx = e.clientX - g.startX;
      const dy = e.clientY - g.startY;
      if (Math.hypot(dx, dy) > 4) {
        g.moved = true;
        if (!dragging) setDragging(true);
        if (globe) {
          const scale = state.projection === 'orthographic' ? Math.min(size.width, size.height) * 0.445 * state.zoom : Math.min(size.width, size.height) * 0.32 * state.zoom;
          const dLon = -dx / Math.max(120, scale) * (180 / Math.PI) * 1.15;
          const dLat = dy / Math.max(120, scale) * (180 / Math.PI) * 1.15;
          const lon = ((g.startCenter[0] + dLon + 540) % 360) - 180;
          const lat = Math.max(-80, Math.min(80, g.startCenter[1] + dLat));
          onCenterChange([lon, lat]);
        } else {
          const nx = Math.max(-size.width * 0.75, Math.min(size.width * 0.75, g.startPan[0] + dx));
          const ny = Math.max(-size.height * 0.6, Math.min(size.height * 0.6, g.startPan[1] + dy));
          onPanChange([nx, ny]);
        }
      }
    } else {
      const rect = containerRef.current?.getBoundingClientRect();
      if (rect) {
        const coords = getGeoCoords(e.clientX - rect.left, e.clientY - rect.top);
        onHoverChange?.(coords);
      }
    }
  };

  const handlePointerUp = (e: React.PointerEvent<HTMLDivElement>) => {
    const g = gestureRef.current;
    pointerMap.current.delete(e.pointerId);
    if (pointerMap.current.size === 0) {
      if (g && !g.moved) {
        const rect = containerRef.current?.getBoundingClientRect();
        if (rect) {
          const coords = getGeoCoords(e.clientX - rect.left, e.clientY - rect.top);
          if (coords) onMapClick(coords[0], coords[1]);
        }
      }
      gestureRef.current = null;
      if (dragging) setDragging(false);
    }
  };

  const handleWheel = (e: React.WheelEvent<HTMLDivElement>) => {
    e.preventDefault();
    const factor = Math.exp(-e.deltaY * 0.0013);
    const next = Math.max(0.5, Math.min(5.2, state.zoom * factor));
    onZoomChange(next);
  };

  const spotlightXY = state.spotlight ? projection(state.spotlight) : null;
  const visibleFires = useMemo(() => {
    if (state.annotation !== 'fires') return [];
    const target = Date.parse(state.timestamp);
    return fires.filter(f => {
      const dt = Math.abs(target - Date.parse(f.date));
      return dt < 14 * 86400000 || state.isNow;
    }).slice(0, 180);
  }, [fires, state.annotation, state.timestamp, state.isNow]);

  const oceanMode = state.mode === 'ocean' || state.mode === 'bio';
  const isAirOverlay = state.overlay === 'none' || !oceanMode;

  return (
    <div
      ref={containerRef}
      className="earth-viewport"
      onPointerDown={handlePointerDown}
      onPointerMove={handlePointerMove}
      onPointerUp={handlePointerUp}
      onPointerCancel={handlePointerUp}
      onPointerLeave={() => { if (!pointerMap.current.size) onHoverChange?.(null); }}
      onWheel={handleWheel}
      onDoubleClick={() => onZoomChange(Math.min(4.5, state.zoom * 1.55))}
      aria-label="交互式全球气象地球仪"
    >
      {/* Underlay SVG: globe ocean gradient + sphere boundary */}
      <svg className="map-layer map-underlay" width={size.width} height={size.height}>
        <defs>
          <radialGradient id="ocean-grad" cx="44%" cy="42%" r="62%">
            <stop offset="0%" stopColor="#061630" />
            <stop offset="48%" stopColor="#040d20" />
            <stop offset="85%" stopColor="#020714" />
            <stop offset="100%" stopColor="#01030b" />
          </radialGradient>
          <radialGradient id="ocean-grad-flat" cx="50%" cy="50%" r="70%">
            <stop offset="0%" stopColor="#06142b" />
            <stop offset="100%" stopColor="#020613" />
          </radialGradient>
          <filter id="coast-glow" x="-15%" y="-15%" width="130%" height="130%">
            <feGaussianBlur stdDeviation="1.4" result="blur" />
            <feMerge><feMergeNode in="blur" /><feMergeNode in="SourceGraphic" /></feMerge>
          </filter>
          <clipPath id="sphere-clip">
            {basePaths.sphere ? <path d={basePaths.sphere} /> : null}
          </clipPath>
        </defs>
        {basePaths.sphere && (
          <path
            d={basePaths.sphere}
            fill={globe ? 'url(#ocean-grad)' : 'url(#ocean-grad-flat)'}
            stroke="#396ca6"
            strokeOpacity={0.45}
            strokeWidth={globe ? 1.6 : 1}
          />
        )}
        {globe && basePaths.sphere && (
          <path d={basePaths.sphere} fill="none" stroke="#2d7ee6" strokeOpacity={0.22} strokeWidth={7} />
        )}
      </svg>

      {/* Rendered scalar field overlay */}
      <canvas ref={overlayCanvasRef} className="map-layer overlay-canvas" />

      {/* Animated wind/current/wave streamlines */}
      <canvas ref={particleCanvasRef} className="map-layer particle-canvas" />

      {/* Foreground SVG: land mask, glowing coastlines, borders, grid, fires, spotlight */}
      <svg className="map-layer map-foreground" width={size.width} height={size.height}>
        <g clipPath="url(#sphere-clip)">
          {state.showGrid && basePaths.graticulePath && (
            <path d={basePaths.graticulePath} fill="none" stroke="#7ca9db" strokeOpacity={0.18} strokeWidth={0.7} strokeDasharray="3 4" />
          )}
          {state.showGrid && globe && (
            <g fill="rgba(180,215,255,.34)">
              {Array.from({ length: 33 }, (_, i) => {
                const lon = -180 + i * 11.25;
                return Array.from({ length: 12 }, (_, j) => {
                  const lat = -60 + j * 12;
                  const dot = Math.sin(lat * Math.PI / 180) * Math.sin(state.center[1] * Math.PI / 180)
                    + Math.cos(lat * Math.PI / 180) * Math.cos(state.center[1] * Math.PI / 180) * Math.cos((lon - state.center[0]) * Math.PI / 180);
                  if (dot < 0.12) return null;
                  const p = projection([lon, lat]);
                  return p ? <circle key={`${i}-${j}`} cx={p[0]} cy={p[1]} r={1.1} /> : null;
                });
              })}
            </g>
          )}
          {basePaths.land && (
            <>
              <path
                d={basePaths.land}
                fill={oceanMode ? 'rgba(12, 16, 28, 0.94)' : 'rgba(8, 13, 28, 0.45)'}
                stroke="rgba(140, 197, 255, 0.85)"
                strokeWidth={0.78}
                strokeLinejoin="round"
                filter="url(#coast-glow)"
              />
              {!isAirOverlay && (
                <path
                  d={basePaths.land}
                  fill={oceanMode ? 'rgba(11, 14, 24, 0.92)' : 'rgba(9, 13, 26, 0.65)'}
                  stroke="none"
                />
              )}
              {basePaths.lakes && (
                <path d={basePaths.lakes} fill="#061631" stroke="rgba(120,175,235,.6)" strokeWidth={0.55} />
              )}
              {basePaths.borders && (
                <path d={basePaths.borders} fill="none" stroke="rgba(127, 169, 219, 0.44)" strokeWidth={0.48} />
              )}
            </>
          )}
          {visibleFires.map((f, idx) => {
            const p = projection([f.lon, f.lat]);
            if (!p) return null;
            return (
              <g key={`${f.lon.toFixed(2)}-${f.lat.toFixed(2)}-${idx}`} transform={`translate(${p[0]},${p[1]})`}>
                <circle r={3.5} fill="rgba(255, 88, 28, .28)" />
                <circle r={1.7} fill="#ff6b27" stroke="#ffd26b" strokeWidth={0.5} />
              </g>
            );
          })}
          {spotlightXY && (
            <g transform={`translate(${spotlightXY[0]},${spotlightXY[1]})`}>
              <circle r={10} fill="rgba(255, 232, 136, .12)" stroke="rgba(255, 226, 120, .72)" strokeWidth={1} />
              <circle r={3} fill="#ffe17a" stroke="#fff" strokeWidth={0.8} />
              <line x1={-15} x2={-7} y1={0} y2={0} stroke="#ffe17a" strokeWidth={1} />
              <line x1={7} x2={15} y1={0} y2={0} stroke="#ffe17a" strokeWidth={1} />
              <line x1={0} x2={0} y1={-15} y2={-7} stroke="#ffe17a" strokeWidth={1} />
              <line x1={0} x2={0} y1={7} y2={15} stroke="#ffe17a" strokeWidth={1} />
            </g>
          )}
        </g>
      </svg>
    </div>
  );
});
