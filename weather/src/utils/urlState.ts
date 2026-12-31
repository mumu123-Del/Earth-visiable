import { DEFAULT_SETTINGS, DEFAULT_STATE, MODES, PROJECTIONS, OVERLAYS, LEVELS } from '../data/layers';
import type { EarthSettings, EarthState, ModeId, OverlayId, ProjectionId, LevelId, AnimationId, AnnotationId } from '../types';

export function loadStateFromHash(): EarthState {
  const raw = window.location.hash.replace(/^#/, '');
  const state: EarthState = { ...DEFAULT_STATE, timestamp: new Date().toISOString() };
  if (!raw) return state;
  try {
    const params = new URLSearchParams(raw.startsWith('?') ? raw.slice(1) : raw);
    const mode = params.get('mode') as ModeId | null;
    if (mode && MODES.some(m => m.id === mode)) state.mode = mode;
    const overlay = params.get('overlay') as OverlayId | null;
    if (overlay && overlay in OVERLAYS) state.overlay = overlay;
    const animation = params.get('anim') as AnimationId | null;
    if (animation && ['wind', 'currents', 'primary_waves'].includes(animation)) state.animation = animation;
    const level = params.get('level') as LevelId | null;
    if (level && LEVELS.some(l => l.id === level)) state.level = level;
    const projection = params.get('proj') as ProjectionId | null;
    if (projection && PROJECTIONS.some(p => p.id === projection)) state.projection = projection;
    const center = params.get('center')?.split(',').map(Number);
    if (center && center.length === 2 && center.every(Number.isFinite)) state.center = [Math.max(-180, Math.min(180, center[0])), Math.max(-85, Math.min(85, center[1]))];
    const zoom = Number(params.get('zoom'));
    if (Number.isFinite(zoom) && zoom >= 0.45 && zoom <= 6) state.zoom = zoom;
    const time = params.get('time');
    if (time && time !== 'now' && Number.isFinite(Date.parse(time))) {
      state.isNow = false;
      state.timestamp = new Date(time).toISOString();
    }
    state.animationEnabled = params.get('pause') !== '1';
    state.showGrid = params.get('grid') === '1';
    state.hd = params.get('hd') === '1';
    const annotation = params.get('annot') as AnnotationId | null;
    if (annotation === 'fires' || annotation === 'none') state.annotation = annotation;
    const loc = params.get('loc')?.split(',').map(Number);
    if (loc && loc.length === 2 && loc.every(Number.isFinite)) state.spotlight = [loc[0], loc[1]];
  } catch {
    // Malformed hash falls back to defaults
  }
  return state;
}

export function serializeStateToHash(state: EarthState): string {
  const params = new URLSearchParams();
  params.set('mode', state.mode);
  params.set('overlay', state.overlay);
  params.set('anim', state.animation);
  params.set('level', state.level);
  params.set('proj', state.projection);
  params.set('center', `${state.center[0].toFixed(2)},${state.center[1].toFixed(2)}`);
  params.set('zoom', state.zoom.toFixed(2));
  params.set('time', state.isNow ? 'now' : state.timestamp.slice(0, 16));
  if (!state.animationEnabled) params.set('pause', '1');
  if (state.showGrid) params.set('grid', '1');
  if (state.hd) params.set('hd', '1');
  if (state.annotation !== 'none') params.set('annot', state.annotation);
  if (state.spotlight) params.set('loc', `${state.spotlight[0].toFixed(2)},${state.spotlight[1].toFixed(2)}`);
  return `#${params.toString()}`;
}

export function loadSettings(): EarthSettings {
  try {
    const saved = localStorage.getItem('earth-clone-settings-v1');
    if (saved) return { ...DEFAULT_SETTINGS, ...JSON.parse(saved) };
  } catch {
    // ignore storage errors
  }
  return { ...DEFAULT_SETTINGS };
}

export function saveSettings(settings: EarthSettings): void {
  try {
    localStorage.setItem('earth-clone-settings-v1', JSON.stringify({ ...settings, cursorCoords: null }));
  } catch {
    // ignore storage errors
  }
}
