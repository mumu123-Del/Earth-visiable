import { geoConicEquidistant, geoEqualEarth, geoEquirectangular, geoOrthographic, geoPath, geoStereographic } from 'd3-geo';
import { geoNaturalEarth2, geoPatterson, geoPolyhedralWaterman, geoWinkel3 } from 'd3-geo-projection';
import type { GeoPermissibleObjects, GeoProjection } from 'd3-geo';
import { PROJECTIONS } from '../data/layers';
import type { ProjectionId } from '../types';

export function isGlobeProjection(id: ProjectionId): boolean {
  return PROJECTIONS.find(p => p.id === id)?.globe ?? false;
}

export function createProjection(
  id: ProjectionId, width: number, height: number,
  center: [number, number], zoom: number, pan: [number, number],
): GeoProjection {
  const isGlobe = isGlobeProjection(id);
  const minDim = Math.max(320, Math.min(width, height));
  let projection: GeoProjection;
  if (isGlobe) {
    if (id === 'orthographic') {
      projection = geoOrthographic().clipAngle(90);
    } else {
      projection = geoStereographic().clipAngle(165);
    }
    const base = id === 'orthographic' ? minDim * 0.445 : minDim * 0.32;
    projection.scale(base * zoom).translate([width / 2 + pan[0], height / 2 + pan[1]]);
    projection.rotate([-center[0], -center[1], 0]);
    return projection;
  }

  switch (id) {
    case 'atlantis': projection = geoNaturalEarth2(); break;
    case 'conic_equidistant': projection = geoConicEquidistant().parallels([28, 55]); break;
    case 'equirectangular': projection = geoEquirectangular(); break;
    case 'equal_earth': projection = geoEqualEarth(); break;
    case 'patterson': projection = geoPatterson(); break;
    case 'waterman': projection = geoPolyhedralWaterman(); break;
    case 'winkel3': projection = geoWinkel3(); break;
    default: projection = geoEqualEarth();
  }

  const sphere: GeoPermissibleObjects = { type: 'Sphere' };
  const baseProj = projection.scale(100).translate([0, 0]);
  const [[x0, y0], [x1, y1]] = geoPath(baseProj).bounds(sphere);
  const bw = Math.max(1, x1 - x0);
  const bh = Math.max(1, y1 - y0);
  const baseScale = Math.min((width * 0.94) / bw, (height * 0.82) / bh) * 100;
  const cx = (x0 + x1) / 2 * (baseScale / 100);
  const cy = (y0 + y1) / 2 * (baseScale / 100);
  const rotation: [number, number] = id === 'atlantis' || id === 'equirectangular' ? [-center[0], 0] : [0, 0];
  projection.scale(baseScale * zoom)
    .translate([width / 2 - cx * zoom + pan[0], height / 2 - cy * zoom + pan[1]])
    .rotate(rotation);
  return projection;
}

export function isVisible(lon: number, lat: number, id: ProjectionId, center: [number, number]): boolean {
  if (id !== 'orthographic' && id !== 'stereographic') return true;
  const r = Math.PI / 180;
  const dot = Math.sin(lat * r) * Math.sin(center[1] * r) + Math.cos(lat * r) * Math.cos(center[1] * r) * Math.cos((lon - center[0]) * r);
  return dot > (id === 'orthographic' ? 0.01 : -0.15);
}
