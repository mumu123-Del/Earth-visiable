declare module 'd3-geo-projection' {
  import type { GeoProjection } from 'd3-geo';
  export function geoNaturalEarth2(): GeoProjection;
  export function geoPatterson(): GeoProjection;
  export function geoWinkel3(): GeoProjection;
  export function geoPolyhedralWaterman(): GeoProjection;
  export function geoRobinson(): GeoProjection;
  export function geoMiller(): GeoProjection;
}
