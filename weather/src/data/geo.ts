import { feature, mesh } from 'topojson-client';
import type { GeometryCollection, Topology } from 'topojson-specification';
import land110Topo from 'world-atlas/land-110m.json';
import land50Topo from 'world-atlas/land-50m.json';
import countries110Topo from 'world-atlas/countries-110m.json';
import countries50Topo from 'world-atlas/countries-50m.json';
import type { FeatureCollection, Geometry, MultiLineString } from 'geojson';

const getObj = (topo: unknown, name: string) => (topo as Topology).objects[name] as unknown as GeometryCollection;
const land110 = feature(land110Topo as unknown as Topology, getObj(land110Topo, 'land')) as unknown as FeatureCollection<Geometry>;
const land50 = feature(land50Topo as unknown as Topology, getObj(land50Topo, 'land')) as unknown as FeatureCollection<Geometry>;
const borders110 = mesh(countries110Topo as unknown as Topology, getObj(countries110Topo, 'countries'), (a: unknown, b: unknown) => a !== b) as unknown as MultiLineString;
const borders50 = mesh(countries50Topo as unknown as Topology, getObj(countries50Topo, 'countries'), (a: unknown, b: unknown) => a !== b) as unknown as MultiLineString;

export const GEO_DATA = {
  land110,
  land50,
  borders110,
  borders50,
};

// Major world lakes as simplified GeoJSON polygons for higher visual fidelity
const majorLakes: FeatureCollection<Geometry> = {
  type: 'FeatureCollection',
  features: [
    { type: 'Feature', properties: { name: 'Caspian Sea' }, geometry: { type: 'Polygon', coordinates: [[[47.1, 46.6], [53.9, 46.8], [53.4, 41.8], [51.2, 37.2], [49.0, 37.3], [48.7, 39.8], [50.4, 42.1], [47.0, 44.4], [47.1, 46.6]]] } },
    { type: 'Feature', properties: { name: 'Great Lakes' }, geometry: { type: 'MultiPolygon', coordinates: [
      [[[-92.1, 46.8], [-84.6, 46.9], [-82.4, 45.1], [-84.7, 43.7], [-88.5, 44.3], [-91.9, 45.2], [-92.1, 46.8]]],
      [[[-84.8, 43.4], [-78.9, 43.2], [-79.1, 42.0], [-83.1, 41.4], [-84.8, 43.4]]],
      [[[-79.6, 44.1], [-76.1, 44.2], [-76.3, 43.2], [-79.2, 42.7], [-79.6, 44.1]]],
      [[[-77.7, 43.6], [-73.3, 44.2], [-74.6, 43.4], [-76.8, 43.3], [-77.7, 43.6]]],
    ] } },
    { type: 'Feature', properties: { name: 'Lake Baikal' }, geometry: { type: 'Polygon', coordinates: [[[103.7, 51.6], [106.9, 55.7], [109.9, 55.5], [107.5, 52.3], [105.2, 51.5], [103.7, 51.6]]] } },
    { type: 'Feature', properties: { name: 'Lake Victoria' }, geometry: { type: 'Polygon', coordinates: [[[31.8, -0.5], [33.8, 0.2], [34.8, -1.8], [33.2, -2.8], [31.6, -1.3], [31.8, -0.5]]] } },
    { type: 'Feature', properties: { name: 'Lake Tanganyika' }, geometry: { type: 'Polygon', coordinates: [[[29.0, -3.4], [29.7, -3.3], [30.9, -6.2], [29.6, -8.8], [28.6, -7.8], [29.0, -3.4]]] } },
    { type: 'Feature', properties: { name: 'Great Bear Lake' }, geometry: { type: 'Polygon', coordinates: [[[-123.5, 65.5], [-121.0, 66.8], [-117.8, 66.5], [-118.0, 64.9], [-121.6, 64.4], [-123.5, 65.5]]] } },
    { type: 'Feature', properties: { name: 'Great Slave Lake' }, geometry: { type: 'Polygon', coordinates: [[[-114.7, 61.4], [-110.2, 62.5], [-106.2, 62.2], [-108.9, 60.7], [-113.6, 60.8], [-114.7, 61.4]]] } },
    { type: 'Feature', properties: { name: 'Lake Malawi' }, geometry: { type: 'Polygon', coordinates: [[[34.0, -9.5], [34.9, -10.4], [35.4, -13.8], [34.7, -14.4], [34.1, -12.0], [34.0, -9.5]]] } },
  ],
};

export const MAJOR_LAKES = majorLakes;

const CITIES: { name: string; zh: string; lat: number; lon: number }[] = [
  { name: 'Shanghai', zh: '上海', lat: 31.23, lon: 121.47 },
  { name: 'Beijing', zh: '北京', lat: 39.9, lon: 116.4 },
  { name: 'Tokyo', zh: '东京', lat: 35.68, lon: 139.69 },
  { name: 'Seoul', zh: '首尔', lat: 37.56, lon: 126.97 },
  { name: 'Hong Kong', zh: '香港', lat: 22.32, lon: 114.17 },
  { name: 'Taipei', zh: '台北', lat: 25.03, lon: 121.56 },
  { name: 'Singapore', zh: '新加坡', lat: 1.35, lon: 103.82 },
  { name: 'Bangkok', zh: '曼谷', lat: 13.75, lon: 100.5 },
  { name: 'Mumbai', zh: '孟买', lat: 19.07, lon: 72.87 },
  { name: 'New Delhi', zh: '新德里', lat: 28.61, lon: 77.2 },
  { name: 'Dubai', zh: '迪拜', lat: 25.2, lon: 55.27 },
  { name: 'London', zh: '伦敦', lat: 51.51, lon: -0.13 },
  { name: 'Paris', zh: '巴黎', lat: 48.85, lon: 2.35 },
  { name: 'Berlin', zh: '柏林', lat: 52.52, lon: 13.4 },
  { name: 'Moscow', zh: '莫斯科', lat: 55.75, lon: 37.62 },
  { name: 'Istanbul', zh: '伊斯坦布尔', lat: 41.01, lon: 28.98 },
  { name: 'Cairo', zh: '开罗', lat: 30.04, lon: 31.24 },
  { name: 'Nairobi', zh: '内罗毕', lat: -1.29, lon: 36.82 },
  { name: 'Cape Town', zh: '开普敦', lat: -33.92, lon: 18.42 },
  { name: 'New York', zh: '纽约', lat: 40.71, lon: -74.01 },
  { name: 'Los Angeles', zh: '洛杉矶', lat: 34.05, lon: -118.24 },
  { name: 'San Francisco', zh: '旧金山', lat: 37.77, lon: -122.42 },
  { name: 'Chicago', zh: '芝加哥', lat: 41.88, lon: -87.63 },
  { name: 'Miami', zh: '迈阿密', lat: 25.76, lon: -80.19 },
  { name: 'Mexico City', zh: '墨西哥城', lat: 19.43, lon: -99.13 },
  { name: 'São Paulo', zh: '圣保罗', lat: -23.55, lon: -46.63 },
  { name: 'Buenos Aires', zh: '布宜诺斯艾利斯', lat: -34.6, lon: -58.38 },
  { name: 'Sydney', zh: '悉尼', lat: -33.87, lon: 151.21 },
  { name: 'Melbourne', zh: '墨尔本', lat: -37.81, lon: 144.96 },
  { name: 'Auckland', zh: '奥克兰', lat: -36.85, lon: 174.76 },
  { name: 'Honolulu', zh: '檀香山', lat: 21.31, lon: -157.86 },
  { name: 'Reykjavik', zh: '雷克雅未克', lat: 64.15, lon: -21.94 },
  { name: 'Fairbanks', zh: '费尔班克斯', lat: 64.84, lon: -147.72 },
  { name: 'Tromsø', zh: '特罗姆瑟', lat: 69.65, lon: 18.96 },
];

export function nearestCity(lon: number, lat: number): string {
  let best = CITIES[0];
  let bestD = Infinity;
  for (const c of CITIES) {
    const d = Math.hypot((c.lon - lon) * Math.cos(lat * Math.PI / 180), c.lat - lat);
    if (d < bestD) {
      bestD = d;
      best = c;
    }
  }
  return bestD < 11 ? `${best.zh}附近` : Math.abs(lat) > 65 ? '极地海域' : Math.abs(lat) < 25 ? '热带海域 / 陆地' : '全球海域 / 陆地';
}
