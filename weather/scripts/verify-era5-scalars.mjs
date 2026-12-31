// 数值校验：ARCO-ERA5 标量图层 vs Open-Meteo 的 ERA5 归档（证明单位换算与派生公式正确）
process.env.ARCO_BASE = 'http://127.0.0.1:8001';
const { fetchEra5Scalar, sampleEra5Scalar, fetchEra5Availability } = await import('/tmp/arco.mjs');

const TIME = '2026-12-20T12:00:00Z';
const day = TIME.slice(0, 10);
const pts = [
  { lat: 24.15, lon: 120.67, name: '台中', omLat: 24.15, omLon: 120.67 },
  { lat: 51.5, lon: -0.13, name: '伦敦', omLat: 51.5, omLon: -0.13 },
  { lat: -33.87, lon: 151.21, name: '悉尼', omLat: -33.87, omLon: 151.21 },
];

const avail = await fetchEra5Availability();
console.log(`可用性: 定稿至 ${avail.finalStop}, ERA5T 至 ${avail.provisionalStop}`);

const OM_VAR = {
  temp: 'temperature_2m',
  mean_sea_level_pressure: 'pressure_msl',
  relative_humidity: 'relative_humidity_2m',
  dew_point_temp: 'dew_point_2m',
  total_precipitable_water: 'total_column_integrated_water_vapour',
};

async function omValue(variable, lat, lon) {
  const url = `https://archive-api.open-meteo.com/v1/archive?latitude=${lat}&longitude=${lon}` +
    `&start_date=${day}&end_date=${day}&hourly=${variable}&models=era5&timezone=UTC`;
  const j = await fetch(url).then(r => r.json());
  const hh = j?.hourly;
  if (!hh?.time) return NaN;
  const i = hh.time.indexOf(`${day}T12:00`);
  return i >= 0 ? hh[variable][i] : NaN;
}

for (const overlay of Object.keys(OM_VAR)) {
  const grid = await fetchEra5Scalar(overlay, TIME);
  const rows = [];
  for (const p of pts) {
    const ar = sampleEra5Scalar(grid, p.lon, p.lat);
    const om = await omValue(OM_VAR[overlay], p.omLat, p.omLon);
    const d = Math.abs(ar - om);
    rows.push(`${p.name} ARCO=${ar.toFixed(2)} OM=${Number.isFinite(om) ? om.toFixed(2) : '—'} Δ=${Number.isFinite(om) ? d.toFixed(2) : '—'}`);
  }
  console.log(`\n[${overlay}] ${grid.unit} | 变量 ${grid.variables.join('+')}${grid.derived ? ' | ' + grid.derived : ''}`);
  for (const r of rows) console.log('   ', r);
}
