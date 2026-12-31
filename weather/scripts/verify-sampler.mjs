// 流场采样器验证：双线性 vs 最近邻，跨格点边界时风向是否连续
// 用合成风场（仅测试采样数学，不代表任何真实观测），不需要网络。
import { execSync } from 'node:child_process';

execSync(
  'npx esbuild src/services/earthData.ts --bundle --format=esm --platform=node --outfile=/tmp/ed-verify.mjs --log-level=error',
  { stdio: 'inherit' },
);
const { sampleVector } = await import('/tmp/ed-verify.mjs');

const STEP = 10;
const lats = [];
const lons = [];
for (let la = 60; la >= -60; la -= STEP) lats.push(la);
for (let lo = -180; lo < 180; lo += STEP) lons.push(lo);

const weather = [];
for (const la of lats) {
  for (const lo of lons) {
    // 风向随经度缓慢旋转，模拟流线弯曲的场
    const dir = 90 + 60 * Math.sin((lo * Math.PI) / 180);
    weather.push({
      lon: lo, lat: la, temp: 15, rh: 50, dewPoint: 5, pressure: 1013, precip: 0,
      cloudCover: 20, windSpeed: 8, windDirection: dir, tpw: 20, cape: 100, uv: 3,
    });
  }
}
const field = { kind: 'weather', latStep: STEP, lonStep: STEP, lats, lons, weather, validTime: '2026-01-01T00:00:00Z' };

const angle = (u, v) => (Math.atan2(u, -v) * 180) / Math.PI;
const norm = (d) => Math.abs(((d + 540) % 360) - 180);

// 5°→15° 正好跨过 lon=10° 的格点边界
let bilinearMax = 0;
let prev = null;
for (let lo = 5; lo <= 15.0001; lo += 0.25) {
  const { u, v } = sampleVector(field, lo, 25, 'wind', 'surface');
  const a = angle(u, v);
  if (prev !== null) bilinearMax = Math.max(bilinearMax, norm(a - prev));
  prev = a;
}

const nearestAngle = (lon, lat) => {
  const r = lats.reduce((best, la, i) => (Math.abs(la - lat) < Math.abs(lats[best] - lat) ? i : best), 0);
  const c = lons.reduce((best, lo, i) => (Math.abs(lo - lon) < Math.abs(lons[best] - lon) ? i : best), 0);
  const p = weather[r * lons.length + c];
  const rad = (p.windDirection * Math.PI) / 180;
  return angle(-p.windSpeed * Math.sin(rad), -p.windSpeed * Math.cos(rad));
};
let nearestMax = 0;
prev = null;
for (let lo = 5; lo <= 15.0001; lo += 0.25) {
  const a = nearestAngle(lo, 25);
  if (prev !== null) nearestMax = Math.max(nearestMax, norm(a - prev));
  prev = a;
}

console.log(`跨格点边界扫描（5°→15°，0.25° 步长，格距 ${STEP}°）：`);
console.log(`  双线性   最大相邻跳变 = ${bilinearMax.toFixed(3)}°`);
console.log(`  最近邻   最大相邻跳变 = ${nearestMax.toFixed(3)}°（格内恒定，边界一次跳到底）`);

const pass = bilinearMax < nearestMax / 3 && nearestMax > 3;
console.log(pass ? 'PASS：双线性把方向阶跃变成平滑过渡' : 'FAIL：采样不连续');
process.exit(pass ? 0 : 1);
