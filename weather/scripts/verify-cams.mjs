// 真浏览器验证：CAMS 化学/颗粒物图层是否恢复（曾经 aqi=695 越界导致整场被拒）
import { chromium } from 'playwright';
const browser = await chromium.launch({ args: ['--no-sandbox'] });
const page = await browser.newPage({ viewport: { width: 1440, height: 900 } });
const errs = [], warns = [], cams = [];
page.on('pageerror', e => errs.push(e.message.slice(0, 160)));
page.on('console', m => {
  const t = m.text();
  if (m.type() === 'warning' && t.includes('data-quality')) warns.push(t.slice(0, 200));
});
page.on('response', r => {
  if (r.url().includes('air-quality-api')) cams.push({ status: r.status(), points: (r.url().match(/latitude=([^&]*)/)?.[1] || '').split(',').length });
});

await page.goto('http://127.0.0.1:8000/', { waitUntil: 'domcontentloaded' });
await page.waitForTimeout(5000);
await page.click('.menu-bars');
await page.waitForTimeout(800);
await page.locator('button', { hasText: '化学' }).first().click();

try {
  await page.waitForFunction(
    () => !document.querySelector('.data-error-banner') &&
      [...document.querySelectorAll('button')].some(b => (b.textContent || '').includes('PM2.5')),
    { timeout: 90000 },
  );
} catch { /* 报告里体现 */ }

await page.waitForTimeout(4000);
const state = await page.evaluate(() => ({
  error: document.querySelector('.data-error-banner')?.textContent?.trim() ?? null,
  dataset: document.querySelector('.provenance-dataset')?.textContent?.trim() ?? null,
  provider: document.querySelector('.data-provenance a')?.textContent?.trim() ?? null,
}));
const ink = await page.evaluate(() => {
  const c = document.querySelectorAll('canvas')[0];
  const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data;
  let n = 0; for (let i = 3; i < d.length; i += 4) if (d[i] > 8) n++;
  return n;
});
console.log('错误条:', state.error);
console.log('数据源:', state.provider, state.dataset);
console.log('叠加层像素:', ink);
console.log('CAMS 请求:', cams.length, '个，状态', [...new Set(cams.map(c => c.status))]);
console.log('data-quality 警告:', warns.length ? warns.slice(0, 3) : '无');
console.log('JS 错误:', errs.length ? errs.slice(0, 3) : '无');
await page.screenshot({ path: '/home/user/cams-verify.png' });
await browser.close();
