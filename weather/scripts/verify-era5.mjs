// 真实浏览器验证：ERA5 0.25° 风场能否跑通（Playwright + Chromium）
import { chromium } from 'playwright';

const URL = 'http://127.0.0.1:8000/';
const browser = await chromium.launch({ args: ['--no-sandbox'] });
const page = await browser.newPage({ viewport: { width: 1440, height: 900 } });

const consoleErrors = [];
const arcoRequests = [];
page.on('console', m => { if (m.type() === 'error') consoleErrors.push(m.text().slice(0, 200)); });
page.on('pageerror', e => consoleErrors.push('pageerror: ' + e.message.slice(0, 200)));
page.on('response', async r => {
  if (r.url().includes('/arco/')) arcoRequests.push({ url: r.url().split('/arco/')[1], status: r.status(), len: (await r.headerValue('content-length')) ?? '?' });
});

await page.goto(URL, { waitUntil: 'domcontentloaded' });
await page.waitForTimeout(6000);

// 记录切换前的粒子画布像素量
const canvasStats = async () => page.evaluate(() => {
  const cs = [...document.querySelectorAll('canvas')];
  return cs.map(c => {
    const ctx = c.getContext('2d');
    if (!ctx) return { w: c.width, h: c.height, ink: -1 };
    const d = ctx.getImageData(0, 0, Math.min(c.width, 600), Math.min(c.height, 400)).data;
    let ink = 0;
    for (let i = 3; i < d.length; i += 4) if (d[i] > 8) ink++;
    return { w: c.width, h: c.height, ink };
  });
});
const before = await canvasStats();

// 点开菜单并切换到 ERA5
await page.click('.menu-bars');
await page.waitForTimeout(1200);

const btn = page.locator('button', { hasText: 'ERA5 0.25°' }).first();
await btn.click({ timeout: 15000 });
console.log('已点击 ERA5 0.25° 按钮');

// 等 ERA5 chunk 落地
try {
  await page.waitForFunction(
    () => [...document.querySelectorAll('span')].some(s => (s.textContent || '').includes('ERA5 0.25°')),
    { timeout: 60000 },
  );
  console.log('信息栏出现 ERA5 徽标 ✓');
} catch {
  console.log('⚠️ 未等到 ERA5 徽标');
}
await page.waitForTimeout(6000);

const after = await canvasStats();
const badge = await page.evaluate(() => {
  const s = [...document.querySelectorAll('span')].find(x => (x.textContent || '').includes('ERA5 0.25°'));
  return s ? { text: s.textContent.trim(), title: s.getAttribute('title') } : null;
});
const errBanner = await page.evaluate(() => document.querySelector('.data-error-banner')?.textContent?.trim() ?? null);
const notice = await page.evaluate(() => document.querySelector('.notice-banner, .toast')?.textContent?.trim() ?? null);

console.log('画布切换前:', JSON.stringify(before));
console.log('画布切换后:', JSON.stringify(after));
console.log('徽标:', JSON.stringify(badge, null, 0));
console.log('错误条:', errBanner);
console.log('提示条:', notice);
console.log('ARCO 请求:');
for (const r of arcoRequests) console.log('  ', r.status, r.len, 'B', r.url);
console.log('控制台错误:', consoleErrors.length ? consoleErrors.slice(0, 5) : '无');

await page.screenshot({ path: '/home/user/weather/era5-verify.png', fullPage: false });
console.log('截图: /home/user/weather/era5-verify.png');
await browser.close();
