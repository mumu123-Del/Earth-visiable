// 真浏览器验证：ARCO-ERA5 标量图层（温度 / 气压 / 云水量）
import { chromium } from 'playwright';

const URL = 'http://127.0.0.1:8000/';
const browser = await chromium.launch({ args: ['--no-sandbox'] });
const page = await browser.newPage({ viewport: { width: 1440, height: 900 } });

const arco = [];
const jsErrors = [];
page.on('pageerror', e => jsErrors.push(e.message.slice(0, 160)));
page.on('response', async r => {
  if (r.url().includes('/arco/') && !r.url().endsWith('.zattrs')) {
    arco.push({ path: r.url().split('/arco/')[1], status: r.status() });
  }
});

await page.goto(URL, { waitUntil: 'domcontentloaded' });
await page.waitForTimeout(5000);
await page.click('.menu-bars');
await page.waitForTimeout(1000);
await page.locator('button', { hasText: 'ERA5 0.25°' }).first().click();
await page.waitForTimeout(3000);

const overlayInk = () => page.evaluate(() => {
  const c = document.querySelectorAll('canvas')[0];
  const ctx = c.getContext('2d');
  const d = ctx.getImageData(0, 0, c.width, c.height).data;
  let ink = 0;
  for (let i = 3; i < d.length; i += 4) if (d[i] > 8) ink++;
  return ink;
});

const badgeTitle = () => page.evaluate(() => {
  const s = [...document.querySelectorAll('span')].find(x => (x.textContent || '').includes('ERA5 0.25°'));
  return s?.getAttribute('title') ?? null;
});

for (const [label, expectVar] of [['气温', '2m_temperature'], ['海平面气压', 'mean_sea_level_pressure'], ['云水量', 'total_column_cloud_liquid_water']]) {
  const before = arco.length;
  await page.locator('button', { hasText: label }).first().click();
  try {
    await page.waitForFunction(
      v => [...document.querySelectorAll('span')].some(s => (s.getAttribute('title') || '').includes(v)),
      expectVar, { timeout: 45000 },
    );
  } catch { /* 下面统一报告 */ }
  await page.waitForTimeout(2500);
  const ink = await overlayInk();
  const title = await badgeTitle();
  console.log(`\n[${label}] 叠加层像素=${ink}`);
  console.log(`  新请求: ${arco.slice(before).map(a => a.path + ' (' + a.status + ')').join(', ') || '无（命中缓存）'}`);
  console.log(`  徽标: ${title}`);
  if (label === '气温') await page.screenshot({ path: '/home/user/era5-temp.png' });
  if (label === '云水量') await page.screenshot({ path: '/home/user/era5-cloud.png' });
}
console.log('\nJS 错误:', jsErrors.length ? jsErrors.slice(0, 3) : '无');
await browser.close();
