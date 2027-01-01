const puppeteer = require('puppeteer-core');
const path = require('path');
const fs = require('fs');

const CHROME_PATH = 'C:\\Program Files\\Google\\Chrome\\Application\\chrome.exe';
const OUTPUT_DIR = path.join(__dirname, 'public', 'screenshots');

const TARGETS = [
  { id: 'openai_blog', url: 'https://openai.com/index/navier-stokes-solution/' },
  { id: 'openai_tweet', url: 'https://x.com/OpenAI/status/2097374640582668336' },
  { id: 'polynoamial_tweet', url: 'https://x.com/polynoamial/status/2097375837670785447' },
  { id: 'haider_timeline', url: 'https://x.com/haider1/status/2097381955264283125' },
  { id: 'pigeon_lean', url: 'https://x.com/pigeon__s/status/2097375842837938180' },
  { id: 'driscoll_impact', url: 'https://x.com/DanDr1s/status/2097379820728725976' },
  { id: 'sama_frontiers', url: 'https://x.com/sama/status/2097385167002415140' },
  { id: 'sama_prize', url: 'https://x.com/sama/status/2097380249910854023' },
  { id: 'sama_integrity', url: 'https://x.com/sama/status/2097380833388790253' },
  { id: 'matthew_berman', url: 'https://x.com/MatthewBerman/status/2097384421091680730' },
  { id: 'alex_getman', url: 'https://x.com/alexgetmancom/status/2097383018616742193' },
  { id: 'haider_early', url: 'https://x.com/haider1/status/2097325631935840629' },
];

async function capture() {
  if (!fs.existsSync(OUTPUT_DIR)) {
    fs.mkdirSync(OUTPUT_DIR, { recursive: true });
  }

  console.log('Launching Chrome from:', CHROME_PATH);
  const browser = await puppeteer.launch({
    executablePath: CHROME_PATH,
    headless: 'new',
    args: [
      '--no-sandbox',
      '--disable-setuid-sandbox',
      '--disable-web-security',
      '--disable-features=IsolateOrigins,site-per-process',
      '--window-size=1920,1080'
    ]
  });

  const page = await browser.newPage();
  await page.setViewport({ width: 1920, height: 1080, deviceScaleFactor: 2 });
  await page.setUserAgent(
    'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36'
  );

  for (const item of TARGETS) {
    const outPath = path.join(OUTPUT_DIR, `${item.id}.png`);
    console.log(`Navigating to ${item.url}...`);
    try {
      await page.goto(item.url, { waitUntil: 'networkidle2', timeout: 20000 });
      await new Promise(r => setTimeout(r, 2000));
      await page.screenshot({ path: outPath, fullPage: false });
      console.log(`Saved screenshot: ${outPath}`);
    } catch (e) {
      console.error(`Failed ${item.id}:`, e.message);
    }
  }

  await browser.close();
  console.log('Finished captures.');
}

capture().catch(console.error);
