const puppeteer = require('puppeteer-core');
const path = require('path');
const fs = require('fs');

const CHROME_PATH = 'C:\\Program Files\\Google\\Chrome\\Application\\chrome.exe';
const OUTPUT_DIR = path.join(__dirname, 'public', 'recordings');

const TARGETS = [
  { id: 'rec_openai_blog', url: 'https://openai.com/index/navier-stokes-solution/' },
  { id: 'rec_openai_tweet', url: 'https://x.com/OpenAI/status/2097374640582668336' },
  { id: 'rec_polynoamial', url: 'https://x.com/polynoamial/status/2097375837670785447' },
  { id: 'rec_clay_math', url: 'https://www.claymath.org/millennium-problems/navier-stokes-equation/' },
  { id: 'rec_wiki_navier', url: 'https://en.wikipedia.org/wiki/Navier%E2%80%93Stokes_equations' },
  { id: 'rec_pigeon_lean', url: 'https://x.com/pigeon__s/status/2097375842837938180' },
  { id: 'rec_haider_timeline', url: 'https://x.com/haider1/status/2097381955264283125' },
  { id: 'rec_haider_early', url: 'https://x.com/haider1/status/2097325631935840629' },
  { id: 'rec_driscoll', url: 'https://x.com/DanDr1s/status/2097379820728725976' },
  { id: 'rec_sama_integrity', url: 'https://x.com/sama/status/2097380833388790253' },
  { id: 'rec_sama_prize', url: 'https://x.com/sama/status/2097380249910854023' },
  { id: 'rec_matthew_berman', url: 'https://x.com/MatthewBerman/status/2097384421091680730' },
  { id: 'rec_alex_getman', url: 'https://x.com/alexgetmancom/status/2097383018616742193' },
  { id: 'rec_sama_frontiers', url: 'https://x.com/sama/status/2097385167002415140' },
];

async function run() {
  if (!fs.existsSync(OUTPUT_DIR)) fs.mkdirSync(OUTPUT_DIR, { recursive: true });
  console.log('Launching browser...');
  const browser = await puppeteer.launch({
    executablePath: CHROME_PATH,
    headless: 'new',
    args: ['--no-sandbox', '--window-size=1920,1080']
  });
  const page = await browser.newPage();
  await page.setViewport({ width: 1920, height: 1080, deviceScaleFactor: 2 });
  
  for (const t of TARGETS) {
    try {
      console.log('Capturing full page:', t.id);
      await page.goto(t.url, { waitUntil: 'networkidle2', timeout: 25000 });
      await new Promise(r => setTimeout(r, 1500));
      const dest = path.join(OUTPUT_DIR, t.id + '.png');
      await page.screenshot({ path: dest, fullPage: true });
      console.log('Saved:', dest);
    } catch(e) {
      console.error('Error on', t.id, e.message);
    }
  }
  await browser.close();
  console.log('All tall recordings captured.');
}
run();
