#!/usr/bin/env node
/**
 * 预览/自托管服务器：静态 dist + 同源 /arco 代理
 * -------------------------------------------------
 * 为什么需要：ARCO-ERA5 所在 GCS 桶不返回 CORS 头，浏览器直连会被拦；
 * 让页面从同源 /arco/... 取数，由本服务器转发，就不再涉及跨域。
 * 生产环境等价物：Cloudflare Worker / Nginx 反代 / 任意边缘函数。
 *
 * 用法：node proxy/serve.mjs [端口]
 */

import http from 'node:http';
import { createReadStream } from 'node:fs';
import { stat } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const PORT = Number(process.argv[2] ?? process.env.PORT ?? 8000);
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..', 'dist');
const BUCKET = 'https://storage.googleapis.com/gcp-public-data-arco-era5';
const STORE_PREFIX = 'ar/full_37-1h-0p25deg-chunk-1.zarr-v3';

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.jpg': 'image/jpeg',
  '.ico': 'image/x-icon',
  '.webp': 'image/webp',
  '.wasm': 'application/wasm',
};

async function proxyArco(req, res, relPath) {
  const rel = relPath.replace(/^\/+/, '');
  if (!rel || rel.includes('..') || rel.includes('//')) {
    res.writeHead(400, { 'Content-Type': 'text/plain; charset=utf-8' }).end('非法路径');
    return;
  }
  const headers = { 'User-Agent': 'earth-visiable-arco-proxy/1.0', Accept: '*/*' };
  for (const h of ['range', 'if-none-match', 'if-modified-since']) {
    if (req.headers[h]) headers[h] = req.headers[h];
  }
  let upstream;
  try {
    upstream = await fetch(`${BUCKET}/${STORE_PREFIX}/${rel}`, { headers });
  } catch (err) {
    res.writeHead(502, { 'Content-Type': 'text/plain; charset=utf-8' })
      .end(`上游取数失败：${err instanceof Error ? err.message : String(err)}`);
    return;
  }
  const out = { 'cache-control': 'public, max-age=3600' };
  for (const h of ['content-type', 'content-length', 'content-range', 'accept-ranges', 'etag', 'last-modified']) {
    const v = upstream.headers.get(h);
    if (v) out[h] = v;
  }
  if (!out['content-type']) out['content-type'] = 'application/octet-stream';
  res.writeHead(upstream.status, out);
  if (req.method === 'HEAD') { res.end(); return; }
  res.end(Buffer.from(await upstream.arrayBuffer()));
}

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url ?? '/', 'http://localhost');
  if (url.pathname.startsWith('/arco/')) {
    await proxyArco(req, res, url.pathname.slice('/arco/'.length));
    return;
  }

  let filePath = path.join(ROOT, decodeURIComponent(url.pathname));
  if (!filePath.startsWith(ROOT)) {
    res.writeHead(403).end('禁止访问');
    return;
  }
  try {
    const info = await stat(filePath);
    if (info.isDirectory()) filePath = path.join(filePath, 'index.html');
  } catch {
    filePath = path.join(ROOT, 'index.html');   // 单页应用回退
  }

  try {
    const info = await stat(filePath);
    res.writeHead(200, {
      'Content-Type': MIME[path.extname(filePath)] ?? 'application/octet-stream',
      'Content-Length': info.size,
      'Cache-Control': 'no-cache',
    });
    if (req.method === 'HEAD') { res.end(); return; }
    createReadStream(filePath).pipe(res);
  } catch {
    res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' }).end('未找到');
  }
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`静态 + ARCO 代理已启动: http://0.0.0.0:${PORT}`);
  console.log(`  静态目录: ${ROOT}`);
  console.log(`  /arco/* → ${BUCKET}/${STORE_PREFIX}/*`);
});
