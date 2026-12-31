#!/usr/bin/env node
/**
 * ARCO-ERA5 CORS 代理（开发/自托管用，零依赖）
 * -------------------------------------------------
 * 为什么要它：Google 公共桶 `gcp-public-data-arco-era5` 不返回
 * Access-Control-Allow-Origin，浏览器无法直连；这个代理只做一件事——
 * 把该桶里的 Zarr 读取请求转发出去，并补上 CORS 头与 Range 透传。
 *
 * 用法：node proxy/arco-proxy.mjs [端口]
 * 路由：GET /arco/<相对 store 的路径>      → ar/full_37-1h-0p25deg-chunk-1.zarr-v3/<路径>
 *       GET /health                        → 健康检查
 *
 * 安全：
 *   - 只允许 GET / HEAD / OPTIONS
 *   - 目标主机、桶、前缀写死，路径禁止 ".."，不做开放代理
 *   - 只透传 Range / If-None-Match / If-Modified-Since
 */

import http from 'node:http';
import { setTimeout as delay } from 'node:timers/promises';

const PORT = Number(process.argv[2] ?? process.env.ARCO_PROXY_PORT ?? 8001);
const BUCKET = 'https://storage.googleapis.com/gcp-public-data-arco-era5';
const STORE_PREFIX = 'ar/full_37-1h-0p25deg-chunk-1.zarr-v3';
const UA = 'earth-visiable-arco-proxy/1.0';

const PASS_REQUEST_HEADERS = ['range', 'if-none-match', 'if-modified-since'];
const PASS_RESPONSE_HEADERS = [
  'content-type', 'content-length', 'content-range', 'accept-ranges',
  'etag', 'last-modified', 'cache-control',
];

function cors(res) {
  res.setHeader('Access-Control-Allow-Origin', '*');
  res.setHeader('Access-Control-Allow-Methods', 'GET, HEAD, OPTIONS');
  res.setHeader('Access-Control-Allow-Headers', 'Range, If-None-Match, If-Modified-Since');
  res.setHeader('Access-Control-Expose-Headers', 'Content-Range, Content-Length, Accept-Ranges, ETag');
  res.setHeader('Access-Control-Max-Age', '86400');
}

function buildTarget(rawPath) {
  // 同时接受 /arco/<path> 与 /<path> 两种写法
  const rel = rawPath.replace(/^\/arco(?=\/)/, '').replace(/^\/+/, '');
  if (!rel) return null;
  if (rel.includes('..') || rel.includes('//')) return null;    // 防目录穿越
  return `${BUCKET}/${STORE_PREFIX}/${rel}`;
}

const server = http.createServer(async (req, res) => {
  cors(res);

  if (req.method === 'OPTIONS') {
    res.writeHead(204).end();
    return;
  }
  if (req.method !== 'GET' && req.method !== 'HEAD') {
    res.writeHead(405, { 'Content-Type': 'text/plain; charset=utf-8' }).end('只支持 GET / HEAD');
    return;
  }
  if (req.url === '/health' || req.url === '/healthz') {
    res.writeHead(200, { 'Content-Type': 'application/json' }).end(
      JSON.stringify({ ok: true, bucket: BUCKET, prefix: STORE_PREFIX, uptime: process.uptime() }),
    );
    return;
  }

  const target = buildTarget(req.url.split('?')[0]);
  if (!target) {
    res.writeHead(400, { 'Content-Type': 'text/plain; charset=utf-8' }).end('非法路径');
    return;
  }

  const headers = { 'User-Agent': UA, Accept: '*/*' };
  for (const h of PASS_REQUEST_HEADERS) {
    if (req.headers[h]) headers[h] = req.headers[h];
  }

  let upstream;
  for (let attempt = 0; attempt < 3; attempt++) {
    try {
      upstream = await fetch(target, { method: req.method, headers, redirect: 'follow' });
      if (upstream.status < 500) break;
    } catch (err) {
      if (attempt === 2) {
        res.writeHead(502, { 'Content-Type': 'text/plain; charset=utf-8' })
          .end(`上游取数失败：${err instanceof Error ? err.message : String(err)}`);
        return;
      }
      await delay(300 * (attempt + 1));
    }
  }

  const out = {};
  for (const h of PASS_RESPONSE_HEADERS) {
    const v = upstream.headers.get(h);
    if (v) out[h] = v;
  }
  if (!out['cache-control']) out['cache-control'] = 'public, max-age=3600';
  if (!out['content-type']) out['content-type'] = 'application/octet-stream';
  // 让浏览器知道这是二进制分块，避免被中间层尝试解析
  res.writeHead(upstream.status, out);

  if (req.method === 'HEAD') {
    res.end();
    return;
  }
  try {
    const buf = Buffer.from(await upstream.arrayBuffer());
    res.end(buf);
  } catch (err) {
    res.end();
    console.error('转发中断', err);
  }
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`ARCO-ERA5 代理已启动: http://0.0.0.0:${PORT}`);
  console.log(`  GET /arco/<store 相对路径>   → ${BUCKET}/${STORE_PREFIX}/<路径>`);
  console.log(`  GET /health                  → 健康检查`);
});
