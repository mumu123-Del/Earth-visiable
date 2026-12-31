/**
 * Cloudflare Worker：静态页面 + ARCO-ERA5 代理（一体化部署）
 * ---------------------------------------------------------------
 * 一个 Worker 同时做两件事，页面与数据同源，浏览器完全不需要跨域：
 *   1. /arco/*  → 转发到 Google 公共桶上的 ARCO Zarr（补 CORS 头、透传 Range）
 *   2. 其余路径 → 直接由 Workers Static Assets 提供（wrangler.toml 里的 [assets]）
 *
 * 部署：见仓库根目录 DEPLOY.md（wrangler deploy）。
 * 只当纯代理用（静态页面放在别处）也支持：没有 ASSETS 绑定时自动退化为代理模式。
 */

const BUCKET = 'https://storage.googleapis.com/gcp-public-data-arco-era5';
const STORE_PREFIX = 'ar/full_37-1h-0p25deg-chunk-1.zarr-v3';

const CORS = {
  'Access-Control-Allow-Origin': '*',
  'Access-Control-Allow-Methods': 'GET, HEAD, OPTIONS',
  'Access-Control-Allow-Headers': 'Range, If-None-Match, If-Modified-Since',
  'Access-Control-Expose-Headers': 'Content-Range, Content-Length, Accept-Ranges, ETag',
  'Access-Control-Max-Age': '86400',
};

const PASS_RESPONSE_HEADERS = [
  'content-type', 'content-length', 'content-range', 'accept-ranges',
  'etag', 'last-modified',
];

async function handleArco(request, url) {
  if (request.method === 'OPTIONS') {
    return new Response(null, { status: 204, headers: CORS });
  }
  if (request.method !== 'GET' && request.method !== 'HEAD') {
    return new Response('只支持 GET / HEAD', { status: 405, headers: CORS });
  }

  const rel = url.pathname.replace(/^\/arco(?=\/)/, '').replace(/^\/+/, '');
  if (!rel || rel.includes('..') || rel.includes('//')) {
    return new Response('非法路径', { status: 400, headers: CORS });
  }

  const upstreamHeaders = { 'User-Agent': 'earth-visiable-arco-proxy/1.0' };
  const range = request.headers.get('range');
  const inm = request.headers.get('if-none-match');
  if (range) upstreamHeaders.Range = range;
  if (inm) upstreamHeaders['If-None-Match'] = inm;

  const upstream = await fetch(`${BUCKET}/${STORE_PREFIX}/${rel}`, {
    method: request.method,
    headers: upstreamHeaders,
    cf: { cacheEverything: true, cacheTtl: 86400 },
  });

  const headers = new Headers(CORS);
  for (const h of PASS_RESPONSE_HEADERS) {
    const v = upstream.headers.get(h);
    if (v) headers.set(h, v);
  }
  if (!headers.has('content-type')) headers.set('content-type', 'application/octet-stream');
  headers.set('Cache-Control', 'public, max-age=86400');

  return new Response(request.method === 'HEAD' ? null : upstream.body, {
    status: upstream.status,
    headers,
  });
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);

    if (url.pathname === '/arco' || url.pathname.startsWith('/arco/')) {
      return handleArco(request, url);
    }
    if (url.pathname === '/health') {
      return Response.json(
        { ok: true, store: `${BUCKET}/${STORE_PREFIX}`, assets: Boolean(env?.ASSETS) },
        { headers: CORS },
      );
    }

    // 静态资源模式（wrangler.toml 配置 [assets] 后可用）
    if (env?.ASSETS) return env.ASSETS.fetch(request);

    return new Response(
      '此 Worker 仅提供 /arco 代理。静态页面请放在别处，并把 VITE_ARCO_BASE 指向本域名。',
      { status: 404, headers: { 'Content-Type': 'text/plain; charset=utf-8', ...CORS } },
    );
  },
};
