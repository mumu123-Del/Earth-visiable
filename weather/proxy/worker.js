/**
 * Cloudflare Worker：ARCO-ERA5 CORS 代理（生产用，替换 proxy/serve.mjs 的 /arco 部分）
 * -----------------------------------------------------------------------------
 * 部署：
 *   npm i -g wrangler
 *   wrangler deploy proxy/worker.js --name arco-era5-proxy
 * 然后把页面指向它：
 *   VITE_ARCO_BASE=https://arco-era5-proxy.<你的账号>.workers.dev npm run build
 *
 * 免费额度：10 万次请求/天，本页每次切时刻只取 2 个 chunk，够用。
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

export default {
  async fetch(request) {
    const url = new URL(request.url);

    if (request.method === 'OPTIONS') {
      return new Response(null, { status: 204, headers: CORS });
    }
    if (request.method !== 'GET' && request.method !== 'HEAD') {
      return new Response('只支持 GET / HEAD', { status: 405, headers: CORS });
    }
    if (url.pathname === '/health') {
      return Response.json({ ok: true, store: `${BUCKET}/${STORE_PREFIX}` }, { headers: CORS });
    }

    const rel = url.pathname.replace(/^\/arco(?=\/)/, '').replace(/^\/+/, '');
    if (!rel || rel.includes('..') || rel.includes('//')) {
      return new Response('非法路径', { status: 400, headers: CORS });
    }

    const upstream = await fetch(`${BUCKET}/${STORE_PREFIX}/${rel}`, {
      method: request.method,
      headers: {
        // Range 透传是必需的：单个 chunk 约 3 MB，分段读可省流量
        ...(request.headers.get('range') ? { Range: request.headers.get('range') } : {}),
        ...(request.headers.get('if-none-match') ? { 'If-None-Match': request.headers.get('if-none-match') } : {}),
        'User-Agent': 'earth-visiable-arco-proxy/1.0',
      },
    });

    const headers = new Headers(CORS);
    for (const h of ['content-type', 'content-length', 'content-range', 'accept-ranges', 'etag', 'last-modified']) {
      const v = upstream.headers.get(h);
      if (v) headers.set(h, v);
    }
    headers.set('Cache-Control', 'public, max-age=3600');

    return new Response(request.method === 'HEAD' ? null : upstream.body, {
      status: upstream.status,
      headers,
    });
  },
};
