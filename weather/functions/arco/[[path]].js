/**
 * Cloudflare Pages Functions：ARCO-ERA5 代理
 * ------------------------------------------
 * Pages 不会执行仓库里的 proxy/worker.js，所以用 Pages Functions 提供同样的 /arco 转发。
 * 路径：weather/functions/arco/[[path]].js  ← 对应 URL /arco/<任意路径>
 *
 * 说明：ARCO-ERA5 所在的 Google 公共桶不返回 CORS 头，浏览器无法直连，必须中转。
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

const PASS_HEADERS = [
  'content-type', 'content-length', 'content-range', 'accept-ranges',
  'etag', 'last-modified',
];

export async function onRequest({ request, params }) {
  if (request.method === 'OPTIONS') return new Response(null, { status: 204, headers: CORS });
  if (request.method !== 'GET' && request.method !== 'HEAD') {
    return new Response('只支持 GET / HEAD', { status: 405, headers: CORS });
  }

  // params.path 是 [[path]] 捕获到的数组
  const segs = Array.isArray(params.path) ? params.path : params.path ? [params.path] : [];
  const rel = segs.join('/');
  if (!rel || rel.includes('..')) {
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
  for (const h of PASS_HEADERS) {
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
