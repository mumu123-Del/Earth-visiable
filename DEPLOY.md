# 长期部署（把预览变成一个固定网址）

沙箱里的预览端口跟着会话走，会话一结束就没了。想长期挂着，把这两样部署出去就行：
**静态页面**（2.45 MB 的单文件 HTML）和 **`/arco` 代理**（ARCO-ERA5 所在 GCS 桶不返回 CORS 头，必须中转）。

推荐方案是把两者合并成**一个 Cloudflare Worker**——同源部署，浏览器连跨域都不用处理。

---

## 方案 A：Cloudflare Workers（推荐，一体化）

免费额度：**10 万次请求/天**、静态资源免费无限制。本页每切一个时刻只耗 1–2 个请求，日常够用很久。

```bash
cd weather

# 1. 构建（单文件产物 dist/index.html）
npm ci && npm run build

# 2. 登录（浏览器里授权一次）
npx wrangler login

# 3. 部署：wrangler.toml 已经把 dist 当静态资源、/arco 交给 worker
npx wrangler deploy
```

部署完会得到一个 `https://earth-visiable.<你的子域>.workers.dev` 地址，直接就是可用站点。

**已验证**：仓库里这份 `wrangler.toml` + `proxy/worker.js` 在本地 `wrangler dev --local` 下实测通过——
`/` 返回 2,450,803 字节页面、`/arco/.zattrs` 转发正常、Range 请求返回 `206` 且带 `Access-Control-Allow-Origin: *`，
浏览器端切到「ERA5 0.25°」后气温/气压/云水量三层都能正常取数与渲染。

要点：

- `[[assets]]` 段让 Worker 同时托管 `dist/index.html`（`not_found_handling = "single-page-application"`）
- `worker.js` 只在 `/arco/*` 和 `/health` 上介入，其余全部交给静态资源
- 页面默认用同源 `/arco`，所以**不需要设置 `VITE_ARCO_BASE`**

### 自定义域名

```bash
npx wrangler deploy --routes "earth.example.com/*"
```

---


## Cloudflare Workers Builds（Git 自动部署）的正确设置

Workers Builds 的**部署步骤在仓库根目录**执行 `npx wrangler deploy`，所以仓库根必须有配置。
根目录这份 `wrangler.toml` 把 `main` 与 `assets` 都指向 `weather/` 下的正确位置。

控制台 → Workers & Pages → earth-visiable → Settings → Build：

| 字段 | 值 |
| --- | --- |
| Root directory | 留空（仓库根） |
| Build command | `cd weather && npm ci && npm run build` |
| Deploy command | `npx wrangler deploy` |

> 踩过的坑：配置只放在 `weather/wrangler.toml` 时，根目录的 `npx wrangler deploy`
> 找不到它，于是自动生成一份「assets = weather 目录、无 worker 脚本」的配置，
> 结果把 Vite 的源模板 `weather/index.html`（586 字节，指向 `/src/main.tsx`）
> 当成首页发布，`/arco` 与 `/health` 全部 404。
> 根目录配置加上后，`/` 与 `/arco` 都恢复。

## 方案 B：静态托管 + 独立代理

页面放 GitHub Pages / Cloudflare Pages / Vercel，代理单独跑一个 Worker。

`proxy/worker.js` 在没有 `ASSETS` 绑定时会自动退化成**纯代理模式**：

```bash
# 单独部署代理（例如把 wrangler.toml 的 [assets] 段删掉再部署）
npx wrangler deploy proxy/worker.js --name arco-era5-proxy
```

然后构建页面时把代理地址钉进去：

```bash
VITE_ARCO_BASE=https://arco-era5-proxy.<你的子域>.workers.dev npm run build
```

**注意**：`dist/index.html` 不含任何相对资源引用（JS/CSS 全内联），所以放子路径（例如 GitHub Pages 的
`/Earth-visiable/`）也能直接用，不需要改 `base`；但 `VITE_ARCO_BASE` 必须写**绝对地址**，
否则会解析到静态站自己的域名上。

GitHub Pages 每次更新要重新构建：`.github/workflows/pages.yml` 已配好（需要在该仓 Settings → Secrets
里加 `VITE_ARCO_BASE`，或在 workflow 里直接写死）。

---

## 方案 C：自己的服务器（VPS / NAS / 树莓派）

```bash
cd weather
npm ci && npm run build
node proxy/serve.mjs 8000     # 静态 + /arco 代理，零依赖
```

开机自启（systemd）：

```ini
# /etc/systemd/system/earth-visiable.service
[Unit]
Description=Earth-visiable
After=network.target

[Service]
WorkingDirectory=/srv/Earth-visiable/weather
ExecStart=/usr/bin/node proxy/serve.mjs 8000
Restart=always

[Install]
WantedBy=multi-user.target
```

```bash
sudo systemctl enable --now earth-visiable
```

前面再套一层 Nginx / Caddy 处理 HTTPS 即可。

---

## 该选哪个

| 场景 | 选择 |
| --- | --- |
| 只想有个稳定链接、不想维护服务器 | **方案 A**（Cloudflare Workers） |
| 已经有静态站、只想补个代理 | 方案 B |
| 内网 / 自用 / 不想依赖第三方 | 方案 C |
| 需要给很多人用、流量大 | 方案 A + 自定义域名，注意每日请求额度 |

## 部署后的自检

```bash
curl -s https://<你的域名>/health
# {"ok":true,"store":"...arco-era5/...","assets":true}

curl -s -o /dev/null -w "%{http_code}\n" https://<你的域名>/
# 200

curl -s -D - -o /dev/null -H "Range: bytes=0-63" \
  https://<你的域名>/arco/10m_u_component_of_wind/1113119.0.0 | head -3
# HTTP/2 206 ... content-range: bytes 0-63/2528725
```

三条都通，说明页面与数据链路都正常。
