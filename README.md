# Earth-visiable

> 站内标题：**Earth-visiable :: 全球风、气象与大气实况**（曾用 `earth`，因与原站辨识度过高而改名）

地球科学可视化项目集合。所有图层均直接来自权威数值预报模式、再分析资料与卫星/地面观测，**不使用合成场、气候态或低分辨率种子快照伪造数据**。上游失败时明确报错并支持重试，而不是静默切换到假数据。

仓库已由原先的两个压缩包展开为可直接阅读、构建与部署的源码目录：

| 目录 | 技术栈 | 内容 |
|---|---|---|
| [`weather/`](./weather) | Vite + React + TypeScript + Canvas | 全球风场、气温、降水、海洋洋流/波浪/海温、CAMS 大气成分、NOAA 极光、卫星火点交互地球 |
| [`aerosol/`](./aerosol) | Next.js 16 + Drizzle + PostgreSQL | 基于 NASA GEOS-FP 的 7 类气溶胶柱质量、近地面浓度与输送速度、三维风场轨迹积分、AERONET 站点验证 |

详细的数据来源、分辨率、许可与引用见 [`DATA_SOURCES.md`](./DATA_SOURCES.md)。

## 数据质量原则

1. **真实源优先**：气象 ECMWF IFS / ERA5、海洋 Copernicus Marine / MFWAM / WAVEWATCH III、大气成分 Copernicus CAMS、气溶胶 NASA GMAO GEOS-FP、地基观测 AERONET V3、极光 NOAA SWPC OVATION、火点 NASA FIRMS / EONET，以及国家卫星气象中心（NSMC）FY-4B 风云卫星实况云图（顶栏「风云卫星云图」逐帧查看）。
2. **零合成兜底**：已移除 `weather` 中的 `createSynthetic*` 生成器与三份 15° 种子 JSON；接口异常时清空该图层并显示错误与「重试」。
3. **严格完整性**：所有分块请求必须全部成功；物理量做范围合理性校验；缺测格点保持透明，不做空间外推伪填充；气溶胶摄入拒绝 NaN、全缺测与超物理上限的响应。
4. **可溯源**：每个 `GeoField` 携带 `provenance`（提供方、数据集、分辨率、许可、链接）并显示在界面；`/api/health` 返回数据谱系、时间覆盖与摄入状态。

## 快速启动

### weather（前端静态应用）

```bash
cd weather
npm install
# 可选：配置 NASA FIRMS MAP_KEY 启用 VIIRS 375 m 卫星火点
cp .env.example .env.local
npm run dev
```

`npm run build` 生成单文件 `dist/index.html`（`vite-plugin-singlefile`），可直接静态托管。

风场有两个数据源，界面上「ERA5 0.25°」按钮切换：

| 数据源 | 网格 | 覆盖时段 | 取数 |
| --- | --- | --- | --- |
| Open-Meteo（ECMWF IFS / GFS / ERA5） | 5° / 10° 点网格 | 实时与预报 | 点查询 API，分块并发 |
| **Copernicus ERA5 (ARCO)** | **0.25° 真网格** | 1940 → ERA5T 最新（约 7 天滞后） | Zarr chunk，全球 2 个请求 |

叠加标量图层时，「ERA5 0.25°」模式同样走 ARCO 网格（每变量每时刻 1 个 chunk）：
气温、露点、湿度、湿球温度、海平面气压、可降水量、云水量、CAPE、3 小时降水量、风功率密度。
UV 指数、痛苦指数、化学/颗粒物、洋流海浪、极光继续使用各自原有数据源，界面会如实标注当前图层取自哪里。

ARCO-ERA5 所在的 Google 公共桶没有 CORS 头，必须经代理：

```bash
npm run serve        # 静态 dist + 同源 /arco 代理（开发/自预览）
npm run arco-proxy   # 只跑代理（8001 端口）
```

生产部署用 `proxy/worker.js`（Cloudflare Worker）：

```bash
wrangler deploy proxy/worker.js --name arco-era5-proxy
VITE_ARCO_BASE=https://arco-era5-proxy.<账号>.workers.dev npm run build
```

### aerosol（Next.js + PostgreSQL）

```bash
cd aerosol
npm install
cp .env.example .env.local   # 设置 DATABASE_URL
npm run dev
```

服务启动时通过 `instrumentation.ts` 自动建表并从 NASA NCCS OPeNDAP 增量摄入最近 48 小时与未来 24 小时的 GEOS-FP 数据；AERONET 观测按小时刷新。

## 声明

本项目**仿照 [earth.nullschool.net](https://earth.nullschool.net/zh-cn/) 的界面与交互设计独立实现**，
并非原站的官方版本或分支，与原站作者 Cameron Beccario / Nullschool Technologies Inc. 没有隶属关系；
代码独立编写，不含原站源码、素材或数据接口。原站是 MIT 许可的开源项目（© 2014 Cameron Beccario，
[cambecc/earth](https://github.com/cambecc/earth)），设计启发致谢。

**做这个的原因**：原站服务器在海外，国内访问常有首屏慢、动画卡顿、图层拉不下来。本项目把整个应用内联成
单个 HTML 文件、数据走同源代理直连权威源，并直接读取 Copernicus ERA5 的 0.25° 原始网格。
**注意**：站点部署在 Cloudflare 免费版（*.workers.dev），作者无法从中国大陆实测，该域名在大陆部分运营商
可能不可达，请先自测；详见 [`NOTICE.md`](NOTICE.md)。

## 长期部署

预览端口随沙箱会话消失；要固定网址请见 [`DEPLOY.md`](DEPLOY.md)：推荐把静态页面与 `/arco` 代理
合并成一个 Cloudflare Worker（同源部署，免费额度 10 万请求/天，已本地验证通过）。

## 验证状态

- `weather`：`npx tsc --noEmit` 与 `npm run build` 通过。
- `aerosol`：`npm run build`（含 Next.js TypeScript 检查）通过。

## 桌面浏览器集成（可选）

`integrations/myriadic/` 保存了把 `weather/` 打包进 [MyRiadic](https://github.com/XDEDMsxy/Myriadic) 浏览器
（Qt WebEngine，V0.2）的完整改动：补丁可直接 `git am`，集成后可设为新标签页或用 `Ctrl+Shift+E` 打开。
详见 [`integrations/myriadic/MYRIADIC_EARTH_INTEGRATION.md`](integrations/myriadic/MYRIADIC_EARTH_INTEGRATION.md)。
