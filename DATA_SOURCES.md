# 数据源与质量说明

本项目只使用公开、权威、可引用的数据源。下方列出每个变量族的具体来源、空间/时间分辨率、质量控制与许可。

## weather/ — 全球交互地球

| 数据域 | 提供方 | 数据集 / 模式 | 分辨率 | 质量控制 | 许可 |
|---|---|---|---|---|---|
| 气象与等压面（近实时） | [Open-Meteo](https://open-meteo.com/en/docs) | ECMWF IFS 0.25° / GFS 0.25°（`best_match` 无缝选择） | 0.25°，15 min–1 h | 全分块成功校验 + 物理量范围校验（温度、气压、风、湿度、CAPE、UV 等） | CC BY 4.0 |
| 气象（>7 天历史） | Open-Meteo Historical Archive | ECMWF ERA5 / ERA5-Land 再分析 | 0.25°，1 h | 同上；再分析融合卫星与地面观测 | CC BY 4.0 |
| 海洋洋流 / 波浪 / 海温 | [Open-Meteo Marine](https://open-meteo.com/en/docs/marine-weather-api) | Copernicus Marine / MeteoFrance MFWAM / NOAA WAVEWATCH III | 0.08°–0.25°，15 min–1 h | `cell_selection=sea` 海陆掩膜 + 范围校验 | CC BY 4.0 |
| 大气化学 / 颗粒物 | [Open-Meteo Air Quality](https://open-meteo.com/en/docs/air-quality-api) | Copernicus CAMS Global（`domains=cams_global`） | ~0.4°，1 h | 范围校验（PM、CO、CO₂、NO₂、SO₂、沙尘、AOD、AQI） | CC BY 4.0 |
| 极光概率 | [NOAA SWPC](https://www.swpc.noaa.gov/) | OVATION Aurora 30–45 min 预报 | 1° × 1° | 网格完整性 + 0–100% 概率校验；经纬度映射与 `sampleAurora` 对齐 | US Government Open Data |
| 活跃火点（推荐） | [NASA FIRMS](https://firms.modaps.eosdis.nasa.gov/) | VIIRS SNPP 375 m NRT 热异常（近 24 h） | 375 m 点观测 | 需设置 `VITE_NASA_FIRMS_MAP_KEY`；校验经纬度 | NASA Open Data |
| 活跃火点（回退） | [NASA EONET v3](https://eonet.gsfc.nasa.gov/docs/v3) | Wildfires 开放事件（近 14 天） | 事件级 | 仅较大灾害事件，界面与文档明确说明其局限 | NASA Open Data |
| 风云卫星实况云图 | [国家卫星气象中心 NSMC / 中国气象局](https://data.nsmc.org.cn/DataPortal/cn/home/index.html) | FY-4B AGRI 全圆盘真彩色、中国区真彩色（通过 `img.nsmc.org.cn` 官方 XML 清单读取逐帧观测时间） | 1 km · 15 min 逐帧 | 仅允许 `img.nsmc.org.cn` 官方域名；按 XML `time` 精确标注 UTC 观测时间；不做重投影或替代填充；加载失败明确报错并支持重试 | CMA 公开云图服务，需遵守其数据使用规定；原始 L1/L2 数据下载需在 data.cma.cn 实名注册 |
| 底图 | [Natural Earth](https://www.naturalearthdata.com/) / world-atlas | 110 m、50 m 矢量 | 1:110 m / 1:50 m | — | Public Domain |

### 与旧版相比的数据改进

- 删除 `src/data/{liveSeed,marineSeed,airSeed}.json`（15° 低分辨率静态快照）与 `createSyntheticWeather/Marine/Air` 全部合成算法；`GeoField` 不再有 `isSynthetic` / `isFallback`。
- 所有 API 分块必须全部成功，避免残缺地图被静默拼出；缺测格点为 `NaN`，渲染时透明跳过，不作最近邻外推。
- 物理量范围校验拒绝损坏响应；`loadCachedField` 使用 `earth-v3:` 命名空间并校验 `provenance`，绝不读取旧版缓存。
- 修复极光图层渲染中经度 +180° 偏移，与 NOAA OVATION 网格及 `sampleAurora` 保持一致。
- 新增 `src/services/provenance.ts` 溯源注册表、界面右下角数据来源徽章、失败横幅与重试按钮；「关于」弹窗更新为真实数据说明。
- 重要派生量（湿球温度、风功率密度、海温距平/珊瑚热应激、部分气溶胶组分）由核心实测/模式变量按物理公式计算，已在文档中明确标注。

## aerosol/ — 气溶胶粒子轨迹模拟

| 数据域 | 提供方 | 数据集 / 变量 | 分辨率 | 质量控制 | 许可 |
|---|---|---|---|---|---|
| 气溶胶柱质量、地表浓度、质量通量、AOD | [NASA GMAO](https://gmao.gsfc.nasa.gov/) / NASA NCCS OPeNDAP | GEOS-FP `tavg3_2d_aer_Nx`：ducmass、sscmass、bccmass、occmass、brcmass、so4cmass、nicmass 等 7 类 GOCART 物种 + `totexttau` | 原始 0.25° × 0.3125°，展示抽稀至 0.5° × 0.625° / 1° × 1.25°，3 h | 按时间轴逐点核对请求时次；拒绝 NaN、全缺测与超物理上限批次；上游异常重读时间轴最多 8 次 | NASA Open Data |
| 三维风场与地面气压 | NASA GMAO / NASA NCCS OPeNDAP | GEOS-FP `inst3_3d_asm_Np`：u、v、omega（8 个气压层）+ ps | 原始 0.25° × 0.3125°，展示 2° × 2.5°，3 h | 气压层坐标核对 + 上述时次/数值校验 | NASA Open Data |
| 地基 AOD 验证 | [AERONET](https://aeronet.gsfc.nasa.gov/) | Version 3 日均 AOD：**Level 2.0 优先**（最终校准 + 严格质检），样本不足时回退 **Level 1.5**（云剔除） | 全球站点直射太阳观测 | 剔除 AOD ∉ [0,5]、Ångström ∉ [-1,3]、非法坐标与日期；结果含质量等级 `lev20`/`lev15` 及模式相关系数/偏差 | NASA Open Data |

### 与旧版相比的数据改进

- AERONET 从固定 Level 1.5 升级为 **Level 2.0 优先 + 1.5 回退**，并新增观测值合理性校验；数据库 `aeronet_sites` 增加 `level` 列（含自动迁移），响应 `/api/aeronet` 返回质量等级。
- `ingest.ts` 校验增强：拒绝含 NaN、全部为填充值或超出物理上限的 OPeNDAP 批次。
- `/api/health` 扩展为完整数据谱系接口，返回三大数据源的提供机构、数据集、变量、分辨率、时间覆盖、站点数量与摄入状态。
- 界面「数据与方法」同步展示当前 AERONET 质量等级与 GEOS-FP 抽稀说明。

## 引用与免责

数据归属各原始机构（ECMWF、Copernicus/CAMS、Copernicus Marine、MeteoFrance、NOAA、NASA GMAO、AERONET PIs、NASA FIRMS/EONET），使用时请遵守各自引用要求。可视化结果仅供科研、教学与参考，不可替代官方预警、航空或航海决策。

### ARCO-ERA5（Copernicus ERA5 再分析，0.25° 逐小时全球网格）

- **来源**：Copernicus Climate Change Service (C3S) ERA5，Analysis-Ready Cloud-Optimized 版本
- **托管**：Google 公共数据集 `gs://gcp-public-data-arco-era5/ar/full_37-1h-0p25deg-chunk-1.zarr-v3`
- **分辨率**：0.25° × 0.25°（721 × 1440 全球网格），逐小时，10 m 风场 U/V
- **覆盖**：1940-01-01 起；定稿 ERA5 至 `valid_time_stop`（实测 2026-09-30），
  初判 ERA5T 至 `valid_time_stop_era5t`（实测 2026-12-25）。页面上以「初判」徽标区分，绝不把 ERA5T 说成定稿数据。
- **取数方式**：Zarr v2 chunk（blosc + lz4 + byte-shuffle，float32）。
  一个 chunk = 全球一整层，因此「全球 0.25° 风场」= 2 个请求（u、v 各一，合计约 6.7 MB），
  而不是点查询 API 的数千个请求。
- **跨域限制**：该 GCS 桶**不返回 `Access-Control-Allow-Origin`**（GET 与 OPTIONS 预检均实测确认），
  浏览器无法直连。因此页面通过同源 `/arco/*` 代理取数：
  开发/自托管用 `weather/proxy/serve.mjs`，生产用 `weather/proxy/worker.js`（Cloudflare Worker）。
- **交叉验证**：与 Open-Meteo 的 ERA5 归档逐点比对（2026-12-20 12:00 UTC）：
  台中 Δ=0.04 m/s、伦敦 Δ=0.03 m/s、旧金山 Δ=0.77 m/s、悉尼 Δ=2.56 m/s。
  差异主要来自 Open-Meteo 的高程订正与海岸插值，ARCO 为原始网格值。
- **已知边界**：再分析不是预报，最新只到 ERA5T 的 7 天滞后。
  超出范围时页面显式报错，不会用别的数据源冒充 ERA5。

#### ARCO-ERA5 已接入的图层与变量对照

| 图层（界面名） | ERA5 变量 | 换算 / 派生 | 单次请求量 |
| --- | --- | --- | --- |
| 风速（粒子） | `10m_u_component_of_wind` + `10m_v_component_of_wind` | 直接使用，双线性插值 | 2 chunk ≈ 5.1 MB |
| 气温 | `2m_temperature` | K → °C | 1 chunk ≈ 3.3 MB |
| 露点 | `2m_dewpoint_temperature` | K → °C | 1 chunk |
| 湿度 | `2m_temperature` + `2m_dewpoint_temperature` | Magnus 公式推算 | 2 chunk |
| 湿球温度 | 同上 | Stull (2011) 近似推算 | 2 chunk |
| 海平面气压 | `mean_sea_level_pressure` | Pa → hPa | 1 chunk |
| 可降水量 | `total_column_water_vapour` | 直接使用（kg/m² ≡ mm） | 1 chunk |
| 云水量 | `total_column_cloud_liquid_water` + `total_column_cloud_ice_water` | 两者求和 | 2 chunk |
| CAPE | `convective_available_potential_energy` | 直接使用 | 1 chunk |
| 3 小时降水量 | `total_precipitation` | t-2、t-1、t 三小时求和 | 3 chunk |
| 风功率密度 | `100m_u_component_of_wind` + `100m_v_component_of_wind` | ½ρv³，ρ = 1.225 kg/m³ | 2 chunk |

**未接入（继续使用原数据源，页面上不会混淆）**：UV 指数与痛苦指数（ERA5 无对应量或需额外假设）、
化学/颗粒物图层（CAMS）、洋流与海浪（Copernicus Marine）、极光（NOAA SWELL）、活跃火点（NASA）。

**数值校验**（2026-12-20 12:00 UTC，与 Open-Meteo 的 ERA5 归档逐点对比）：

| 图层 | 台中 | 伦敦 | 悉尼 |
| --- | --- | --- | --- |
| 海平面气压 | Δ=0.00 hPa | Δ=0.28 hPa | Δ=0.02 hPa |
| 相对湿度（推算） | Δ=1.77 % | Δ=0.23 % | Δ=2.27 % |
| 气温 | Δ=1.47 °C | Δ=0.33 °C | Δ=1.79 °C |
| 可降水量 | Δ=1.42 kg/m² | Δ=0.06 kg/m² | Δ=0.21 kg/m² |

气压几乎完全一致，说明网格与单位换算无误；气温/湿度的偏差来自 Open-Meteo 的高程订正与海岸插值
（ARCO 是原始 0.25° 格点值）。
