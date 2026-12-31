# MyRiadic 内置「地球实况」集成说明

## 结论先行

MyRiadic 不再把 Earth-visiable 的 2.45 MB 单文件应用打进安装包，
而是让内置入口**加载线上部署版本**：

```
https://earth-visiable.ssauweatherforecaster2013.workers.dev/
```

| 项目 | 旧方案 | 现在 |
| --- | --- | --- |
| 页面来源 | `assets/earth-visiable.html`（打包进 exe） | 线上 Cloudflare Worker 同源部署 |
| 安装包体积 | +约 2.45 MB（gzip 后约 797 KB） | 不增加 |
| 集成补丁 | 2,466,927 字节 | **14,595 字节** |
| 更新方式 | 重新 `npm run build` → 覆盖资源 → 重新打包 | `git push` 后自动构建，客户端下次打开即生效 |
| 离线可用性 | 外壳离线、数据在线 | 全在线（数据本来就必须联网） |

## 代码改动（3 个文件）

### `myriadic.py`

```python
EARTH_URL_DEFAULT = "https://earth-visiable.ssauweatherforecaster2013.workers.dev/"
EARTH_URL = (os.environ.get("MYRIADIC_EARTH_URL") or EARTH_URL_DEFAULT).strip()
EARTH_HOST = QUrl(EARTH_URL).host()
```

- `load_earth(view)`：`view.setUrl(QUrl(EARTH_URL)?t=<时间戳>)`，直接加载，不写文件
- `is_earth_url(qurl)`：匹配线上域名（并兼容早期本地文件路径），仍按「内置页」对待
- 不再需要为 `file://` 页面放开 `LocalContentCanAccessRemoteUrls`

### `newtab.html`

搜索页新增「🌍 地球实况 · Earth-visiable（Ctrl+Shift+E）」入口，指向虚拟路由 `myriadic.local/earth`。

### `README.md`

说明内置入口、数据来源、以及 `MYRIADIC_EARTH_URL` 的用法。

## 数据来源（页面侧负责）

Open-Meteo（ECMWF IFS / ERA5 / CAMS / MFWAM）、Copernicus C3S ERA5（ARCO 0.25° 原始网格）、
NOAA SWPC OVATION、NASA EONET / FIRMS、国家卫星气象中心 NSMC FY-4B 云图。
全部为真实观测/模式数据，不使用合成替代。

## 套用与回退

```bash
cd Myriadic
git am --keep-cr < ../integrations/myriadic/myriadic-earth-visiable.patch   # 套用
git reset --hard ORIG_HEAD                                                 # 回退
```
