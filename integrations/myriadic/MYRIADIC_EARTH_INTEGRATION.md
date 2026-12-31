# MyRiadic × Earth-visiable 集成说明

把 Earth-visiable 天气/卫星可视化应用打包进 MyRiadic 浏览器（V0.2 上游 `1be59f3`），
支持 **设为新标签页** 与 **独立内嵌标签页** 两种用法。

- 本地仓库：`/home/user/Myriadic`，分支 `feature/earth-visiable`，提交 `7b7cc02`
- 单文件补丁：`integrations/myriadic/myriadic-earth-visiable.patch`（`git am` 可直接套用，含全部改动与 1.8 MB 内置页面）
- 存放位置：本仓库 `integrations/myriadic/`，随 Earth-visiable 一起版本管理
- 尚未合并到 MyRiadic 上游：上游是 `XDEDMsxy/Myriadic`，需要对该仓库有写权限的 token（之前那个 PAT 只授权 `mumu123-Del/Earth-visiable`）

---

## 一、改了什么

| 文件 | 变更 |
| --- | --- |
| `assets/earth-visiable.html` | 新增。由 Earth-visiable 的 `weather/dist/index.html` 单文件构建产物复制而来（2,450,803 字节，JS/CSS 全部内联，离线外壳） |
| `myriadic.py` | 新增 `load_earth()` / `open_earth_page()` / `is_earth_url()` / `address_text()`；设置项「新标签页」；菜单「查看 → 地球实况」+ `Ctrl+Shift+E`；虚拟路由 `myriadic.local/earth` |
| `newtab.html` | 搜索框下方新增「🌍 地球实况 · Earth-visiable」入口 |
| `build.bat` | PyInstaller 增加 `--add-data "assets\earth-visiable.html;assets"` |
| `MyRiadic.spec` | `datas` 增加 `('assets/earth-visiable.html', 'assets')`（用 spec 打包时同样带上） |
| `README.md` | 新增「内置地球实况」章节、快捷键表与源码结构 |

`installer.iss` 无需改动：它按 `dist\MyRiadic\*` 递归复制。

### 两种用法

1. **独立标签页**：`☰ → 查看 → 地球实况 (Earth-visiable)`、`Ctrl+Shift+E`、搜索页上的 🌍 按钮，或地址栏输入 `myriadic.local/earth`
2. **设为新标签页**：`☰ → 设置 → 新标签页 → 地球实况 (Earth-visiable)`（默认仍是极简搜索页）；此后 `Ctrl+T`、主页按钮、新窗口首页都直接是地球实况

### 关键实现细节

- 与内置搜索页同款做法：把 HTML 写入用户数据目录（`DATA_DIR/earth-visiable.html`）再以 `file://...?t=<ms>` 加载，避免缓存并让刷新/前进后退稳定；写入失败时退回 `setHtml(html, NTP_BASE_URL)`
- **必须放开 `LocalContentCanAccessRemoteUrls`**：Qt WebEngine 默认禁止 `file://` 页面请求远程资源，而地球实况的所有图层都来自在线权威源。只对这个页面（`view.page().settings()`）放开，不影响其他网页
- 内置页面按「内部页面」对待：地址栏显示 `myriadic.local/earth` 而不是本地文件路径、不写入历史记录、不参与书签（星标禁用并提示「内置页面无需收藏」）
- 资源缺失时显示明确的「地球实况资源缺失，请重新构建 MyRiadic」页面，不加载任何替代内容
- 数据真实性不变：仍是从 Open-Meteo（ECMWF IFS / ERA5 / CAMS / MFWAM）、NOAA SWPC OVATION、NASA FIRMS/EONET、国家卫星气象中心 NSMC FY-4B 实时获取的真实观测/模式数据，带来源标注与时间戳，失败时明确报错并可重试

---

## 二、实测验证（离屏 Qt WebEngine 6.12.1 / Linux）

用 `QT_QPA_PLATFORM=offscreen` 真正实例化 `MainWindow` 做的端到端验证：

| 检查项 | 结果 |
| --- | --- |
| 内置资源存在 | ✅ 1,791 KB |
| `load_earth()` 后 URL | ✅ `file://…/earth-visiable.html`，标题 `Earth-visiable :: 全球风、气象与大气实况` |
| 页面渲染 | ✅ 2 个 canvas，正文含「风云卫星云图 / 风速」等图层控件 |
| `file://` 下远程数据 | ✅ `fetch` Open-Meteo 返回 200（台中 16.5 °C） |
| `file://` 下 CORS 图像源 | ✅ NSMC FY-4B XML 返回 200（55,028 字节） |
| `file://` 下 localStorage | ✅ 可读写（图层缓存 `earth-v3:` 正常） |
| 设为新标签页 | ✅ 设置后 `Ctrl+T` 新标签直接是地球实况 |
| 改回搜索页 | ✅ 新标签恢复 `newtab.html` |
| 虚拟路由 `myriadic.local/earth` | ✅ 被拦截并加载地球实况 |
| 地址栏 | ✅ 显示 `myriadic.local/earth` |
| 书签星标 | ✅ 禁用，提示「内置页面无需收藏」 |
| `Ctrl+Shift+E` | ✅ 已注册为主窗口 action |
| 上游自测 `_verify_bugfixes.py` | ✅ 54/54 全通过（无回归） |

说明：本次验证环境无 GPU（OpenGL 上下文创建失败），WebGL 图层画面无法在离屏环境截图，但页面加载、数据请求、CORS 与本地存储均已确认可用；Windows 上 Chromium 会走正常 GPU 路径。

---

## 三、怎么打包发布

```bat
:: 1)（可选）更新内置页面到最新版 Earth-visiable
cd Earth-visiable\weather
npm ci && npm run build
copy /Y dist\index.html ..\..\Myriadic\assets\earth-visiable.html

:: 2) 打包 exe（自动带上 newtab.html 与 assets\earth-visiable.html）
cd MyRiadic
build.bat

:: 3) 生成安装包
iscc installer.iss
```

体积影响：安装包增加约 2.45 MB（gzip 后约 797 KB）。

---

## 四、应用到 MyRiadic 上游

补丁适用于 MyRiadic V0.2（上游 `1be59f3`）：

```bash
git clone https://github.com/XDEDMsxy/Myriadic.git
cd Myriadic
# 上游源文件是 CRLF 行尾，必须加 --keep-cr，否则 git am 会报 "patch does not apply"
git am --keep-cr <本仓库路径>/integrations/myriadic/myriadic-earth-visiable.patch
```

之后按上一节 `build.bat` / `iscc installer.iss` 打包即可。若要直接推到 `XDEDMsxy/Myriadic`，
还需要对该仓库有写权限的凭据；当前集成已完整保存在本仓库，不依赖上游。
