# MyRiadic × Earth-visiable

把本仓库的 `weather/`（Earth-visiable 天气/卫星可视化）打包进 [MyRiadic](https://github.com/XDEDMsxy/Myriadic)
浏览器（V0.2）的集成成果，按「补丁 + 说明」的形式保存在这里，方便脱离 MyRiadic 上游独立存档。

| 文件 | 说明 |
| --- | --- |
| `MYRIADIC_EARTH_INTEGRATION.md` | 集成说明：改了哪些文件、两种用法、验证结果、打包与上游应用步骤 |
| `myriadic-earth-visiable.patch` | 单个 git 补丁（`git am --keep-cr` 可直接套用，需 `--keep-cr` 因为上游文件是 CRLF），含 `myriadic.py`、`newtab.html`、`build.bat`、`MyRiadic.spec`、`README.md` 与 2.45 MB 的 `assets/earth-visiable.html` |

## 应用

```bash
git clone https://github.com/XDEDMsxy/Myriadic.git
cd Myriadic
git am --keep-cr /path/to/integrations/myriadic/myriadic-earth-visiable.patch
```

集成后的效果：

- `☰ → 查看 → 地球实况 (Earth-visiable)` / `Ctrl+Shift+E` / 地址栏 `myriadic.local/earth` 打开内置地球实况
- `☰ → 设置 → 新标签页` 可把地球实况设为首页（默认仍是极简搜索页）
- 内置页面为离线外壳，图层数据实时取自 Open-Meteo、NOAA SWPC、NASA FIRMS/EONET、国家卫星气象中心 NSMC FY-4B 等权威源，带来源标注与 UTC 时间戳，失败时明确报错而不显示替代数据

## 更新内置页面

`weather/` 改动后重新构建并同步进补丁对应的资源文件即可：

```bash
cd weather && npm run build
cp dist/index.html ../Myriadic/assets/earth-visiable.html
```
