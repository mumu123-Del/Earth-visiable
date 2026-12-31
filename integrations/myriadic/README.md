# MyRiadic × Earth-visiable 集成

## 文件

| 文件 | 说明 |
| --- | --- |
| `myriadic-earth-visiable.patch` | 单个 git 补丁（`git am --keep-cr` 套用），**14,595 字节**，只改 `myriadic.py`、`newtab.html`、`README.md` 三个文件 |
| `MYRIADIC_EARTH_INTEGRATION.md` | 集成说明（本文件的详细版） |

## 做法：入口加载线上版本，不打包页面

早期方案把 Earth-visiable 的 2.45 MB 单文件构建产物塞进安装包，以 `file://` 加载。
现在 `::load_earth` 直接打开线上地址：

```
https://earth-visiable.ssauweatherforecaster2013.workers.dev/
```

- 安装包**减小约 2.45 MB**；集成补丁从 2.4 MB 降到 **14.6 KB**
- 站点更新只需 `git push`（Cloudflare 自动构建），浏览器端下次打开即生效，**无需重新发版**
- 线上域名同样按「内置页」处理：地址栏显示 `myriadic.local/earth`、不写入历史、不可加书签
- 想指向自建部署：设置环境变量 `MYRIADIC_EARTH_URL=https://你的域名/`

## 套用

```bash
cd Myriadic
git am --keep-cr < ../integrations/myriadic/myriadic-earth-visiable.patch
```

## 验证清单

- `☰ → 查看 → 地球实况`、`Ctrl+Shift+E`、搜索页 🌍 入口、地址栏 `myriadic.local/earth` 四条入口都能打开
- 地址栏显示 `myriadic.local/earth`，且 `Ctrl+H` 历史里没有该页面
- 设置 → 新标签页 → 「地球实况 (Earth-visiable)」可把首页换成地球
- 断网时页面明确报错（不显示假的离线副本）
