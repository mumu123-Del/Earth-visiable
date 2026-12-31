# 声明 / Notice

## 本项目与原站的关系

**Earth-visiable（earth :: 全球风、气象、海洋状况地图）是仿照
[earth.nullschool.net](https://earth.nullschool.net/zh-cn/) 的界面与交互设计
独立实现的作品。**

- 原作：**Cameron Beccario / Nullschool Technologies Inc.**
  （开源仓库 [cambecc/earth](https://github.com/cambecc/earth)，**MIT 许可**，© 2014 Cameron Beccario）
- 本项目**不是**原站的官方版本、分支、镜像或商业再分发，与原站作者及公司**没有隶属或合作关系**
- 本项目代码为**独立编写**：不包含原站源码、素材、字体或数据接口，也未使用原站的服务器资源
- 数据全部取自公开权威源（详见 [`DATA_SOURCES.md`](DATA_SOURCES.md) 与站内「关于」面板）
- 若原站作者认为本项目的命名、视觉或表述有不妥之处，请通过仓库 issue 联系，会立即调整

## 本项目要解决的问题

原站服务器位于海外，国内访问时常出现首屏加载慢、流场动画卡顿、图层数据拉取超时。
本项目**面向国内气象爱好者**做了针对性优化：

| 做法 | 效果 |
| --- | --- |
| 整个应用内联为单个 HTML 文件（2.45 MB，JS/CSS/WASM 全内联） | 一次请求拿到全部代码，无外部 CDN 依赖，不受第三方域名被墙/限速影响 |
| 数据同源代理（Cloudflare Worker 的 `/arco` 路由） | 绕开 ARCO 存储桶无 CORS 头的限制，边缘节点就近回源 |
| 直接读取 Copernicus ERA5 的 0.25° 原始网格（ARCO Zarr + Blosc） | 风场与 10 个标量图层都是模式原生分辨率，不经二次降采样 |
| 部署在 Cloudflare 边缘节点 | 全球访问快；**中国大陆连通性未经验证**，部分地区/运营商可能不可达，见下方说明 |

## 关于中国大陆的连通性（如实说明）

本项目部署在 Cloudflare 免费版（`*.workers.dev` 域）。**作者无法从中国大陆实测**，
已知事实是：`*.workers.dev` 在大陆部分运营商/地区存在被干扰或不可达的情况，Cloudflare
免费版也不走大陆境内节点（Cloudflare 中国网络需企业版 + 备案）。

也就是说，**「国内可直连」不成立，需要你自己实测**：

```bash
curl -o /dev/null -w "HTTP %{http_code} 耗时 %{time_total}s\n" \
  https://earth-visiable.ssauweatherforecaster2013.workers.dev/health
```

若不通，可选做法：

1. **绑定自定义域名**（Cloudflare 免费版 + 自己的域名，通常比 `*.workers.dev` 稳一些，但仍非境内节点）
2. **备案域名 + 国内静态托管/CDN**（阿里云 OSS、腾讯云 COS、华为云 OBS）：页面最稳；
   `/arco` 代理用同域的函数计算（FC/SCF）转发到本 Worker，再由 Worker 回源 Google 存储
3. 浏览器直连的三个 Open-Meteo 接口在大陆可用性尚可但有限速，必要时同样加一层同域代理

## 数据许可

数据版权与许可归各上游机构所有：Copernicus C3S/CMEMS（ECMWF、EUMETSAT）、
Open-Meteo（CC BY 4.0）、NOAA / NWS / SWPC、NASA EONET / FIRMS、国家卫星气象中心（CMA/NSMC）、
Natural Earth / world-atlas（Public Domain）。本站仅做展示，**不可替代官方气象预警或航海决策依据**。
