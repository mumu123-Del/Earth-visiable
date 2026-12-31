import type { DataProvenance } from '../types';

/** 全部图层均直接来自公开权威模式/观测，不使用任何合成或气候态替代数据。 */
export const DATA_SOURCES = {
  arcoEra5: {
    provider: 'Copernicus C3S ERA5（ARCO）',
    dataset: 'ERA5 0.25° 逐小时再分析 · 10 m 风场与地面标量',
    resolution: '0.25° × 0.25°（721 × 1440 全球网格）',
    url: 'https://cds.climate.copernicus.eu/datasets/reanalysis-era5-single-levels',
    license: 'Copernicus CDS 许可（CC BY 4.0 衍生）',
    note: 'ERA5T 为初判数据、未经最终质控；经同源代理读取 Google 公共桶上的 ARCO Zarr，非点查询插值',
  },
  weatherForecast: {
    provider: 'Open-Meteo Forecast API',
    dataset: 'ECMWF IFS 0.25° / GFS 0.25° (best_match seamless)',
    resolution: '0.25° · 15 min – 1 h',
    url: 'https://open-meteo.com/en/docs',
    license: 'CC BY 4.0',
    note: '由 Open-Meteo 自动选择同化质量最高的全球数值预报模式',
  },
  weatherArchive: {
    provider: 'Open-Meteo Historical Weather Archive',
    dataset: 'ECMWF ERA5 / ERA5-Land 再分析',
    resolution: '0.25° · 1 h',
    url: 'https://open-meteo.com/en/docs/historical-weather-api',
    license: 'CC BY 4.0',
    note: 'ERA5 再分析融合卫星与地面观测，优于短期预报回溯',
  },
  marine: {
    provider: 'Open-Meteo Marine API',
    dataset: 'Copernicus Marine / MeteoFrance MFWAM / NOAA WAVEWATCH III',
    resolution: '0.08° – 0.25° · 15 min – 1 h',
    url: 'https://open-meteo.com/en/docs/marine-weather-api',
    license: 'CC BY 4.0',
    note: '海陆掩膜使用 cell_selection=sea，避免陆地格点污染',
  },
  air: {
    provider: 'Open-Meteo Air Quality API',
    dataset: 'Copernicus CAMS Global (cams_global)',
    resolution: '~0.4° · 1 h',
    url: 'https://open-meteo.com/en/docs/air-quality-api',
    license: 'CC BY 4.0',
  },
  aurora: {
    provider: 'NOAA SWPC',
    dataset: 'OVATION Aurora 实时极光概率预报',
    resolution: '1° × 1° · 30–45 min 预报',
    url: 'https://services.swpc.noaa.gov/products/aurora-30-minute-forecast.json',
    license: 'NOAA / US Government Open Data',
  },
  firesFirms: {
    provider: 'NASA FIRMS',
    dataset: 'VIIRS 375 m / MODIS 活跃火点（卫星热异常）',
    resolution: '375 m 火点观测 · 近 24 h',
    url: 'https://firms.modaps.eosdis.nasa.gov/api/',
    license: 'NASA Earthdata Open Data',
    note: '需配置 VITE_NASA_FIRMS_MAP_KEY，可检出远小于 EONET 阈值的火点',
  },
  firesEonet: {
    provider: 'NASA EONET v3',
    dataset: 'Wildfires 开放事件（仅收录较大灾害事件）',
    resolution: '事件级观测',
    url: 'https://eonet.gsfc.nasa.gov/docs/v3',
    license: 'NASA Earthdata Open Data',
    note: '未配置 NASA FIRMS MAP_KEY 时的实测事件回退源，不代表全部火点',
  },
  nsmc: {
    provider: '国家卫星气象中心 NSMC / CMA',
    dataset: '风云四号 B 星 AGRI 真彩色全圆盘 / 中国区卫星云图',
    resolution: '1 km · 15 min 逐帧观测',
    url: 'https://data.nsmc.org.cn/DataPortal/cn/home/index.html',
    license: '中国气象局公开云图服务，使用时请遵守 CMA 数据使用规定',
    note: '通过 img.nsmc.org.cn 官方 XML 清单读取逐帧观测时间与图像，不做重投影或替代填充',
  },
  basemap: {
    provider: 'Natural Earth / world-atlas',
    dataset: '110 m & 50 m 陆地与国界矢量',
    resolution: '1:110 m / 1:50 m',
    url: 'https://www.naturalearthdata.com/',
    license: 'Public Domain',
  },
} satisfies Record<string, DataProvenance>;

export function provenanceFor(kind: 'weather' | 'marine' | 'air', historical: boolean): DataProvenance {
  if (kind === 'weather') return historical ? DATA_SOURCES.weatherArchive : DATA_SOURCES.weatherForecast;
  if (kind === 'marine') return DATA_SOURCES.marine;
  return DATA_SOURCES.air;
}
