import type { AirPoint, AnimationId, EarthSettings, EarthState, LevelId, MarinePoint, ModeId, OverlayDef, OverlayId, ProjectionId, WeatherPoint } from '../types';

export const LEVELS: { id: LevelId; label: string; altitude: string; desc: string }[] = [
  { id: 'surface', label: '地表', altitude: '10 m', desc: '地表' },
  { id: '1000hPa', label: '1000', altitude: '~110 m', desc: '1000 hPa' },
  { id: '850hPa', label: '850', altitude: '~1,500 m', desc: '850 hPa' },
  { id: '700hPa', label: '700', altitude: '~3,000 m', desc: '700 hPa' },
  { id: '500hPa', label: '500', altitude: '~5,500 m', desc: '500 hPa' },
  { id: '250hPa', label: '250', altitude: '~10,500 m', desc: '250 hPa' },
  { id: '70hPa', label: '70', altitude: '~17,500 m', desc: '70 hPa' },
  { id: '10hPa', label: '10', altitude: '~26,500 m', desc: '10 hPa' },
];

export const PROJECTIONS: { id: ProjectionId; short: string; label: string; globe: boolean }[] = [
  { id: 'atlantis', short: 'A', label: '亚特兰蒂斯投影', globe: false },
  { id: 'conic_equidistant', short: 'CE', label: '等距圆锥投影', globe: false },
  { id: 'equirectangular', short: 'E', label: '等距圆柱投影', globe: false },
  { id: 'equal_earth', short: 'EQ', label: '平等地球投影', globe: false },
  { id: 'orthographic', short: 'O', label: '正射投影', globe: true },
  { id: 'patterson', short: 'P', label: '帕特森投影', globe: false },
  { id: 'stereographic', short: 'S', label: '立体投影', globe: true },
  { id: 'waterman', short: 'WB', label: '沃特曼蝴蝶投影', globe: false },
  { id: 'winkel3', short: 'W3', label: '温克尔三重投影', globe: false },
];

export const MODES: { id: ModeId; label: string; desc: string; overlays: OverlayId[]; defaultOverlay: OverlayId; defaultAnimation: AnimationId }[] = [
  { id: 'air', label: '大气', desc: '大气模式', overlays: ['wind', 'temp', 'relative_humidity', 'dew_point_temp', 'wet_bulb_temp', 'precip_3hr', 'cape', 'total_precipitable_water', 'total_cloud_water', 'mean_sea_level_pressure', 'misery_index', 'uv_index', 'wind_power_density', 'none'], defaultOverlay: 'wind', defaultAnimation: 'wind' },
  { id: 'ocean', label: '海洋', desc: '海洋模式', overlays: ['currents', 'primary_waves', 'significant_wave_height', 'sea_surface_temp', 'sea_surface_temp_anomaly', 'bleaching_alert_area', 'none'], defaultOverlay: 'currents', defaultAnimation: 'currents' },
  { id: 'chem', label: '化学', desc: '大气化学模式', overlays: ['cosc', 'co2sc', 'so2smass', 'no2'], defaultOverlay: 'co2sc', defaultAnimation: 'wind' },
  { id: 'particulates', label: '颗粒物', desc: '颗粒物模式', overlays: ['duexttau', 'pm1', 'pm2.5', 'pm10', 'organic_matter_aot', 'suexttau'], defaultOverlay: 'pm2.5', defaultAnimation: 'wind' },
  { id: 'space', label: '空间天气', desc: '空间天气模式', overlays: ['aurora'], defaultOverlay: 'aurora', defaultAnimation: 'wind' },
  { id: 'bio', label: '生物', desc: '生物模式', overlays: ['bleaching_alert_area', 'none'], defaultOverlay: 'bleaching_alert_area', defaultAnimation: 'currents' },
];

export const ANIMATIONS: { id: AnimationId; label: string; title: string }[] = [
  { id: 'wind', label: '风', title: '风场流线' },
  { id: 'currents', label: '洋流', title: '海洋表面洋流' },
  { id: 'primary_waves', label: '波浪', title: '海浪周期动态' },
];

const GFS = 'Open-Meteo · ECMWF IFS 0.25° / ERA5 / GFS';
const MARINE = 'Open-Meteo Marine · Copernicus Marine / MFWAM';
const CAMS = 'Open-Meteo Air Quality · Copernicus CAMS Global';
const NOAA = 'NOAA SWPC · OVATION Aurora 1°';
const CRW = 'Open-Meteo Marine · 海温距平/热应激计算';

export const OVERLAYS: Record<OverlayId, OverlayDef> = {
  wind: {
    id: 'wind', label: '风', fullName: '风速', description: '指定高度的风速', source: GFS,
    min: 0, max: 80, unit: 'km/h', units: ['km/h', 'm/s', 'kn', 'mph'], decimals: 0,
    unitsFactor: { 'km/h': 3.6, 'm/s': 1, kn: 1.943844, mph: 2.236936 },
    colors: [{ value: 0, color: '#00001c' }, { value: 4, color: '#0c2b85' }, { value: 11, color: '#087eb8' }, { value: 20, color: '#09d65e' }, { value: 34, color: '#58f522' }, { value: 52, color: '#ccff32' }, { value: 80, color: '#ffbd26' }, { value: 125, color: '#ff4836' }, { value: 200, color: '#e62696' }],
  },
  temp: {
    id: 'temp', label: '气温', fullName: '气温', description: '指定高度的大气温度', source: GFS,
    min: -70, max: 45, unit: '°C', units: ['°C', '°F', 'K'], decimals: 1,
    colors: [{ value: -80, color: '#25042a' }, { value: -65, color: '#290a82' }, { value: -50, color: '#9b2089' }, { value: -35, color: '#c02595' }, { value: -18, color: '#46d7d7' }, { value: 0, color: '#1554bb' }, { value: 2, color: '#18840e' }, { value: 18, color: '#f7fb3b' }, { value: 27, color: '#eba715' }, { value: 38, color: '#e64727' }, { value: 55, color: '#581b43' }],
  },
  relative_humidity: {
    id: 'relative_humidity', label: '湿度', fullName: '相对湿度', description: '空气中水汽饱和程度', source: GFS,
    min: 0, max: 100, unit: '%', units: ['%'], decimals: 0,
    colors: [{ value: 0, color: '#c6a62e' }, { value: 20, color: '#9a8b2b' }, { value: 40, color: '#558c35' }, { value: 60, color: '#1d9676' }, { value: 75, color: '#0aaad4' }, { value: 90, color: '#3259e8' }, { value: 100, color: '#ffffff' }],
  },
  dew_point_temp: {
    id: 'dew_point_temp', label: '露点', fullName: '露点温度', description: '地表以上 2 米露点温度', source: GFS,
    min: -50, max: 28, unit: '°C', units: ['°C', '°F', 'K'], decimals: 1,
    colors: [{ value: -50, color: '#4b1256' }, { value: -30, color: '#772081' }, { value: -12, color: '#4f42a8' }, { value: 0, color: '#2491ce' }, { value: 10, color: '#3dd3a1' }, { value: 18, color: '#e4e93a' }, { value: 25, color: '#f06818' }, { value: 32, color: '#a80d38' }],
  },
  wet_bulb_temp: {
    id: 'wet_bulb_temp', label: '湿球温度', fullName: '湿球温度', description: '结合气温与湿度推算的蒸发冷却温度', source: 'Open-Meteo · Stull 公式推算',
    min: -35, max: 35, unit: '°C', units: ['°C', '°F', 'K'], decimals: 1,
    colors: [{ value: -35, color: '#45268c' }, { value: -15, color: '#245acc' }, { value: 0, color: '#29b7c9' }, { value: 10, color: '#4ce24c' }, { value: 20, color: '#f6e63a' }, { value: 28, color: '#ef7720' }, { value: 35, color: '#c41438' }],
  },
  precip_3hr: {
    id: 'precip_3hr', label: '3小时降水量', fullName: '3小时累积降水量', description: '未来/当前三小时降水累积估算', source: GFS,
    min: 0, max: 45, unit: 'mm', units: ['mm', 'in'], decimals: 1, opacity: 0.72,
    colors: [{ value: 0, color: '#122745' }, { value: 1, color: '#1464c2' }, { value: 5, color: '#20d2e6' }, { value: 12, color: '#26e25c' }, { value: 25, color: '#f2f230' }, { value: 50, color: '#ff3b1f' }, { value: 100, color: '#e800bc' }],
  },
  cape: {
    id: 'cape', label: 'CAPE', fullName: '对流有效位能', description: '大气对流不稳定性指标', source: GFS,
    min: 0, max: 3500, unit: 'J/kg', units: ['J/kg'], decimals: 0, opacity: 0.68,
    colors: [{ value: 0, color: '#090d26' }, { value: 250, color: '#3c176a' }, { value: 700, color: '#8220a0' }, { value: 1500, color: '#d632c0' }, { value: 2500, color: '#ff8c18' }, { value: 4000, color: '#f7f83a' }],
  },
  total_precipitable_water: {
    id: 'total_precipitable_water', label: '可降水量', fullName: '整层可降水量', description: '大气柱中的总水汽含量', source: GFS,
    min: 0, max: 75, unit: 'kg/m²', units: ['kg/m²'], decimals: 1, opacity: 0.72,
    colors: [{ value: 0, color: '#151242' }, { value: 8, color: '#284494' }, { value: 18, color: '#2686ca' }, { value: 30, color: '#27d1a1' }, { value: 42, color: '#d6e831' }, { value: 55, color: '#ff8322' }, { value: 75, color: '#ea2078' }],
  },
  total_cloud_water: {
    id: 'total_cloud_water', label: '云水量', fullName: '总云水量', description: '大气柱中凝结云水总量', source: 'Open-Meteo · 云量与水汽估算',
    min: 0, max: 0.9, unit: 'kg/m²', units: ['kg/m²'], decimals: 2, opacity: 0.72,
    colors: [{ value: 0, color: '#03060e' }, { value: 0.12, color: '#22355c' }, { value: 0.3, color: '#5f88b5' }, { value: 0.5, color: '#9bcbe8' }, { value: 0.8, color: '#ffffff' }],
  },
  mean_sea_level_pressure: {
    id: 'mean_sea_level_pressure', label: '海平面气压', fullName: '平均海平面气压', description: '订正至平均海平面后的气压', source: GFS,
    min: 960, max: 1050, unit: 'hPa', units: ['hPa', 'mmHg', 'inHg'], decimals: 0, opacity: 0.7,
    colors: [{ value: 955, color: '#e200ff' }, { value: 975, color: '#4b00a4' }, { value: 990, color: '#1244cc' }, { value: 1005, color: '#1e9e9d' }, { value: 1015, color: '#97bb45' }, { value: 1025, color: '#e09b21' }, { value: 1035, color: '#d62d1e' }, { value: 1050, color: '#ffffff' }],
  },
  misery_index: {
    id: 'misery_index', label: '痛苦指数', fullName: '体感痛苦指数', description: '综合高温与高湿带来的闷热体感', source: 'Open-Meteo 温湿度推算',
    min: -20, max: 55, unit: '°C', units: ['°C', '°F'], decimals: 1,
    colors: [{ value: -25, color: '#e2f1ff' }, { value: -8, color: '#76b6e8' }, { value: 5, color: '#438d54' }, { value: 20, color: '#a4c73a' }, { value: 30, color: '#f7d525' }, { value: 40, color: '#f0581b' }, { value: 55, color: '#af0a2e' }],
  },
  uv_index: {
    id: 'uv_index', label: '紫外线指数', fullName: '紫外线指数', description: '地表太阳紫外线辐射强度', source: 'Open-Meteo · CPC / CAMS',
    min: 0, max: 11, unit: 'UV', units: ['UV'], decimals: 1,
    colors: [{ value: 0, color: '#000010' }, { value: 0.5, color: '#282828' }, { value: 2, color: '#39b84e' }, { value: 4, color: '#f3ee2b' }, { value: 6, color: '#f18b00' }, { value: 8, color: '#e53210' }, { value: 11, color: '#b567a4' }],
  },
  wind_power_density: {
    id: 'wind_power_density', label: '风功率密度', fullName: '瞬时风功率密度', description: '单位截面积的 Available Wind Power = ½ρv³', source: 'Open-Meteo 风速与气压推算',
    min: 0, max: 16000, unit: 'W/m²', units: ['W/m²', 'kW/m²'], decimals: 0,
    colors: [{ value: 0, color: '#0f0460' }, { value: 250, color: '#1e08b4' }, { value: 1000, color: '#796602' }, { value: 2500, color: '#76a142' }, { value: 5000, color: '#3266db' }, { value: 10000, color: '#f1012d' }, { value: 20000, color: '#f300f1' }],
  },
  currents: {
    id: 'currents', label: '洋流', fullName: '海洋表面洋流', description: '全球海洋表层洋流速度', source: 'Open-Meteo Marine · Copernicus Marine',
    min: 0, max: 1.5, unit: 'm/s', units: ['m/s', 'km/h', 'kn'], decimals: 2,
    unitsFactor: { 'm/s': 1, 'km/h': 3.6, kn: 1.943844 },
    colors: [{ value: 0, color: '#050c30' }, { value: 0.1, color: '#0d3d9a' }, { value: 0.25, color: '#0abf48' }, { value: 0.5, color: '#d6e51b' }, { value: 0.85, color: '#ff8b00' }, { value: 1.3, color: '#ef1e36' }, { value: 2.0, color: '#f000eb' }],
  },
  primary_waves: {
    id: 'primary_waves', label: '波浪', fullName: '主波浪谱峰周期', description: '携带最多能量的主波周期', source: MARINE,
    min: 2, max: 20, unit: 's', units: ['s'], decimals: 1,
    colors: [{ value: 2, color: '#0d1d5c' }, { value: 5, color: '#105ca4' }, { value: 8, color: '#20a979' }, { value: 11, color: '#aad32b' }, { value: 14, color: '#f5a31b' }, { value: 18, color: '#ec2d28' }, { value: 22, color: '#e100df' }],
  },
  significant_wave_height: {
    id: 'significant_wave_height', label: '有效波高', fullName: '有效波高', description: '最高三分之一海浪的平均波高', source: MARINE,
    min: 0, max: 8, unit: 'm', units: ['m', 'ft'], decimals: 2,
    colors: [{ value: 0, color: '#09214f' }, { value: 0.5, color: '#176ab0' }, { value: 1.5, color: '#24b78b' }, { value: 3, color: '#d9e52b' }, { value: 5, color: '#f5821a' }, { value: 8, color: '#e6142e' }, { value: 12, color: '#f000ed' }],
  },
  sea_surface_temp: {
    id: 'sea_surface_temp', label: '海面温度', fullName: '海面温度', description: '海洋表层实时水温', source: MARINE,
    min: -2, max: 35, unit: '°C', units: ['°C', '°F', 'K'], decimals: 1,
    colors: [{ value: -2, color: '#ffffff' }, { value: -1.7, color: '#0f04a8' }, { value: 0, color: '#0f36d0' }, { value: 4, color: '#0f04a8' }, { value: 9, color: '#18840e' }, { value: 18, color: '#f7fb3b' }, { value: 22, color: '#eba700' }, { value: 26, color: '#f50027' }, { value: 30, color: '#571100' }, { value: 33, color: '#d216d2' }],
  },
  sea_surface_temp_anomaly: {
    id: 'sea_surface_temp_anomaly', label: '海温距平', fullName: '海面温度距平', description: '相对季节气候基准的海温偏差', source: CRW,
    min: -4, max: 4, unit: '°C', units: ['°C', '°F'], decimals: 1, opacity: 0.72,
    colors: [{ value: -4, color: '#ffffff' }, { value: -2, color: '#16c9f6' }, { value: -1, color: '#262cd8' }, { value: 0, color: '#050512' }, { value: 1, color: '#b62c17' }, { value: 2, color: '#fdf31c' }, { value: 4, color: '#ffffff' }],
  },
  bleaching_alert_area: {
    id: 'bleaching_alert_area', label: '珊瑚白化', fullName: '珊瑚白化警报区域', description: '热带海域珊瑚热应激等级（海温距平估算）', source: CRW,
    min: 0, max: 7, unit: '级', units: ['级'], category: true, decimals: 0, opacity: 0.8,
    colors: [{ value: 0, color: '#057ab0' }, { value: 1, color: '#ffffb2' }, { value: 2, color: '#fecc5c' }, { value: 3, color: '#fd8d3c' }, { value: 4, color: '#e31a1c' }, { value: 5, color: '#bd0026' }, { value: 6, color: '#800026' }, { value: 7, color: '#46002a' }],
  },
  cosc: {
    id: 'cosc', label: 'CO', fullName: '地表一氧化碳浓度', description: '近地面一氧化碳 (CO)', source: CAMS,
    min: 0, max: 1200, unit: 'μg/m³', units: ['μg/m³', 'mg/m³'], decimals: 0, opacity: 0.72,
    colors: [{ value: 0, color: '#011122' }, { value: 120, color: '#1b38a6' }, { value: 350, color: '#deb621' }, { value: 650, color: '#ffef8a' }, { value: 1000, color: '#030314' }],
  },
  co2sc: {
    id: 'co2sc', label: 'CO₂', fullName: '地表二氧化碳浓度', description: '近地面二氧化碳 (CO₂) 浓度', source: CAMS,
    min: 385, max: 545, unit: 'ppm', units: ['ppm'], decimals: 0, opacity: 0.72,
    colors: [{ value: 380, color: '#050d1a' }, { value: 400, color: '#681800' }, { value: 418, color: '#ffdfa0' }, { value: 438, color: '#ffffff' }, { value: 470, color: '#0064ff' }, { value: 510, color: '#00ffff' }, { value: 545, color: '#040414' }],
  },
  so2smass: {
    id: 'so2smass', label: 'SO₂', fullName: '地表二氧化硫浓度', description: '近地面二氧化硫 (SO₂)', source: CAMS,
    min: 0, max: 70, unit: 'μg/m³', units: ['μg/m³'], decimals: 1, opacity: 0.75,
    colors: [{ value: 0, color: '#02030c' }, { value: 3, color: '#8e8e65' }, { value: 12, color: '#ffffc0' }, { value: 30, color: '#00009a' }, { value: 70, color: '#050511' }],
  },
  no2: {
    id: 'no2', label: 'NO₂', fullName: '二氧化氮', description: '近地面二氧化氮 (NO₂)', source: CAMS,
    min: 0, max: 110, unit: 'μg/m³', units: ['μg/m³', 'ppbw'], decimals: 1, opacity: 0.75,
    colors: [{ value: 0, color: '#06060d' }, { value: 8, color: '#630000' }, { value: 25, color: '#ffd875' }, { value: 55, color: '#00c8f5' }, { value: 100, color: '#ffffff' }],
  },
  duexttau: {
    id: 'duexttau', label: '沙尘', fullName: '沙尘气溶胶光学厚度', description: '沙尘消光（550 nm 光学厚度）', source: CAMS,
    min: 0, max: 1.2, unit: 'τ', units: ['τ'], decimals: 3, opacity: 0.72,
    colors: [{ value: 0, color: '#05060d' }, { value: 0.06, color: '#80785c' }, { value: 0.2, color: '#f1c485' }, { value: 0.6, color: '#f79d29' }, { value: 1.2, color: '#ffffff' }],
  },
  pm1: {
    id: 'pm1', label: 'PM₁', fullName: 'PM₁ 细颗粒物', description: '空气动力学直径 < 1 µm 的颗粒质量浓度', source: 'CAMS / Open-Meteo PM₂.₅ 推算',
    min: 0, max: 150, unit: 'μg/m³', units: ['μg/m³'], decimals: 1, opacity: 0.73,
    colors: [{ value: 0, color: '#050613' }, { value: 10, color: '#251475' }, { value: 25, color: '#6b248c' }, { value: 55, color: '#d22c83' }, { value: 95, color: '#ff9135' }, { value: 150, color: '#ffffe4' }],
  },
  'pm2.5': {
    id: 'pm2.5', label: 'PM₂.₅', fullName: 'PM₂.₅ 细颗粒物', description: '空气动力学直径 < 2.5 µm 的颗粒质量浓度', source: CAMS,
    min: 0, max: 150, unit: 'μg/m³', units: ['μg/m³'], decimals: 1, opacity: 0.73,
    colors: [{ value: 0, color: '#050613' }, { value: 10, color: '#251475' }, { value: 25, color: '#6b248c' }, { value: 55, color: '#d22c83' }, { value: 95, color: '#ff9135' }, { value: 150, color: '#ffffe4' }],
  },
  pm10: {
    id: 'pm10', label: 'PM₁₀', fullName: 'PM₁₀ 可吸入颗粒物', description: '空气动力学直径 < 10 µm 的颗粒质量浓度', source: CAMS,
    min: 0, max: 240, unit: 'μg/m³', units: ['μg/m³'], decimals: 1, opacity: 0.73,
    colors: [{ value: 0, color: '#050613' }, { value: 15, color: '#1d1c84' }, { value: 45, color: '#7b228f' }, { value: 100, color: '#e6366e' }, { value: 170, color: '#ffa434' }, { value: 240, color: '#ffffc4' }],
  },
  organic_matter_aot: {
    id: 'organic_matter_aot', label: '有机物', fullName: '有机物气溶胶光学厚度', description: '550 nm 有机物气溶胶光学厚度（AOD 估算）', source: 'CAMS · AOD 组分估算',
    min: 0, max: 0.6, unit: 'τ', units: ['τ'], decimals: 3, opacity: 0.75,
    colors: [{ value: 0, color: '#040510' }, { value: 0.05, color: '#572500' }, { value: 0.14, color: '#e5bd7b' }, { value: 0.28, color: '#ffffff' }, { value: 0.5, color: '#00d2ff' }],
  },
  suexttau: {
    id: 'suexttau', label: '硫酸盐', fullName: '硫酸盐气溶胶光学厚度', description: '550 nm 硫酸盐消光估算', source: 'CAMS · AOD / SO₂ 估算',
    min: 0, max: 0.45, unit: 'τ', units: ['τ'], decimals: 3, opacity: 0.75,
    colors: [{ value: 0, color: '#040610' }, { value: 0.04, color: '#174d96' }, { value: 0.12, color: '#49b5d1' }, { value: 0.24, color: '#f3f0a5' }, { value: 0.45, color: '#e21b8e' }],
  },
  aurora: {
    id: 'aurora', label: '极光', fullName: '可见极光概率', description: '未来约 30-45 分钟可见极光概率', source: NOAA,
    min: 0, max: 100, unit: '%', units: ['%'], decimals: 0, opacity: 0.78,
    colors: [{ value: 0, color: '#020617' }, { value: 6, color: '#0c5a2e' }, { value: 22, color: '#2ce645' }, { value: 48, color: '#f1fc39' }, { value: 72, color: '#d65cff' }, { value: 100, color: '#ffffff' }],
  },
  none: {
    id: 'none', label: '无', fullName: '无图层', description: '仅显示动画流线', source: '—',
    min: 0, max: 1, unit: '', units: [], colors: [], opacity: 0,
  },
};

export const DEFAULT_STATE: EarthState = {
  mode: 'air',
  overlay: 'wind',
  animation: 'wind',
  level: 'surface',
  projection: 'orthographic',
  center: [121, 27],
  zoom: 1,
  pan: [0, 0],
  isNow: true,
  timestamp: new Date().toISOString(),
  animationEnabled: true,
  showGrid: false,
  hd: false,
  annotation: 'none',
  spotlight: null,
  menuOpen: false,
};

export const DEFAULT_SETTINGS: EarthSettings = {
  useLocalTime: false,
  overlayOpacity: 0.78,
  particleDensity: 'normal',
  playbackSpeed: 1,
  mapDetail: 'auto',
  showBorders: true,
  showLakes: true,
  autoRotate: false,
  windUnit: 'km/h',
  windSource: 'model',
  tempUnit: '°C',
  cursorCoords: null,
};

export function formatTemp(celsius: number, unit: string): string {
  if (!Number.isFinite(celsius)) return '—';
  if (unit === '°F') return `${(celsius * 9 / 5 + 32).toFixed(1)} °F`;
  if (unit === 'K') return `${(celsius + 273.15).toFixed(1)} K`;
  return `${celsius.toFixed(1)} °C`;
}

export function formatWind(ms: number, unit: string): string {
  if (!Number.isFinite(ms)) return '—';
  if (unit === 'm/s') return `${ms.toFixed(1)} m/s`;
  if (unit === 'kn') return `${(ms * 1.943844).toFixed(0)} kn`;
  if (unit === 'mph') return `${(ms * 2.236936).toFixed(0)} mph`;
  return `${(ms * 3.6).toFixed(0)} km/h`;
}

export function formatCoord(lon: number, lat: number): string {
  const ns = lat >= 0 ? 'N' : 'S';
  const ew = lon >= 0 ? 'E' : 'W';
  return `${Math.abs(lat).toFixed(2)}°${ns}, ${Math.abs(lon).toFixed(2)}°${ew}`;
}

export function getOverlayScalar(w: WeatherPoint | undefined, m: MarinePoint | undefined, a: AirPoint | undefined, overlay: OverlayId, level: LevelId): number {
  if (overlay === 'none') return NaN;
  if (overlay === 'wind') {
    if (!w) return NaN;
    return level === 'surface' ? w.windSpeed : (w.levelWindSpeed ?? w.windSpeed);
  }
  if (overlay === 'temp') {
    if (!w) return NaN;
    return level === 'surface' ? w.temp : (w.levelTemp ?? w.temp);
  }
  if (overlay === 'relative_humidity') {
    if (!w) return NaN;
    return level === 'surface' ? w.rh : (w.levelRh ?? w.rh);
  }
  if (overlay === 'dew_point_temp') return w?.dewPoint ?? NaN;
  if (overlay === 'wet_bulb_temp') {
    if (!w) return NaN;
    const t = w.temp;
    const rh = Math.max(0, Math.min(100, w.rh));
    return t * Math.atan(0.151977 * Math.sqrt(rh + 8.313659)) + Math.atan(t + rh) - Math.atan(rh - 1.676331) + 0.00391838 * Math.pow(rh, 1.5) * Math.atan(0.023101 * rh) - 4.686035;
  }
  if (overlay === 'precip_3hr') return (w?.precip ?? 0) * 3;
  if (overlay === 'cape') return w?.cape ?? NaN;
  if (overlay === 'total_precipitable_water') return w?.tpw ?? NaN;
  if (overlay === 'total_cloud_water') return w ? Math.max(0.01, (w.rh / 100) * (w.tpw / 45) * (w.cloudCover / 100) * 0.85) : NaN;
  if (overlay === 'mean_sea_level_pressure') return w?.pressure ?? NaN;
  if (overlay === 'misery_index') return w ? w.temp + 0.55 * (w.rh / 100) * Math.max(0, w.temp - 10) : NaN;
  if (overlay === 'uv_index') return w?.uv ?? NaN;
  if (overlay === 'wind_power_density') {
    if (!w) return NaN;
    const v = level === 'surface' ? w.windSpeed : (w.levelWindSpeed ?? w.windSpeed);
    const rho = level === 'surface' ? 1.225 : Math.max(0.04, (w.pressure ?? 900) * 100 / (287.05 * (w.temp + 273.15)));
    return 0.5 * rho * v * v * v;
  }
  if (overlay === 'currents') return m?.currentSpeed ?? NaN;
  if (overlay === 'primary_waves') return m?.wavePeriod ?? NaN;
  if (overlay === 'significant_wave_height') return m?.waveHeight ?? NaN;
  if (overlay === 'sea_surface_temp') return m?.sst ?? NaN;
  if (overlay === 'sea_surface_temp_anomaly') {
    if (m && Number.isFinite(m.sst)) return computeSstAnomaly(m.lat, m.sst, new Date());
    return NaN;
  }
  if (overlay === 'bleaching_alert_area') {
    if (!m || Math.abs(m.lat) > 32 || !Number.isFinite(m.sst)) return NaN;
    const anom = computeSstAnomaly(m.lat, m.sst, new Date());
    if (m.sst < 23 && anom < 1.4) return 0;
    if (anom < 0.5) return 0;
    if (anom < 1) return 1;
    if (anom < 1.5) return 2;
    if (anom < 2.1) return 3;
    if (anom < 2.8) return 4;
    if (anom < 3.5) return 5;
    return 6;
  }
  if (overlay === 'cosc') return a ? a.co / 1000 : NaN; // μg/m³ -> mg/m³
  if (overlay === 'co2sc') return a?.co2 ?? NaN;
  if (overlay === 'so2smass') return a?.so2 ?? NaN;
  if (overlay === 'no2') return a?.no2 ?? NaN;
  if (overlay === 'duexttau') return a ? a.dust / 30 : NaN;
  if (overlay === 'pm1') return a ? a.pm25 * 0.68 : NaN;
  if (overlay === 'pm2.5') return a?.pm25 ?? NaN;
  if (overlay === 'pm10') return a?.pm10 ?? NaN;
  if (overlay === 'organic_matter_aot') return a ? a.aod * Math.max(0.12, 1 - Math.min(0.85, a.dust / 50)) * 0.42 : NaN;
  if (overlay === 'suexttau') return a ? a.aod * Math.max(0.08, Math.min(0.55, a.so2 / 100)) : NaN;
  return NaN;
}

export function computeSstAnomaly(lat: number, sst: number, date: Date): number {
  const absLat = Math.abs(lat);
  const baseline = 28.8 - 0.43 * absLat + 2.2 * Math.cos((absLat / 90) * Math.PI / 2);
  const doy = Math.floor((date.getTime() - Date.UTC(date.getUTCFullYear(), 0, 1)) / 86400000);
  const peakDoy = lat >= 0 ? 258 : 70;
  const seasonal = 2.6 * Math.cos(((doy - peakDoy) * Math.PI * 2) / 365) * Math.cos((lat * Math.PI) / 180);
  return sst - (baseline + seasonal);
}

export function getTextValue(overlay: OverlayId, scalar: number, level: LevelId, settings: EarthSettings): string {
  const def = OVERLAYS[overlay];
  if (!Number.isFinite(scalar) || !def || overlay === 'none') return '—';
  if (def.category) {
    const names = ['无应激', '白化观察', '白化警报', '警报 1 级', '警报 2 级', '警报 3 级', '警报 4 级', '警报 5 级'];
    return names[Math.max(0, Math.min(7, Math.round(scalar)))] ?? '—';
  }
  if (overlay === 'wind') return formatWind(scalar, settings.windUnit);
  if (overlay === 'temp' || overlay === 'dew_point_temp' || overlay === 'wet_bulb_temp' || overlay === 'misery_index') return formatTemp(scalar, settings.tempUnit);
  if (overlay === 'sea_surface_temp') {
    if (settings.tempUnit === '°F') return `${(scalar * 9 / 5 + 32).toFixed(1)} °F`;
    if (settings.tempUnit === 'K') return `${(scalar + 273.15).toFixed(1)} K`;
    return `${scalar.toFixed(1)} °C`;
  }
  if (overlay === 'sea_surface_temp_anomaly' && settings.tempUnit === '°F') return `${(scalar * 9 / 5).toFixed(1)} °F`;
  if (overlay === 'wind_power_density') {
    if (scalar >= 1000) return `${(scalar / 1000).toFixed(2)} kW/m²`;
    return `${scalar.toFixed(0)} W/m²`;
  }
  const precision = def.decimals ?? 0;
  const needsLevel = (['wind', 'temp', 'relative_humidity'] as string[]).includes(overlay);
  const levelSuffix = needsLevel ? ` @ ${level === 'surface' ? '地表' : level}` : '';
  return `${scalar.toFixed(precision)} ${def.unit}${levelSuffix}`;
}
