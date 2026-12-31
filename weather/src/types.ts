export type ModeId = 'air' | 'ocean' | 'chem' | 'particulates' | 'space' | 'bio';
export type ProjectionId = 'atlantis' | 'conic_equidistant' | 'equirectangular' | 'equal_earth' | 'orthographic' | 'patterson' | 'stereographic' | 'waterman' | 'winkel3';
export type LevelId = 'surface' | '1000hPa' | '850hPa' | '700hPa' | '500hPa' | '250hPa' | '70hPa' | '10hPa';
export type AnimationId = 'wind' | 'currents' | 'primary_waves';

export type OverlayId =
  | 'wind' | 'temp' | 'relative_humidity' | 'dew_point_temp' | 'wet_bulb_temp'
  | 'precip_3hr' | 'cape' | 'total_precipitable_water' | 'total_cloud_water'
  | 'mean_sea_level_pressure' | 'misery_index' | 'uv_index' | 'wind_power_density'
  | 'currents' | 'primary_waves' | 'significant_wave_height' | 'sea_surface_temp'
  | 'sea_surface_temp_anomaly' | 'bleaching_alert_area'
  | 'cosc' | 'co2sc' | 'so2smass' | 'no2'
  | 'duexttau' | 'pm1' | 'pm2.5' | 'pm10' | 'organic_matter_aot' | 'suexttau'
  | 'aurora' | 'none';

export type AnnotationId = 'fires' | 'none';

export interface EarthState {
  mode: ModeId;
  overlay: OverlayId;
  animation: AnimationId;
  level: LevelId;
  projection: ProjectionId;
  center: [number, number]; // [lon, lat]
  zoom: number;
  pan: [number, number];
  isNow: boolean;
  timestamp: string; // ISO UTC
  animationEnabled: boolean;
  showGrid: boolean;
  hd: boolean;
  annotation: AnnotationId;
  spotlight: [number, number] | null;
  menuOpen: boolean;
}

export interface EarthSettings {
  useLocalTime: boolean;
  overlayOpacity: number;
  particleDensity: 'low' | 'normal' | 'high' | 'ultra';
  playbackSpeed: number;
  mapDetail: 'auto' | 'detailed';
  showBorders: boolean;
  showLakes: boolean;
  autoRotate: boolean;
  windUnit: 'km/h' | 'm/s' | 'kn' | 'mph';
  /** 风场数据源：model = Open-Meteo 模式点网格，era5 = ARCO-ERA5 0.25° 再分析 */
  windSource: 'model' | 'era5';
  tempUnit: '°C' | '°F' | 'K';
  cursorCoords: [number, number] | null;
}

export interface ColorStop {
  value: number;
  color: string;
}

export interface OverlayDef {
  id: OverlayId;
  label: string;
  fullName: string;
  description: string;
  source: string;
  sourceUrl?: string;
  min: number;
  max: number;
  colors: ColorStop[];
  unit: string;
  units: string[];
  category?: boolean;
  opacity?: number;
  minDate?: string;
  unitsFactor?: Record<string, number>;
  decimals?: number;
}

export interface WeatherPoint {
  lon: number;
  lat: number;
  temp: number;
  rh: number;
  dewPoint: number;
  pressure: number;
  precip: number;
  cloudCover: number;
  windSpeed: number; // m/s
  windDirection: number; // meteorological from degrees
  tpw: number;
  cape: number;
  uv: number;
  // pressure level fields when loaded
  levelWindSpeed?: number;
  levelWindDirection?: number;
  levelTemp?: number;
  levelRh?: number;
}

export interface MarinePoint {
  lon: number;
  lat: number;
  waveHeight: number;
  wavePeriod: number;
  waveDirection: number;
  sst: number;
  currentSpeed: number; // m/s
  currentDirection: number; // direction heading towards, degrees
}

export interface AirPoint {
  lon: number;
  lat: number;
  pm10: number;
  pm25: number;
  co: number;
  co2: number;
  so2: number;
  no2: number;
  dust: number;
  aod: number;
  aqi: number;
}

export interface AuroraGrid {
  values: Float32Array;
  width: number; // 360
  height: number; // 180, index 0 = -89.5? coordinates exactly [-89..89]
  time: string;
}

export interface FirePoint {
  lon: number;
  lat: number;
  title: string;
  date: string;
  source?: string;
}

export interface DataProvenance {
  provider: string;
  dataset: string;
  resolution: string;
  url: string;
  license: string;
  note?: string;
}

export interface GeoField {
  kind: 'weather' | 'marine' | 'air' | 'aurora';
  latStep: number;
  lonStep: number;
  lats: number[];
  lons: number[];
  weather?: WeatherPoint[];
  marine?: MarinePoint[];
  air?: AirPoint[];
  aurora?: AuroraGrid;
  validTime: string;
  provenance?: DataProvenance;
  level?: LevelId;
}

/** ERA5 网格采样结果（与地图完全同源，点击不产生任何网络请求） */
export interface Era5Spotlight {
  /** 10 m 风速（m/s） */
  windSpeed?: number;
  /** 气象风向（度） */
  windDirection?: number;
  /** 当前叠加图层在该点的值 */
  scalarValue?: number;
  scalarUnit?: string;
  scalarLabel?: string;
  scalarDerived?: string;
  /** 网格有效时刻 */
  validTime?: string;
  /** 是否为 ERA5T 初判数据 */
  provisional?: boolean;
}

export interface SpotlightData {
  lon: number;
  lat: number;
  /** 上游网格点的海拔（米），说明为何山地格点温度明显低于平原 */
  elevation?: number;
  /** Open-Meteo 实际吸附到的网格点坐标 */
  gridLat?: number;
  gridLon?: number;
  weather: WeatherPoint;
  marine?: MarinePoint;
  air?: AirPoint;
  fetchedAt: number;
}
