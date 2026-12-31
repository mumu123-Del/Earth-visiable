/// <reference types="vite/client" />

interface ImportMetaEnv {
  /** NASA FIRMS MAP_KEY；设置后火点图层升级为 VIIRS 375 m 卫星热异常数据 */
  readonly VITE_NASA_FIRMS_MAP_KEY?: string;
}

interface ImportMeta {
  readonly env: ImportMetaEnv;
}
