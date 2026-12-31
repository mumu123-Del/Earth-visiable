import { wrapLon } from "@/lib/model";

const RAD = Math.PI / 180;

/** 球面正射投影与平面等经纬投影，与着色器中的公式保持一致 */
export class View {
  mode: "globe" | "flat" = "globe";
  lon = 95;
  lat = 24;
  zoom = 1;
  w = 1;
  h = 1;

  get cx() {
    return this.w / 2;
  }
  get cy() {
    return this.h / 2;
  }
  /** 球半径 (px) */
  get radius() {
    return Math.min(this.w, this.h) * 0.465 * this.zoom;
  }
  /** 平面模式下每度的像素数 */
  get scale() {
    return Math.max(this.w / 360, this.h / 180) * this.zoom;
  }
  get pxPerDeg() {
    return this.mode === "globe" ? this.radius * RAD : this.scale;
  }

  clamp() {
    this.zoom = Math.min(14, Math.max(this.mode === "globe" ? 0.8 : 1, this.zoom));
    this.lon = wrapLon(this.lon);
    const max = this.mode === "globe" ? 90 : Math.max(0, 90 - this.h / 2 / this.scale);
    this.lat = Math.min(max, Math.max(-max, this.lat));
  }

  /** 返回是否可见；坐标写入 out。平面模式下 lon 不做环绕 */
  project(lon: number, lat: number, out: { x: number; y: number }): boolean {
    if (this.mode === "flat") {
      out.x = this.cx + (lon - this.lon) * this.scale;
      out.y = this.cy - (lat - this.lat) * this.scale;
      return true;
    }
    const l = (lon - this.lon) * RAD;
    const p = lat * RAD;
    const p0 = this.lat * RAD;
    const cp = Math.cos(p);
    const cl = Math.cos(l);
    const R = this.radius;
    out.x = this.cx + R * cp * Math.sin(l);
    out.y = this.cy - R * (Math.cos(p0) * Math.sin(p) - Math.sin(p0) * cp * cl);
    return Math.sin(p0) * Math.sin(p) + Math.cos(p0) * cp * cl > 0;
  }

  unproject(px: number, py: number): { lat: number; lon: number } | null {
    if (this.mode === "flat") {
      const lat = this.lat - (py - this.cy) / this.scale;
      if (Math.abs(lat) > 90) return null;
      return { lat, lon: wrapLon(this.lon + (px - this.cx) / this.scale) };
    }
    const x = (px - this.cx) / this.radius;
    const y = -(py - this.cy) / this.radius;
    const r2 = x * x + y * y;
    if (r2 >= 1) return null;
    const z = Math.sqrt(1 - r2);
    const p0 = this.lat * RAD;
    return {
      lat: Math.asin(z * Math.sin(p0) + y * Math.cos(p0)) / RAD,
      lon: wrapLon(this.lon + Math.atan2(x, z * Math.cos(p0) - y * Math.sin(p0)) / RAD),
    };
  }
}
