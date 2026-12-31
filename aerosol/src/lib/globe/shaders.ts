import { NS, NX, NY } from "@/lib/model";
import { HISTORY } from "./particles";

const VIEW = `
uniform vec2 uSize;      // CSS 像素
uniform vec2 uCenter;
uniform float uScale;    // 球半径 px 或 px/度
uniform bool uFlat;
uniform vec2 uOrigin;    // 视野中心 lon, lat (度)
const float RAD = 0.017453292519943295;
vec3 projectPx(vec2 ll) {
  if (uFlat) return vec3(uCenter.x + (ll.x - uOrigin.x) * uScale, uCenter.y - (ll.y - uOrigin.y) * uScale, 1.0);
  float l = (ll.x - uOrigin.x) * RAD, p = ll.y * RAD, p0 = uOrigin.y * RAD;
  float cp = cos(p), cl = cos(l);
  return vec3(uCenter.x + uScale * cp * sin(l),
              uCenter.y - uScale * (cos(p0) * sin(p) - sin(p0) * cp * cl),
              sin(p0) * sin(p) + cos(p0) * cp * cl);
}
vec4 toClip(vec2 px) { return vec4(px.x / uSize.x * 2.0 - 1.0, 1.0 - px.y / uSize.y * 2.0, 0.0, 1.0); }
`;

const HEAD = `#version 300 es
precision highp float;
precision highp int;
precision highp sampler2DArray;
precision highp sampler2D;
`;

export const RASTER_VS = `${HEAD}
void main() {
  vec2 p = vec2((gl_VertexID << 1) & 2, gl_VertexID & 2);
  gl_Position = vec4(p * 2.0 - 1.0, 0.0, 1.0);
}`;

export const RASTER_FS = `${HEAD}${VIEW}
uniform float uDpr;
uniform sampler2DArray uA;
uniform sampler2DArray uB;
uniform sampler2D uLand;
uniform float uMix;
uniform float uLandLod;
uniform float uStrength;
uniform vec2 uRange;            // 最小值, ln(max/min)
uniform float uRef[${NS}];
uniform float uOn[${NS}];
uniform vec3 uPigment[${NS}];   // -ln(颜色)：每单位密度的吸收
out vec4 color;
const vec3 PAGE = vec3(0.949, 0.957, 0.957);
const vec3 OCEAN = vec3(0.878, 0.910, 0.918);
const vec3 LAND = vec3(0.973, 0.973, 0.953);
void main() {
  vec2 px = vec2(gl_FragCoord.x, uSize.y * uDpr - gl_FragCoord.y) / uDpr;
  float lon, lat, edge = 1.0, rim = 0.0;
  if (uFlat) {
    lon = uOrigin.x + (px.x - uCenter.x) / uScale;
    lat = uOrigin.y - (px.y - uCenter.y) / uScale;
    if (abs(lat) > 90.0) { color = vec4(PAGE, 1.0); return; }
  } else {
    vec2 q = vec2(px.x - uCenter.x, uCenter.y - px.y) / uScale;
    float r = length(q);
    float d = (1.0 - r) * uScale * uDpr;
    if (d < -1.0) { color = vec4(PAGE, 1.0); return; }
    edge = clamp(d + 0.5, 0.0, 1.0);
    rim = 1.0 - smoothstep(0.0, 1.6, abs(d - 0.6));
    if (r > 0.99999) q *= 0.99999 / r;
    float z = sqrt(max(0.0, 1.0 - dot(q, q))), p0 = uOrigin.y * RAD;
    lat = asin(clamp(z * sin(p0) + q.y * cos(p0), -1.0, 1.0)) / RAD;
    lon = uOrigin.x + atan(q.x, z * cos(p0) - q.y * sin(p0)) / RAD;
  }
  vec2 g = vec2(lon, lat) / 30.0;
  vec2 gw = max(fwidth(g), vec2(1e-6));
  vec2 gl = abs(fract(g - 0.5) - 0.5) / gw;
  float grid = 1.0 - clamp(min(gl.x, gl.y), 0.0, 1.0);

  float land = textureLod(uLand, vec2((lon + 180.0) / 360.0, (90.0 - lat) / 180.0), uLandLod).r;
  vec3 base = mix(OCEAN, LAND, land);
  base *= 1.0 - 0.07 * grid;

  vec3 absorb = vec3(0.0);
  float load = 0.0;
  if (uStrength > 0.0) {
    vec2 uv = vec2((lon + 180.0) / 360.0 + 0.5 / ${NX}.0, ((lat + 90.0) * 2.0 + 0.5) / ${NY}.0);
    for (int k = 0; k < ${NS}; k++) {
      if (uOn[k] < 0.5) continue;
      float q = mix(textureLod(uA, vec3(uv, float(k)), 0.0).r, textureLod(uB, vec3(uv, float(k)), 0.0).r, uMix) * 255.0;
      if (q < 0.5) continue;
      float m = uRange.x * exp((q - 1.0) / 254.0 * uRange.y);
      float d = pow(m / uRef[k], 0.8);
      load += d;
      absorb += uPigment[k] * d;
    }
  }
  // 总量越高越饱和，避免高浓度区压成一片黑、盖住粒子
  vec3 c = base * exp(-absorb * uStrength / (1.0 + 0.55 * load));
  c = mix(c, vec3(0.30, 0.36, 0.39), rim * 0.45);
  color = vec4(mix(PAGE, c, edge), 1.0);
}`;

export const COAST_VS = `${HEAD}${VIEW}
layout(location = 0) in vec2 aLonLat;
uniform float uShift;
out float vZ;
void main() {
  vec3 p = projectPx(aLonLat + vec2(uShift, 0.0));
  vZ = p.z;
  gl_Position = toClip(p.xy);
}`;
export const COAST_FS = `${HEAD}
in float vZ;
out vec4 color;
void main() {
  if (vZ < 0.0) discard;
  color = vec4(0.27, 0.33, 0.36, 0.62 * smoothstep(0.0, 0.12, vZ));
}`;

/** 每个粒子一条带状三角形，顶点位置从历史纹理读取 */
export const TRAIL_VS = `${HEAD}${VIEW}
layout(location = 0) in vec3 aInfo; // age, fade, species
uniform sampler2D uHistory;
uniform int uTexW;
uniform int uRows;       // 每个历史槽占用的行数
uniform int uHeadSlot;
uniform float uWidth;
uniform float uAlpha;
uniform vec3 uColor[${NS}];
out vec4 vColor;
out float vSide;
vec2 at(int s) {
  int slot = (uHeadSlot - s + ${HISTORY * 2}) % ${HISTORY};
  return texelFetch(uHistory, ivec2(gl_InstanceID % uTexW, slot * uRows + gl_InstanceID / uTexW), 0).rg;
}
void main() {
  int s = gl_VertexID >> 1;
  int age = int(aInfo.x);
  int k = int(aInfo.z);
  if (k >= ${NS} || aInfo.y <= 0.0) { gl_Position = vec4(2.0, 2.0, 2.0, 1.0); return; }
  int a = min(s, age);
  vec2 here = at(a);
  vec2 ahead = at(max(a - 1, 0));
  vec2 behind = at(min(a + 1, age));
  if (uFlat) {
    float wrap = round((at(0).x - uOrigin.x) / 360.0) * 360.0;
    here.x -= wrap; ahead.x -= wrap; behind.x -= wrap;
  }
  vec3 p = projectPx(here);
  vec2 dir = projectPx(ahead).xy - projectPx(behind).xy;
  float len = length(dir);
  dir = len > 1e-4 ? dir / len : vec2(1.0, 0.0);
  float t = 1.0 - float(s) / ${HISTORY - 1}.0;
  float side = (gl_VertexID & 1) == 0 ? -1.0 : 1.0;
  float w = uWidth * mix(0.35, 1.0, t);
  vec2 off = vec2(-dir.y, dir.x) * side * (w * 0.5 + 0.5);
  // 头部略向前伸，静止粒子也能看到一个点
  if (s == 0) off += dir * (w * 0.5);
  if (s == 1 && len < uWidth) off -= dir * (w * 0.5);
  gl_Position = toClip(p.xy + off);
  float vis = uFlat ? 1.0 : smoothstep(0.0, 0.16, p.z);
  vColor = vec4(uColor[k], uAlpha * aInfo.y * vis * pow(t, 1.25));
  vSide = side * (w * 0.5 + 0.5);
}`;
export const TRAIL_FS = `${HEAD}
in vec4 vColor;
in float vSide;
uniform float uWidth;
out vec4 color;
void main() {
  float a = vColor.a * clamp(uWidth * 0.5 + 0.5 - abs(vSide), 0.0, 1.0);
  color = vec4(vColor.rgb, a);
}`;
