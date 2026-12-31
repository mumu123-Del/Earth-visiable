import { DATA_SOURCES } from './provenance';

export interface NsmcFrame {
  /** ISO UTC 观测时间 */
  time: string;
  /** 归一化后的 https 图片地址 */
  url: string;
}

export interface NsmcFeedDef {
  id: 'fy4b-disk' | 'fy4b-china' | 'fy4b-china-latest';
  label: string;
  description: string;
  resolution: string;
  xml?: string;
  directUrl?: string;
  /** 中国区 XML 中完整分辨率图受 CDN 限制，使用官方缩略图更稳定 */
  useThumb?: boolean;
}

export const NSMC_FEEDS: NsmcFeedDef[] = [
  {
    id: 'fy4b-disk',
    label: 'FY-4B 全圆盘真彩色',
    description: '风云四号 B 星 AGRI 全圆盘真彩色合成，东经 105° 静止轨道',
    resolution: '1 km · 15 min',
    xml: 'https://img.nsmc.org.cn/PORTAL/NSMC/XML/FY4B/FY4B_AGRI_IMG_DISK_GCLR_NOM.xml',
  },
  {
    id: 'fy4b-china',
    label: 'FY-4B 中国区真彩色',
    description: '风云四号 B 星中国区域真彩色云图（近 72 小时逐 15 分钟）',
    resolution: '中国区 · 15 min',
    xml: 'https://img.nsmc.org.cn/CLOUDIMAGE/FY4B/AGRI/GCLR/SEC/xml/FY4B-china-72h.xml',
    useThumb: true,
  },
  {
    id: 'fy4b-china-latest',
    label: 'FY-4B 中国区最新高清',
    description: '风云四号 B 星中国区域全分辨率真彩色云图',
    resolution: '中国区全分辨率',
    directUrl: 'https://img.nsmc.org.cn/CLOUDIMAGE/FY4B/AGRI/GCLR/FY4B_REGC_GCLR.JPG',
  },
];

/** 仅允许 NSMC 官方云图域名，拒绝外部 XML 注入任意图片地址 */
function normalizeUrl(raw: string, useThumb: boolean): string | null {
  const candidate = raw.startsWith('//') ? `https:${raw}` : raw.trim();
  let parsed: URL;
  try {
    parsed = new URL(candidate);
  } catch {
    return null;
  }
  if (parsed.protocol !== 'https:' || parsed.hostname !== 'img.nsmc.org.cn') return null;
  const url = useThumb && !parsed.pathname.endsWith('-thumb.JPG')
    ? `${parsed.origin}${parsed.pathname}-thumb.JPG`
    : parsed.toString();
  return url;
}

function parseXmlTime(raw: string): string | null {
  // 例："2026-12-31 14:30 (UTC)"
  const m = /^(\d{4})-(\d{2})-(\d{2})\s+(\d{2}):(\d{2})/.exec(raw.trim());
  if (!m) return null;
  const iso = `${m[1]}-${m[2]}-${m[3]}T${m[4]}:${m[5]}:00Z`;
  return Number.isFinite(Date.parse(iso)) ? iso : null;
}

export async function fetchNsmcFrames(feed: NsmcFeedDef, signal?: AbortSignal): Promise<NsmcFrame[]> {
  if (feed.directUrl) {
    const url = normalizeUrl(feed.directUrl, false);
    return url ? [{ time: '', url }] : [];
  }
  if (!feed.xml) return [];
  const res = await fetch(feed.xml, { signal, cache: 'no-store' });
  if (!res.ok) throw new Error(`NSMC 云图清单 HTTP ${res.status}`);
  const text = await res.text();
  const doc = new DOMParser().parseFromString(text, 'application/xml');
  if (doc.querySelector('parsererror')) throw new Error('NSMC 云图清单格式异常');
  const nodes = [...doc.querySelectorAll('image')];
  const frames: NsmcFrame[] = [];
  const seen = new Set<string>();
  for (const node of nodes) {
    const time = parseXmlTime(node.getAttribute('time') ?? '');
    const url = normalizeUrl(node.getAttribute('url') ?? '', Boolean(feed.useThumb));
    if (!time || !url || seen.has(time)) continue;
    seen.add(time);
    frames.push({ time, url });
  }
  frames.sort((a, b) => Date.parse(b.time) - Date.parse(a.time));
  if (!frames.length) throw new Error('NSMC 云图清单为空');
  return frames.slice(0, 24);
}

export const NSMC_PROVENANCE = DATA_SOURCES.nsmc;
