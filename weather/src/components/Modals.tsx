import { useState } from 'react';
import { ChevronLeft, ChevronRight, X } from 'lucide-react';
import type { EarthSettings, EarthState } from '../types';
import type { Era5Availability } from '../services/arcoEra5';

interface DateModalProps {
  state: EarthState;
  onSelectDate: (iso: string) => void;
  onClose: () => void;
  era5Avail?: Era5Availability | null;
}

const WEEKDAYS = ['日', '一', '二', '三', '四', '五', '六'];

export function DateChooserModal({ state, onSelectDate, onClose, era5Avail }: DateModalProps) {
  const initial = new Date(state.timestamp);
  const [year, setYear] = useState(initial.getUTCFullYear());
  const [month, setMonth] = useState(initial.getUTCMonth());
  const [hour, setHour] = useState(initial.getUTCHours());
  const [selectedDay, setSelectedDay] = useState(initial.getUTCDate());
  const now = new Date();
  const currentYear = now.getUTCFullYear();
  // ERA5（ARCO）实际可用起点：1940-01-01；拿不到元数据时用这个常量兜底
  const era5StartYear = era5Avail?.start ? Number(era5Avail.start.slice(0, 4)) : 1940;
  const minYear = Math.min(era5StartYear, currentYear);

  const firstWeekday = new Date(Date.UTC(year, month, 1)).getUTCDay();
  const daysInMonth = new Date(Date.UTC(year, month + 1, 0)).getUTCDate();
  const cells: (number | null)[] = [...Array(firstWeekday).fill(null), ...Array.from({ length: daysInMonth }, (_, i) => i + 1)];

  const commitDate = (y: number, m: number, d: number, h: number) => {
    const iso = new Date(Date.UTC(y, m, d, h, 0, 0)).toISOString();
    onSelectDate(iso);
    onClose();
  };

  const shiftMonth = (delta: number) => {
    const next = new Date(Date.UTC(year, month + delta, 1));
    setYear(next.getUTCFullYear());
    setMonth(next.getUTCMonth());
    setSelectedDay(1);
  };

  const quickPresets = [
    { label: '当前实时', action: () => { onSelectDate(new Date().toISOString()); onClose(); } },
    { label: '-3 小时', action: () => commitDate(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate(), now.getUTCHours() - 3) },
    { label: '+3 小时', action: () => commitDate(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate(), now.getUTCHours() + 3) },
    { label: '-1 天', action: () => commitDate(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate() - 1, now.getUTCHours()) },
    { label: '+1 天', action: () => commitDate(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate() + 1, now.getUTCHours()) },
    { label: '-5 天', action: () => commitDate(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate() - 5, now.getUTCHours()) },
    { label: '+5 天', action: () => commitDate(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate() + 5, now.getUTCHours()) },
  ];

  return (
    <div className="modal-backdrop" onMouseDown={e => { if (e.target === e.currentTarget) onClose(); }}>
      <div className="modal-card modal-date card" role="dialog" aria-modal="true" aria-label="选择日期与时间">
        <div className="modal-header">
          <h2>选择日期与时间 <span className="modal-subtitle">UTC 协调世界时</span></h2>
          <button className="modal-close" onClick={onClose} title="关闭"><X size={16} /></button>
        </div>

        <div className="quick-presets">
          {quickPresets.map(p => <button key={p.label} className="ctrl-btn" onClick={p.action}>{p.label}</button>)}
        </div>

        <div className="date-era5-range">
          <span>ERA5 再分析可用范围</span>
          <b>{era5Avail ? `${era5Avail.start} → ${era5Avail.finalStop}` : '1940-01-01 → 读取中…'}</b>
          {era5Avail && <em>ERA5T 初判数据至 {era5Avail.provisionalStop}；超出范围会自动落到最近可用整点并提示</em>}
        </div>

        <div className="calendar-toolbar">
          <button className="cal-nav" onClick={() => shiftMonth(-1)} title="上个月"><ChevronLeft size={17} /></button>
          <div className="cal-selectors">
            <select aria-label="年份" value={year} onChange={e => { setYear(Number(e.target.value)); setSelectedDay(1); }}>
              {Array.from({ length: currentYear + 1 - minYear + 1 }, (_, i) => currentYear + 1 - i).map(y => <option key={y} value={y}>{y} 年</option>)}
            </select>
            <select aria-label="月份" value={month} onChange={e => { setMonth(Number(e.target.value)); setSelectedDay(1); }}>
              {Array.from({ length: 12 }, (_, i) => i).map(m => <option key={m} value={m}>{m + 1} 月</option>)}
            </select>
          </div>
          <button className="cal-nav" onClick={() => shiftMonth(1)} title="下个月"><ChevronRight size={17} /></button>
        </div>

        <div className="calendar-grid weekday-row">
          {WEEKDAYS.map(w => <span key={w}>{w}</span>)}
        </div>
        <div className="calendar-grid">
          {cells.map((day, i) => day ? (
            <button
              key={i}
              className={`cal-day ${selectedDay === day ? 'selected' : ''} ${day === now.getUTCDate() && month === now.getUTCMonth() && year === currentYear ? 'today' : ''}`}
              onClick={() => setSelectedDay(day)}
              onDoubleClick={() => commitDate(year, month, day, hour)}
            >{day}</button>
          ) : <span key={i} />)}
        </div>

        <div className="calendar-bottom">
          <div className="calendar-time">
            <label>UTC 时刻
              <select value={hour} onChange={e => setHour(Number(e.target.value))}>
                {Array.from({ length: 24 }, (_, i) => i).map(h => <option key={h} value={h}>{String(h).padStart(2, '0')}:00</option>)}
              </select>
            </label>
          </div>
          <button className="cal-confirm" onClick={() => commitDate(year, month, selectedDay, hour)}>加载该时刻数据</button>
        </div>

        <div className="historical-shortcuts">
          <span>快速跳转年份：</span>
          {(era5Avail
            ? [era5StartYear, era5StartYear + 30, 1980, 2000, 2015, 2024, Number(era5Avail.finalStop.slice(0, 4))]
            : [1940, 1970, 1980, 2000, 2015, 2024, currentYear]
          ).filter((y, i, arr) => arr.indexOf(y) === i).map(y => (
            <button key={y} className="ctrl-btn" onClick={() => { setYear(y); setMonth(6); setSelectedDay(15); }}>{y}</button>
          ))}
        </div>
        <p className="modal-note">历史气象数据来自 Open-Meteo ERA5 / IFS（最早 1940 年）；大气化学与海洋历史产品通常自 2022 年起可用。历史日期在粗网格下按需加载。</p>
      </div>
    </div>
  );
}

interface SettingsModalProps {
  settings: EarthSettings;
  state: EarthState;
  onUpdateSettings: (patch: Partial<EarthSettings>) => void;
  onUpdateState: (patch: Partial<EarthState>) => void;
  onClose: () => void;
  onReset: () => void;
}

export function SettingsModal({ settings, state, onUpdateSettings, onUpdateState, onClose, onReset }: SettingsModalProps) {
  return (
    <div className="modal-backdrop" onMouseDown={e => { if (e.target === e.currentTarget) onClose(); }}>
      <div className="modal-card modal-settings card" role="dialog" aria-modal="true" aria-label="显示与单位设置">
        <div className="modal-header">
          <h2>设置</h2>
          <button className="modal-close" onClick={onClose} title="关闭"><X size={16} /></button>
        </div>

        <div className="settings-section">
          <h3>地图与渲染</h3>
          <label className="setting-row">
            <span>底图细节</span>
            <select value={settings.mapDetail} onChange={e => onUpdateSettings({ mapDetail: e.target.value as EarthSettings['mapDetail'] })}>
              <option value="auto">自动（缩放时细化）</option>
              <option value="detailed">始终详细 (50m)</option>
            </select>
          </label>
          <label className="setting-row">
            <span>流线密度</span>
            <select value={settings.particleDensity} onChange={e => onUpdateSettings({ particleDensity: e.target.value as EarthSettings['particleDensity'] })}>
              <option value="low">低 · 约 1.4 千条（省电）</option>
              <option value="normal">标准 · 约 3.6 千条</option>
              <option value="high">高 · 约 6 千条</option>
              <option value="ultra">超高 · 约 9 千条（需较强 GPU/CPU）</option>
            </select>
          </label>
          <label className="setting-row slider-row">
            <span>覆膜透明度 <b>{Math.round(settings.overlayOpacity * 100)}%</b></span>
            <input type="range" min={0.15} max={1} step={0.05} value={settings.overlayOpacity} onChange={e => onUpdateSettings({ overlayOpacity: Number(e.target.value) })} />
          </label>
          <label className="setting-row slider-row">
            <span>动画速度 <b>{settings.playbackSpeed.toFixed(1)}×</b></span>
            <input type="range" min={0.3} max={2.4} step={0.1} value={settings.playbackSpeed} onChange={e => onUpdateSettings({ playbackSpeed: Number(e.target.value) })} />
          </label>
          <div className="setting-toggles">
            <label><input type="checkbox" checked={settings.showBorders} onChange={e => onUpdateSettings({ showBorders: e.target.checked })} /> 国界线</label>
            <label><input type="checkbox" checked={settings.showLakes} onChange={e => onUpdateSettings({ showLakes: e.target.checked })} /> 主要湖泊</label>
            <label><input type="checkbox" checked={settings.autoRotate} onChange={e => onUpdateSettings({ autoRotate: e.target.checked })} /> 自动旋转</label>
            <label><input type="checkbox" checked={state.hd} onChange={e => onUpdateState({ hd: e.target.checked })} /> 高清数据网格</label>
          </div>
        </div>

        <div className="settings-section">
          <h3>默认单位</h3>
          <label className="setting-row">
            <span>风速单位</span>
            <select value={settings.windUnit} onChange={e => onUpdateSettings({ windUnit: e.target.value as EarthSettings['windUnit'] })}>
              <option value="km/h">km/h</option><option value="m/s">m/s</option><option value="kn">kn (节)</option><option value="mph">mph</option>
            </select>
          </label>
          <label className="setting-row">
            <span>温度单位</span>
            <select value={settings.tempUnit} onChange={e => onUpdateSettings({ tempUnit: e.target.value as EarthSettings['tempUnit'] })}>
              <option value="°C">摄氏度 (°C)</option><option value="°F">华氏度 (°F)</option><option value="K">开尔文 (K)</option>
            </select>
          </label>
        </div>

        <div className="modal-actions">
          <button className="ctrl-btn" onClick={onReset}>恢复默认设置</button>
          <button className="cal-confirm" onClick={onClose}>完成</button>
        </div>
      </div>
    </div>
  );
}

export function AboutModal({ onClose }: { onClose: () => void }) {
  return (
    <div className="modal-backdrop" onMouseDown={e => { if (e.target === e.currentTarget) onClose(); }}>
      <div className="modal-card modal-about card" role="dialog" aria-modal="true" aria-label="关于 Earth-visiable">
        <div className="modal-header">
          <h2>关于 Earth-visiable <span className="modal-subtitle">全球风、气象、海洋与大气成分可视化</span></h2>
          <button className="modal-close" onClick={onClose} title="关闭"><X size={16} /></button>
        </div>
        <p className="about-lead">在交互式动态地球上探索由全球数值预报模式、海洋模型和卫星观测生成的风场、气温、湿度、降水、海温、海浪、洋流、大气化学污染物、沙尘、极光、珊瑚白化风险及活跃火点。</p>
        <div className="about-notice">
          <h3>声明</h3>
          <p>
            本项目（Earth-visiable）<b>仿照 <a href="https://earth.nullschool.net/zh-cn/" target="_blank" rel="noreferrer">earth.nullschool.net</a>
            （作者 Cameron Beccario / Nullschool Technologies Inc.）的界面与交互设计</b>独立实现，
            并非原站的官方版本、分支或镜像，与原站作者及公司<b>没有隶属或合作关系</b>；
            代码为独立编写，<b>不包含原站源码、素材或数据接口</b>。
          </p>
          <p>
            <b>为什么做这个：</b>原站服务器位于海外，国内访问时常出现首屏加载慢、流场动画卡顿、图层拉不下来。
            本项目<b>面向国内气象爱好者</b>做了这些优化——整个应用内联为单个 HTML 文件（约 2.46 MB，
            无外部 CDN 依赖，一次请求拿到全部代码）、数据走同源代理（绕开存储桶无 CORS 的限制）、
            并支持直接读取 Copernicus ERA5 的 0.25° 原始网格。
            <b>如实说明：</b>本项目部署在 Cloudflare 免费版（*.workers.dev），作者<b>无法从中国大陆实测</b>；
            该域名在大陆部分运营商存在不可达风险，请先自测，不通可绑定自有域名或部署到境内主机。
          </p>
          <p>
            原站是 <b>MIT 许可</b>的开源项目（© 2014 Cameron Beccario，仓库 <code>cambecc/earth</code>），
            其设计思路对可视化社区贡献巨大，在此致谢。若你是原站作者并认为本项目有不妥之处，欢迎联系调整。
          </p>
        </div>
        <div className="about-grid">
          <div>
            <h3>数据来源</h3>
            <ul>
              <li><b>气象 / 等压面：</b>Open-Meteo Forecast（ECMWF IFS 0.25° / GFS 0.25° best_match）；历史时段自动切换 Historical Archive（ERA5 再分析，0.25°）</li>
              <li><b>ERA5 0.25° 模式：</b>Copernicus C3S ERA5（Analysis-Ready, Cloud-Optimized Zarr）。
                风场与气温、露点、湿度、湿球温度、海平面气压、可降水量、云水量、CAPE、3 小时降水、风功率密度
                直接读取 0.25° 原始网格；超出再分析可用时段（ERA5T 约滞后 7 天）会明确报错，不会用预报数据冒充</li>
              <li><b>海洋洋流 / 波浪 / 海温：</b>Open-Meteo Marine（Copernicus Marine / MeteoFrance MFWAM / NOAA WAVEWATCH III，cell_selection=sea）</li>
              <li><b>大气化学 / 颗粒物：</b>Open-Meteo Air Quality（Copernicus CAMS Global，cams_global）</li>
              <li><b>可见极光：</b>NOAA SWPC OVATION Aurora 1° 实时极光概率</li>
              <li><b>活跃火点：</b>配置 <code>VITE_NASA_FIRMS_MAP_KEY</code> 后使用 NASA FIRMS VIIRS 375 m 卫星热异常；未配置时使用 NASA EONET v3 实测野火事件（仅较大灾害）</li>
              <li><b>风云卫星实况云图：</b>国家卫星气象中心（NSMC / CMA）FY-4B AGRI 全圆盘 / 中国区真彩色，1 km · 15 min，点击顶栏「风云卫星云图」查看逐帧实况</li>
              <li><b>地理底图：</b>Natural Earth / world-atlas（Public Domain）</li>
            </ul>
          </div>
          <div>
            <h3>快捷键与交互</h3>
            <ul>
              <li><b>拖动画面：</b>旋转地球或平移平面投影</li>
              <li><b>滚轮 / 双指：</b>缩放地图，双击亦可放大</li>
              <li><b>点击地图：</b>查看任意坐标气象、海洋与空气质量</li>
              <li><b>空格：</b>播放 / 暂停流线动画</li>
              <li><b>← / →：</b>按模式时间步长前后切换</li>
              <li><b>Shift + ← / →：</b>大步长切换时间</li>
              <li><b>G / H：</b>网格 / 高清模式</li>
              <li><b>Esc：</b>关闭弹窗</li>
            </ul>
          </div>
        </div>
        <div className="about-disclaimer">
          <p><b>数据质量承诺：</b>全部图层直接取自上述权威数值模式与卫星观测，<b>不使用合成场、气候态或低分辨率种子快照替代</b>；上游失败时界面明确报错并支持重试。所有分块请求必须成功且通过物理量范围校验，缺测格点保持透明而不做空间伪造填充。受公共接口请求体积限制，实际网格分辨率约为 5°–10°（高清模式 5°），低于原站原生 GRIB/NetCDF；湿球温度、风功率密度、珊瑚热应激等派生量由核心变量按物理公式计算。</p>
          <p>数据遵循各上游许可（Open-Meteo CC BY 4.0、NOAA / NASA 开放数据），仅供科研、教学与可视化参考，不可替代官方气象预警或航海决策。界面仿照 earth.nullschool.net（原作 Cameron Beccario / Nullschool Technologies Inc.，MIT 许可），本项目为独立实现、非官方版本。</p>
        </div>
        <div className="modal-actions">
          <a className="footer-btn" href="https://earth.nullschool.net/zh-cn/" target="_blank" rel="noreferrer">访问原站 ↗</a>
          <button className="cal-confirm" onClick={onClose}>我知道了</button>
        </div>
      </div>
    </div>
  );
}
