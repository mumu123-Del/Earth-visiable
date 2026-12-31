import { useEffect, useState } from 'react';
import { X, RefreshCw } from 'lucide-react';
import { fetchNsmcFrames, NSMC_FEEDS, NSMC_PROVENANCE, type NsmcFrame } from '../services/nsmc';

interface Props {
  onClose: () => void;
}

export function SatellitePanel({ onClose }: Props) {
  const [feedId, setFeedId] = useState(NSMC_FEEDS[0].id);
  const [frames, setFrames] = useState<NsmcFrame[]>([]);
  const [index, setIndex] = useState(0);
  const [loading, setLoading] = useState(true);
  const [imageLoading, setImageLoading] = useState(false);
  const [error, setError] = useState<string | null>(null);
  const [reload, setReload] = useState(0);

  const feed = NSMC_FEEDS.find(f => f.id === feedId) ?? NSMC_FEEDS[0];

  useEffect(() => {
    const controller = new AbortController();
    setLoading(true);
    setError(null);
    setFrames([]);
    setIndex(0);
    fetchNsmcFrames(feed, controller.signal)
      .then(list => {
        if (!controller.signal.aborted) {
          setFrames(list);
          setLoading(false);
        }
      })
      .catch(err => {
        if (!controller.signal.aborted) {
          setError(err instanceof Error ? err.message : String(err));
          setLoading(false);
        }
      });
    return () => controller.abort();
  }, [feed, reload]);

  const current = frames[index];
  useEffect(() => { setImageLoading(true); }, [current?.url]);

  return (
    <div className="modal-backdrop" onMouseDown={e => { if (e.target === e.currentTarget) onClose(); }}>
      <div className="modal-card modal-satellite card" role="dialog" aria-modal="true" aria-label="风云卫星实况云图">
        <div className="modal-header">
          <h2>风云卫星实况 <span className="modal-subtitle">国家卫星气象中心 · FY-4B AGRI</span></h2>
          <button className="modal-close" onClick={onClose} title="关闭"><X size={16} /></button>
        </div>

        <div className="satellite-tabs">
          {NSMC_FEEDS.map(f => (
            <button key={f.id} className={f.id === feedId ? 'active' : ''} onClick={() => setFeedId(f.id)}>{f.label}</button>
          ))}
        </div>
        <p className="satellite-desc">{feed.description} · {feed.resolution}</p>

        <div className="satellite-stage">
          {loading ? (
            <p className="satellite-status">正在读取 NSMC 官方云图清单…</p>
          ) : error ? (
            <div className="satellite-status satellite-error">
              <span>卫星云图获取失败：{error}（不使用替代图像）</span>
              <button onClick={() => setReload(k => k + 1)}><RefreshCw size={13} /> 重试</button>
            </div>
          ) : current ? (
            <>
              <img
                src={current.url}
                alt={current.time ? `${feed.label} ${current.time} UTC` : feed.label}
                onLoad={() => setImageLoading(false)}
                onError={() => {
                  setImageLoading(false);
                  setError('NSMC 图像服务器暂时拒绝该帧，请重试或切换其他帧/产品');
                }}
              />
              {imageLoading && <div className="satellite-img-loading">正在加载卫星影像…</div>}
            </>
          ) : (
            <p className="satellite-status">暂无可用帧</p>
          )}
        </div>

        {frames.length > 1 && (
          <div className="satellite-frames">
            {frames.slice(0, 12).map((frame, i) => (
              <button key={frame.time} className={i === index ? 'active' : ''} onClick={() => setIndex(i)}>
                {frame.time.slice(11, 16)}
              </button>
            ))}
          </div>
        )}

        <div className="satellite-attribution">
          <span>观测时间：{current?.time ? `${current.time.replace('T', ' ').replace('Z', '')} UTC` : '以 NSMC 最新发布为准'}</span>
          <span>来源：<a href={NSMC_PROVENANCE.url} target="_blank" rel="noreferrer">{NSMC_PROVENANCE.provider}</a> · {NSMC_PROVENANCE.license}</span>
        </div>
      </div>
    </div>
  );
}
