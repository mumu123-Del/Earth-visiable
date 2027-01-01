import React from 'react';
import { interpolate, spring, useCurrentFrame, useVideoConfig } from 'remotion';
import { TweetData } from '../types';
import { VerifiedBadge, OpenAILogo, AnthropicLogo, LeanLogo } from './RealLogos';

interface TweetCard3DProps {
  tweet: TweetData;
  entryFrame?: number;
  highlightDelay?: number;
  tiltAngle?: { x: number; y: number };
  scale?: number;
}

export const TweetCard3D: React.FC<TweetCard3DProps> = ({
  tweet,
  entryFrame = 0,
  highlightDelay = 15,
  tiltAngle = { x: 5, y: -6 },
  scale = 1.0,
}) => {
  const frame = useCurrentFrame();
  const { fps } = useVideoConfig();

  const relFrame = Math.max(0, frame - entryFrame);

  // Entrance spring
  const entrySpring = spring({
    frame: relFrame,
    fps,
    config: { damping: 14, stiffness: 120, mass: 0.8 },
  });

  const cardScale = interpolate(entrySpring, [0, 1], [0.88, scale]);
  const cardOpacity = interpolate(entrySpring, [0, 1], [0, 1]);

  // Subtle ambient drift
  const ambientDriftY = Math.sin((frame + entryFrame) / 25) * 3;
  const ambientDriftX = Math.cos((frame + entryFrame) / 30) * 2;

  // Highlighter sweep progress
  const highlightProgress = interpolate(
    relFrame,
    [highlightDelay, highlightDelay + 25],
    [0, 100],
    { extrapolateLeft: 'clamp', extrapolateRight: 'clamp' }
  );

  const renderTextWithHighlights = (text: string, highlights: string[] = []) => {
    if (!highlights || highlights.length === 0) return <span>{text}</span>;

    // Split text based on first highlight or sequential
    let parts: React.ReactNode[] = [];
    let remaining = text;

    highlights.forEach((h, idx) => {
      const pos = remaining.toLowerCase().indexOf(h.toLowerCase());
      if (pos !== -1) {
        const before = remaining.slice(0, pos);
        const match = remaining.slice(pos, pos + h.length);
        remaining = remaining.slice(pos + h.length);

        if (before) parts.push(<span key={`b-${idx}`}>{before}</span>);
        parts.push(
          <span
            key={`h-${idx}`}
            style={{
              position: 'relative',
              display: 'inline',
              fontWeight: 600,
              color: '#FFFFFF',
            }}
          >
            <span
              style={{
                position: 'absolute',
                left: -3,
                right: -3,
                top: '12%',
                bottom: '12%',
                background:
                  idx % 2 === 0
                    ? 'linear-gradient(90deg, rgba(29,155,240,0.45), rgba(56,189,248,0.45))'
                    : 'linear-gradient(90deg, rgba(234,179,8,0.45), rgba(250,204,21,0.45))',
                borderRadius: 4,
                zIndex: -1,
                clipPath: `inset(0 ${100 - highlightProgress}% 0 0)`,
                boxShadow:
                  idx % 2 === 0
                    ? '0 0 12px rgba(56,189,248,0.5)'
                    : '0 0 12px rgba(250,204,21,0.5)',
              }}
            />
            {match}
          </span>
        );
      }
    });

    if (remaining) parts.push(<span key="tail">{remaining}</span>);
    return parts;
  };

  return (
    <div
      style={{
        perspective: '1400px',
        display: 'flex',
        justifyContent: 'center',
        alignItems: 'center',
        width: '100%',
      }}
    >
      <div
        style={{
          width: 820,
          background: 'rgba(10, 15, 26, 0.88)',
          backdropFilter: 'blur(20px)',
          border: '1px solid rgba(56, 189, 248, 0.25)',
          borderRadius: 24,
          padding: '28px 36px',
          boxShadow:
            '0 24px 64px -12px rgba(0, 0, 0, 0.75), 0 0 32px rgba(56, 189, 248, 0.12)',
          transform: `scale(${cardScale}) rotateX(${tiltAngle.x}deg) rotateY(${tiltAngle.y}deg) translate3d(${ambientDriftX}px, ${ambientDriftY}px, 0)`,
          opacity: cardOpacity,
          transformStyle: 'preserve-3d',
          fontFamily:
            '-apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif',
          color: '#E2E8F0',
        }}
      >
        {/* Top Header: Author + Verified + Handle + Source Link */}
        <div
          style={{
            display: 'flex',
            justifyContent: 'space-between',
            alignItems: 'center',
            marginBottom: 20,
          }}
        >
          <div style={{ display: 'flex', alignItems: 'center', gap: 14 }}>
            {/* Avatar */}
            <div
              style={{
                width: 52,
                height: 52,
                borderRadius: '50%',
                background: tweet.avatarColor || '#38BDF8',
                display: 'flex',
                alignItems: 'center',
                justifyContent: 'center',
                fontWeight: 700,
                fontSize: 22,
                color: '#FFFFFF',
                boxShadow: `0 0 16px ${tweet.avatarColor || '#38BDF8'}66`,
              }}
            >
              {tweet.authorName.includes('OpenAI') ? (
                <OpenAILogo size={28} />
              ) : tweet.authorName.includes('Anthropic') ? (
                <AnthropicLogo size={28} />
              ) : (
                tweet.authorName.slice(0, 2).toUpperCase()
              )}
            </div>

            <div>
              <div style={{ display: 'flex', alignItems: 'center', gap: 6 }}>
                <span style={{ fontWeight: 700, fontSize: 20, color: '#F8FAFC' }}>
                  {tweet.authorName}
                </span>
                {tweet.verified && (
                  <VerifiedBadge type={tweet.verifiedType || 'blue'} size={20} />
                )}
              </div>
              <div style={{ fontSize: 15, color: '#64748B' }}>
                @{tweet.handle} · {tweet.timestamp}
              </div>
            </div>
          </div>

          {/* Source Link Pill */}
          <div
            style={{
              padding: '6px 14px',
              borderRadius: 20,
              background: 'rgba(56, 189, 248, 0.1)',
              border: '1px solid rgba(56, 189, 248, 0.3)',
              fontSize: 13,
              color: '#38BDF8',
              fontWeight: 600,
              letterSpacing: '0.04em',
              display: 'flex',
              alignItems: 'center',
              gap: 6,
            }}
          >
            <span>LIVE X POST</span>
            <span style={{ fontSize: 10 }}>↗</span>
          </div>
        </div>

        {/* Tweet Body Text */}
        <div
          style={{
            fontSize: 22,
            lineHeight: 1.45,
            color: '#E2E8F0',
            marginBottom: 22,
            whiteSpace: 'pre-line',
          }}
        >
          {renderTextWithHighlights(tweet.text, tweet.highlightWords)}
        </div>

        {/* Media / Code Snippet Preview (if applicable) */}
        {tweet.mediaBadge && (
          <div
            style={{
              marginBottom: 20,
              padding: '12px 18px',
              borderRadius: 14,
              background: 'rgba(15, 23, 42, 0.7)',
              border: '1px solid rgba(148, 163, 184, 0.2)',
              display: 'flex',
              alignItems: 'center',
              justifyContent: 'space-between',
            }}
          >
            <div style={{ display: 'flex', alignItems: 'center', gap: 10 }}>
              {tweet.mediaType === 'code' ? (
                <LeanLogo size={22} />
              ) : (
                <div
                  style={{
                    width: 8,
                    height: 8,
                    borderRadius: '50%',
                    background: '#10B981',
                    boxShadow: '0 0 8px #10B981',
                  }}
                />
              )}
              <span
                style={{
                  fontSize: 13,
                  fontWeight: 700,
                  letterSpacing: '0.08em',
                  color: '#94A3B8',
                }}
              >
                {tweet.mediaBadge}
              </span>
            </div>
            <span style={{ fontSize: 12, color: '#38BDF8', fontWeight: 600 }}>
              VERIFIED ARTIFACT
            </span>
          </div>
        )}

        {/* Footer Metrics */}
        <div
          style={{
            display: 'flex',
            justifyContent: 'space-between',
            alignItems: 'center',
            paddingTop: 16,
            borderTop: '1px solid rgba(51, 65, 85, 0.5)',
            fontSize: 14,
            color: '#64748B',
            fontWeight: 500,
          }}
        >
          <div style={{ display: 'flex', alignItems: 'center', gap: 6 }}>
            <span>💬</span> <span>{tweet.metrics.replies}</span>
          </div>
          <div style={{ display: 'flex', alignItems: 'center', gap: 6 }}>
            <span>🔁</span> <span>{tweet.metrics.reposts}</span>
          </div>
          <div style={{ display: 'flex', alignItems: 'center', gap: 6 }}>
            <span>❤️</span> <span>{tweet.metrics.likes}</span>
          </div>
          <div style={{ display: 'flex', alignItems: 'center', gap: 6 }}>
            <span>📊</span> <span>{tweet.metrics.views}</span>
          </div>
        </div>
      </div>
    </div>
  );
};
