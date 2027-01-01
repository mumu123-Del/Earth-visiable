import React from 'react';
import { useCurrentFrame, useVideoConfig } from 'remotion';

interface DocumentaryHUDProps {
  actNumber: number;
  actTitle: string;
  headline: string;
  headlineCategory?: string;
  statusBadge?: string;
}

export const DocumentaryHUD: React.FC<DocumentaryHUDProps> = ({
  actNumber,
  actTitle,
  headline,
  headlineCategory = 'BREAKING',
  statusBadge = 'LEAN 4 VERIFIED',
}) => {
  const frame = useCurrentFrame();
  const { fps } = useVideoConfig();

  const totalSeconds = Math.floor(frame / fps);
  const minutes = String(Math.floor(totalSeconds / 60)).padStart(2, '0');
  const seconds = String(totalSeconds % 60).padStart(2, '0');

  return (
    <div
      style={{
        position: 'absolute',
        inset: 0,
        pointerEvents: 'none',
        zIndex: 20,
        display: 'flex',
        flexDirection: 'column',
        justifyContent: 'space-between',
        padding: '24px 44px',
      }}
    >
      {/* Top Header Bar */}
      <div
        style={{
          display: 'flex',
          justifyContent: 'space-between',
          alignItems: 'center',
          background: 'rgba(9, 14, 26, 0.75)',
          backdropFilter: 'blur(16px)',
          border: '1px solid rgba(56, 189, 248, 0.25)',
          borderRadius: 16,
          padding: '12px 28px',
          boxShadow: '0 8px 32px rgba(0, 0, 0, 0.6)',
        }}
      >
        {/* Left Topic */}
        <div style={{ display: 'flex', alignItems: 'center', gap: 12 }}>
          <div
            style={{
              width: 10,
              height: 10,
              borderRadius: '50%',
              background: '#EF4444',
              boxShadow: '0 0 10px #EF4444',
            }}
          />
          <span style={{ fontSize: 13, fontWeight: 900, letterSpacing: '0.12em', color: '#F8FAFC' }}>
            SPECIAL REPORT
          </span>
          <span style={{ color: '#475569' }}>|</span>
          <span style={{ fontSize: 13, fontWeight: 700, color: '#38BDF8', letterSpacing: '0.04em' }}>
            OPENAI NAVIER-STOKES SOLUTION & ANTHROPIC DISPUTE
          </span>
        </div>

        {/* Center Act Title */}
        <div
          style={{
            padding: '4px 16px',
            borderRadius: 8,
            background: 'rgba(56, 189, 248, 0.12)',
            border: '1px solid rgba(56, 189, 248, 0.3)',
            fontSize: 12,
            fontWeight: 800,
            letterSpacing: '0.1em',
            color: '#38BDF8',
            textTransform: 'uppercase',
          }}
        >
          ACT {actNumber}: {actTitle}
        </div>

        {/* Right Status & Timecode */}
        <div style={{ display: 'flex', alignItems: 'center', gap: 16 }}>
          <div
            style={{
              padding: '4px 12px',
              borderRadius: 8,
              background: 'rgba(16, 185, 129, 0.15)',
              border: '1px solid rgba(16, 185, 129, 0.35)',
              fontSize: 12,
              fontWeight: 800,
              letterSpacing: '0.08em',
              color: '#34D399',
            }}
          >
            {statusBadge}
          </div>
          <div
            style={{
              fontSize: 14,
              fontWeight: 700,
              color: '#94A3B8',
              fontVariantNumeric: 'tabular-nums',
            }}
          >
            {minutes}:{seconds} / 04:38
          </div>
        </div>
      </div>

      {/* Bottom Kinetic Headline Badge (Max 3-5 Words) */}
      <div
        style={{
          display: 'flex',
          alignItems: 'center',
          gap: 12,
          background: 'rgba(9, 14, 26, 0.85)',
          backdropFilter: 'blur(16px)',
          border: '1px solid rgba(56, 189, 248, 0.3)',
          borderRadius: 14,
          padding: '10px 24px',
          alignSelf: 'flex-start',
          boxShadow: '0 8px 32px rgba(0, 0, 0, 0.6)',
        }}
      >
        <span
          style={{
            fontSize: 11,
            fontWeight: 900,
            letterSpacing: '0.12em',
            textTransform: 'uppercase',
            color: '#F59E0B',
            background: 'rgba(245, 158, 11, 0.15)',
            border: '1px solid rgba(245, 158, 11, 0.35)',
            padding: '4px 10px',
            borderRadius: 6,
          }}
        >
          {headlineCategory}
        </span>
        <span
          style={{
            fontSize: 18,
            fontWeight: 800,
            letterSpacing: '0.06em',
            color: '#FFFFFF',
            textTransform: 'uppercase',
          }}
        >
          {headline}
        </span>
      </div>
    </div>
  );
};
