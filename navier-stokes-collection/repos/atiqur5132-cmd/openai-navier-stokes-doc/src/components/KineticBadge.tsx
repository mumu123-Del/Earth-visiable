import React from 'react';
import { interpolate, spring, useCurrentFrame, useVideoConfig } from 'remotion';

interface KineticBadgeProps {
  text: string;
  category?: string;
  color?: 'blue' | 'amber' | 'emerald' | 'purple' | 'rose';
  delay?: number;
}

export const KineticBadge: React.FC<KineticBadgeProps> = ({
  text,
  category,
  color = 'blue',
  delay = 0,
}) => {
  const frame = useCurrentFrame();
  const { fps } = useVideoConfig();

  const relFrame = Math.max(0, frame - delay);

  const entrance = spring({
    frame: relFrame,
    fps,
    config: { damping: 14, stiffness: 140, mass: 0.6 },
  });

  const translateY = interpolate(entrance, [0, 1], [-20, 0]);
  const opacity = interpolate(entrance, [0, 1], [0, 1]);

  const colorConfig = {
    blue: {
      bg: 'rgba(14, 165, 233, 0.15)',
      border: 'rgba(56, 189, 248, 0.4)',
      text: '#38BDF8',
      glow: 'rgba(56, 189, 248, 0.35)',
    },
    amber: {
      bg: 'rgba(245, 158, 11, 0.15)',
      border: 'rgba(251, 191, 36, 0.4)',
      text: '#FBBF24',
      glow: 'rgba(245, 158, 11, 0.35)',
    },
    emerald: {
      bg: 'rgba(16, 185, 129, 0.15)',
      border: 'rgba(52, 211, 153, 0.4)',
      text: '#34D399',
      glow: 'rgba(16, 185, 129, 0.35)',
    },
    purple: {
      bg: 'rgba(139, 92, 246, 0.15)',
      border: 'rgba(167, 139, 250, 0.4)',
      text: '#A78BFA',
      glow: 'rgba(139, 92, 246, 0.35)',
    },
    rose: {
      bg: 'rgba(244, 63, 94, 0.15)',
      border: 'rgba(251, 113, 133, 0.4)',
      text: '#FB7185',
      glow: 'rgba(244, 63, 94, 0.35)',
    },
  }[color];

  return (
    <div
      style={{
        position: 'absolute',
        top: 60,
        left: 80,
        display: 'flex',
        alignItems: 'center',
        gap: 12,
        transform: `translateY(${translateY}px)`,
        opacity,
        zIndex: 10,
      }}
    >
      {category && (
        <div
          style={{
            padding: '6px 14px',
            borderRadius: 8,
            background: 'rgba(255, 255, 255, 0.08)',
            border: '1px solid rgba(255, 255, 255, 0.15)',
            fontSize: 12,
            fontWeight: 800,
            letterSpacing: '0.12em',
            textTransform: 'uppercase',
            color: '#94A3B8',
          }}
        >
          {category}
        </div>
      )}

      <div
        style={{
          padding: '8px 20px',
          borderRadius: 12,
          background: colorConfig.bg,
          border: `1px solid ${colorConfig.border}`,
          fontSize: 16,
          fontWeight: 800,
          letterSpacing: '0.08em',
          textTransform: 'uppercase',
          color: colorConfig.text,
          boxShadow: `0 0 20px ${colorConfig.glow}`,
          display: 'flex',
          alignItems: 'center',
          gap: 8,
        }}
      >
        <span
          style={{
            width: 8,
            height: 8,
            borderRadius: '50%',
            background: colorConfig.text,
            boxShadow: `0 0 8px ${colorConfig.text}`,
          }}
        />
        {text}
      </div>
    </div>
  );
};
