import React from 'react';
import { interpolate, spring, useCurrentFrame, useVideoConfig } from 'remotion';

interface MetricCounterProps {
  value: number;
  prefix?: string;
  suffix?: string;
  label: string;
  startFrame?: number;
  durationFrames?: number;
  color?: string;
}

export const MetricCounter: React.FC<MetricCounterProps> = ({
  value,
  prefix = '',
  suffix = '',
  label,
  startFrame = 0,
  durationFrames = 45,
  color = '#38BDF8',
}) => {
  const frame = useCurrentFrame();
  const { fps } = useVideoConfig();

  const relFrame = Math.max(0, frame - startFrame);

  const popSpring = spring({
    frame: relFrame,
    fps,
    config: { damping: 14, stiffness: 120, mass: 0.7 },
  });

  const progress = interpolate(
    relFrame,
    [0, durationFrames],
    [0, 1],
    { extrapolateLeft: 'clamp', extrapolateRight: 'clamp' }
  );

  const currentValue = Math.round(value * progress);

  return (
    <div
      style={{
        display: 'flex',
        flexDirection: 'column',
        alignItems: 'center',
        background: 'rgba(15, 23, 42, 0.75)',
        backdropFilter: 'blur(16px)',
        border: '1px solid rgba(56, 189, 248, 0.3)',
        borderRadius: 20,
        padding: '20px 32px',
        boxShadow: `0 16px 40px rgba(0, 0, 0, 0.6), 0 0 24px ${color}33`,
        transform: `scale(${popSpring})`,
        opacity: interpolate(popSpring, [0, 1], [0, 1]),
      }}
    >
      <div
        style={{
          fontSize: 48,
          fontWeight: 900,
          letterSpacing: '-0.02em',
          color: '#FFFFFF',
          fontVariantNumeric: 'tabular-nums',
          display: 'flex',
          alignItems: 'baseline',
          gap: 2,
        }}
      >
        {prefix && <span style={{ color }}>{prefix}</span>}
        <span>{currentValue.toLocaleString()}</span>
        {suffix && <span style={{ color, fontSize: 36, marginLeft: 2 }}>{suffix}</span>}
      </div>

      <div
        style={{
          marginTop: 6,
          fontSize: 13,
          fontWeight: 800,
          letterSpacing: '0.12em',
          textTransform: 'uppercase',
          color: '#94A3B8',
        }}
      >
        {label}
      </div>
    </div>
  );
};
