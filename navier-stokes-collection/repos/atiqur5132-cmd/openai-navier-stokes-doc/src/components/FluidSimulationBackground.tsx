import React from 'react';
import { interpolate, useCurrentFrame } from 'remotion';

interface FluidSimulationProps {
  singularityIntensity?: number; // 0 to 1
  streamlineCount?: number;
}

export const FluidSimulationBackground: React.FC<FluidSimulationProps> = ({
  singularityIntensity = 0.5,
  streamlineCount = 14,
}) => {
  const frame = useCurrentFrame();

  const lines = Array.from({ length: streamlineCount }, (_, i) => {
    const yBase = 120 + i * 65;
    const waveOffset = i * 0.45;
    const speed = 2.5 + (i % 3) * 0.8;
    const dashOffset = (frame * speed) % 200;

    // Amplitude increases near center if singularity is high
    const amp = 30 + Math.sin(frame / 20 + waveOffset) * 15 * (1 + singularityIntensity);
    const midY = yBase + Math.sin(frame / 35 + waveOffset) * amp;

    const pathData = `M 0 ${yBase} Q 480 ${midY}, 960 ${
      yBase + Math.cos(frame / 25 + waveOffset) * amp
    } T 1920 ${yBase}`;

    const strokeColor =
      i % 4 === 0
        ? 'rgba(56, 189, 248, 0.4)'
        : i % 4 === 1
        ? 'rgba(14, 165, 233, 0.25)'
        : i % 4 === 2
        ? 'rgba(234, 179, 8, 0.3)'
        : 'rgba(99, 102, 241, 0.2)';

    return (
      <path
        key={i}
        d={pathData}
        fill="none"
        stroke={strokeColor}
        strokeWidth={i % 3 === 0 ? 2.5 : 1.5}
        strokeDasharray="16 12"
        strokeDashoffset={-dashOffset}
      />
    );
  });

  // Animated singularity core
  const coreRadius = interpolate(
    Math.sin(frame / 18),
    [-1, 1],
    [40, 75]
  ) * (0.8 + singularityIntensity * 0.5);

  const ringRotation = (frame * 1.2) % 360;

  return (
    <div
      style={{
        position: 'absolute',
        inset: 0,
        overflow: 'hidden',
        pointerEvents: 'none',
        zIndex: 0,
      }}
    >
      <svg
        width="100%"
        height="100%"
        viewBox="0 0 1920 1080"
        style={{ position: 'absolute', inset: 0 }}
      >
        <defs>
          <radialGradient id="coreGlow" cx="50%" cy="50%" r="50%">
            <stop offset="0%" stopColor="#38BDF8" stopOpacity="0.4" />
            <stop offset="40%" stopColor="#0284C7" stopOpacity="0.2" />
            <stop offset="100%" stopColor="#0284C7" stopOpacity="0" />
          </radialGradient>
        </defs>

        {/* Streamlines */}
        {lines}

        {/* Singularity Vortex Center */}
        {singularityIntensity > 0.2 && (
          <g transform={`translate(960, 540)`}>
            <circle cx="0" cy="0" r={coreRadius * 2.2} fill="url(#coreGlow)" />
            <circle
              cx="0"
              cy="0"
              r={coreRadius}
              fill="none"
              stroke="#38BDF8"
              strokeWidth="2"
              strokeDasharray="6 6"
              transform={`rotate(${ringRotation})`}
            />
            <circle
              cx="0"
              cy="0"
              r={coreRadius * 0.6}
              fill="none"
              stroke="#F59E0B"
              strokeWidth="1.5"
              strokeDasharray="4 4"
              transform={`rotate(${-ringRotation * 1.5})`}
            />
            <circle cx="0" cy="0" r="4" fill="#FFFFFF" />
          </g>
        )}
      </svg>
    </div>
  );
};
