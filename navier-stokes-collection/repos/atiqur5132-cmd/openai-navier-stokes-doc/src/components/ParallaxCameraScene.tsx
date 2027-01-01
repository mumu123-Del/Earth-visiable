import React from 'react';
import { interpolate, useCurrentFrame, useVideoConfig } from 'remotion';

interface ParallaxCameraSceneProps {
  children: React.ReactNode;
  durationInFrames: number;
  zoomDirection?: 'in' | 'out';
  panX?: number;
  panY?: number;
}

export const ParallaxCameraScene: React.FC<ParallaxCameraSceneProps> = ({
  children,
  durationInFrames,
  zoomDirection = 'in',
  panX = 15,
  panY = -10,
}) => {
  const frame = useCurrentFrame();
  const { width, height } = useVideoConfig();

  // Continuous subtle dolly zoom
  const scale =
    zoomDirection === 'in'
      ? interpolate(frame, [0, durationInFrames], [1.0, 1.07], {
          extrapolateLeft: 'clamp',
          extrapolateRight: 'clamp',
        })
      : interpolate(frame, [0, durationInFrames], [1.07, 1.0], {
          extrapolateLeft: 'clamp',
          extrapolateRight: 'clamp',
        });

  // Smooth cinematic pan
  const currentPanX = interpolate(frame, [0, durationInFrames], [0, panX], {
    extrapolateLeft: 'clamp',
    extrapolateRight: 'clamp',
  });
  const currentPanY = interpolate(frame, [0, durationInFrames], [0, panY], {
    extrapolateLeft: 'clamp',
    extrapolateRight: 'clamp',
  });

  // Organic micro-sway (breathing camera effect)
  const swayX = Math.sin(frame / 45) * 3;
  const swayY = Math.cos(frame / 38) * 2.5;

  return (
    <div
      style={{
        width,
        height,
        position: 'relative',
        overflow: 'hidden',
        background: '#040711',
      }}
    >
      {/* Atmosphere Layer: Radial Glow & Dot Matrix */}
      <div
        style={{
          position: 'absolute',
          inset: 0,
          background:
            'radial-gradient(circle at 50% 40%, rgba(14, 165, 233, 0.15) 0%, rgba(2, 6, 23, 0.95) 75%)',
          pointerEvents: 'none',
        }}
      />
      <div
        style={{
          position: 'absolute',
          inset: 0,
          backgroundImage:
            'radial-gradient(rgba(148, 163, 184, 0.08) 1px, transparent 1px)',
          backgroundSize: '28px 28px',
          opacity: 0.7,
          pointerEvents: 'none',
        }}
      />

      {/* Main Camera Rig */}
      <div
        style={{
          width: '100%',
          height: '100%',
          transform: `scale(${scale}) translate3d(${currentPanX + swayX}px, ${
            currentPanY + swayY
          }px, 0)`,
          transformOrigin: 'center center',
          display: 'flex',
          justifyContent: 'center',
          alignItems: 'center',
        }}
      >
        {children}
      </div>

      {/* Foreground Cinematic Vignette */}
      <div
        style={{
          position: 'absolute',
          inset: 0,
          boxShadow: 'inset 0 0 120px rgba(0, 0, 0, 0.85)',
          pointerEvents: 'none',
        }}
      />
    </div>
  );
};
