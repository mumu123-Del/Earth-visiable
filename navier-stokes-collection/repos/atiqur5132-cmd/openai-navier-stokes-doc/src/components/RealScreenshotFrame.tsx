import React from 'react';
import { Img, interpolate, spring, staticFile, useCurrentFrame, useVideoConfig } from 'remotion';

interface RealScreenshotFrameProps {
  imageName: string;
  entryFrame?: number;
  tilt?: { x: number; y: number };
  width?: number;
  height?: number;
  zoomScale?: number;
  objectPosition?: string;
}

export const RealScreenshotFrame: React.FC<RealScreenshotFrameProps> = ({
  imageName,
  entryFrame = 0,
  tilt = { x: 2, y: -2 },
  width = 1720,
  height = 940,
  zoomScale = 1.3,
  objectPosition = '50% 18%',
}) => {
  const frame = useCurrentFrame();
  const { fps } = useVideoConfig();

  const relFrame = Math.max(0, frame - entryFrame);

  // Entrance spring
  const entrance = spring({
    frame: relFrame,
    fps,
    config: { damping: 14, stiffness: 110, mass: 0.8 },
  });

  const cardScale = interpolate(entrance, [0, 1], [0.94, 1.0]);
  const cardOpacity = interpolate(entrance, [0, 1], [0, 1]);

  // Subtle ambient camera drift
  const driftY = Math.sin((frame + entryFrame) / 30) * 2.5;
  const driftX = Math.cos((frame + entryFrame) / 35) * 2;

  // Very slow continuous dolly
  const continuousZoom = interpolate(relFrame, [0, 1000], [1.0, 1.04], {
    extrapolateRight: 'clamp',
  });

  return (
    <div
      style={{
        perspective: '1600px',
        display: 'flex',
        justifyContent: 'center',
        alignItems: 'center',
        width: '100%',
        height: '100%',
      }}
    >
      <div
        style={{
          width,
          height,
          transform: `scale(${cardScale * continuousZoom}) rotateX(${tilt.x}deg) rotateY(${tilt.y}deg) translate3d(${driftX}px, ${driftY}px, 0)`,
          opacity: cardOpacity,
          transformStyle: 'preserve-3d',
          background: '#0B0F19',
          border: '1.5px solid rgba(56, 189, 248, 0.35)',
          borderRadius: 20,
          boxShadow:
            '0 32px 80px -16px rgba(0, 0, 0, 0.9), 0 0 40px rgba(56, 189, 248, 0.15)',
          display: 'flex',
          overflow: 'hidden',
          position: 'relative',
        }}
      >
        {/* Full Image Container - Focused on Real Content */}
        <div
          style={{
            width: '100%',
            height: '100%',
            position: 'relative',
            overflow: 'hidden',
            display: 'flex',
            justifyContent: 'center',
            alignItems: 'center',
          }}
        >
          <Img
            src={staticFile(`screenshots/${imageName}`)}
            style={{
              width: '100%',
              height: '100%',
              objectFit: 'cover',
              objectPosition,
              transform: `scale(${zoomScale})`,
              transformOrigin: 'center center',
            }}
          />
        </div>
      </div>
    </div>
  );
};
