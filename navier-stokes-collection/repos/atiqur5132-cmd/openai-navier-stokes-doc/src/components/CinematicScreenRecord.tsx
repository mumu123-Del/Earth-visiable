import React from 'react';
import {
  Easing,
  Img,
  interpolate,
  spring,
  staticFile,
  useCurrentFrame,
  useVideoConfig,
} from 'remotion';

interface CinematicScreenRecordProps {
  imageName: string;
  sourceUrl: string;
  durationInFrames: number;
  startScrollY?: number;
  endScrollY?: number;
  zoomScale?: number;
  highlightBox?: { top: string; left: string; width: string; height: string };
  tilt?: { x: number; y: number };
}

export const CinematicScreenRecord: React.FC<CinematicScreenRecordProps> = ({
  imageName,
  sourceUrl,
  durationInFrames,
  startScrollY = 0,
  endScrollY = 160,
  zoomScale = 1.32,
  highlightBox,
  tilt = { x: 2, y: -2 },
}) => {
  const frame = useCurrentFrame();
  const { fps } = useVideoConfig();

  // Entrance spring (relative to this scene's frame)
  const entrance = spring({
    frame,
    fps,
    config: { damping: 14, stiffness: 120, mass: 0.8 },
  });

  const baseScale = interpolate(entrance, [0, 1], [0.94, 1.0]);
  const opacity = interpolate(entrance, [0, 1], [0, 1]);

  // Smooth Screen Recording Scroll
  const scrollY = interpolate(
    frame,
    [30, Math.max(31, durationInFrames - 45)],
    [startScrollY, endScrollY],
    {
      easing: Easing.bezier(0.25, 0.1, 0.25, 1),
      extrapolateLeft: 'clamp',
      extrapolateRight: 'clamp',
    }
  );

  // Scrollbar thumb animation
  const scrollbarProgress = interpolate(
    scrollY,
    [startScrollY, endScrollY || 1],
    [0, 1],
    { extrapolateLeft: 'clamp', extrapolateRight: 'clamp' }
  );
  const scrollbarTop = interpolate(scrollbarProgress, [0, 1], [12, 420]);

  // Ambient floating sway & slow continuous zoom
  const ambientDriftY = Math.sin(frame / 35) * 2.5;
  const ambientDriftX = Math.cos(frame / 40) * 2;
  const continuousZoom = interpolate(frame, [0, durationInFrames], [1.0, 1.04], {
    extrapolateRight: 'clamp',
  });

  // Neon highlighter sweep
  const highlightProgress = interpolate(
    frame,
    [40, 70],
    [0, 100],
    { extrapolateLeft: 'clamp', extrapolateRight: 'clamp' }
  );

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
          width: 1760,
          height: 960,
          transform: `scale(${baseScale * continuousZoom}) rotateX(${tilt.x}deg) rotateY(${tilt.y}deg) translate3d(${ambientDriftX}px, ${ambientDriftY}px, 0)`,
          opacity,
          transformStyle: 'preserve-3d',
          background: 'rgba(9, 14, 26, 0.95)',
          border: '1.5px solid rgba(56, 189, 248, 0.35)',
          borderRadius: 20,
          boxShadow:
            '0 36px 90px -18px rgba(0, 0, 0, 0.95), 0 0 45px rgba(56, 189, 248, 0.15)',
          display: 'flex',
          flexDirection: 'column',
          overflow: 'hidden',
          position: 'relative',
        }}
      >
        {/* Modern Browser Chrome / Recording Header */}
        <div
          style={{
            height: 52,
            background: 'rgba(15, 23, 42, 0.98)',
            borderBottom: '1px solid rgba(51, 65, 85, 0.7)',
            display: 'flex',
            alignItems: 'center',
            justifyContent: 'space-between',
            padding: '0 24px',
            userSelect: 'none',
            zIndex: 10,
          }}
        >
          {/* Window Control Buttons */}
          <div style={{ display: 'flex', alignItems: 'center', gap: 8 }}>
            <div style={{ width: 12, height: 12, borderRadius: '50%', background: '#EF4444' }} />
            <div style={{ width: 12, height: 12, borderRadius: '50%', background: '#F59E0B' }} />
            <div style={{ width: 12, height: 12, borderRadius: '50%', background: '#10B981' }} />
          </div>

          {/* Interactive URL Pill */}
          <div
            style={{
              display: 'flex',
              alignItems: 'center',
              gap: 10,
              background: 'rgba(2, 6, 23, 0.85)',
              border: '1px solid rgba(56, 189, 248, 0.3)',
              borderRadius: 20,
              padding: '6px 24px',
              fontSize: 14,
              color: '#94A3B8',
              maxWidth: 820,
              overflow: 'hidden',
              textOverflow: 'ellipsis',
              whiteSpace: 'nowrap',
            }}
          >
            <span style={{ color: '#10B981', fontSize: 13 }}>🔒</span>
            <span style={{ color: '#38BDF8', fontWeight: 600 }}>{sourceUrl}</span>
          </div>

          {/* Spacer for symmetry */}
          <div style={{ width: 52 }} />
        </div>

        {/* Viewport with Animated Scroll & Scrollbar */}
        <div
          style={{
            flex: 1,
            position: 'relative',
            overflow: 'hidden',
            background: '#000000',
          }}
        >
          {/* Scrollable Page Canvas */}
          <div
            style={{
              width: '100%',
              height: '100%',
              transform: `translateY(${-scrollY}px)`,
              display: 'flex',
              justifyContent: 'center',
              alignItems: 'flex-start',
              position: 'relative',
            }}
          >
            <Img
              src={staticFile(`screenshots/${imageName}`)}
              style={{
                width: '100%',
                height: 'auto',
                minHeight: '100%',
                objectFit: 'cover',
                objectPosition: '50% 0%',
                transform: `scale(${zoomScale})`,
                transformOrigin: '50% 0%',
              }}
            />

            {/* Neon Highlighter Sweep (if defined) */}
            {highlightBox && (
              <div
                style={{
                  position: 'absolute',
                  top: highlightBox.top,
                  left: highlightBox.left,
                  width: highlightBox.width,
                  height: highlightBox.height,
                  background:
                    'linear-gradient(90deg, rgba(250, 204, 21, 0.45), rgba(234, 179, 8, 0.5))',
                  borderRadius: 6,
                  clipPath: `inset(0 ${100 - highlightProgress}% 0 0)`,
                  boxShadow: '0 0 24px rgba(250, 204, 21, 0.65)',
                  pointerEvents: 'none',
                  zIndex: 5,
                }}
              />
            )}
          </div>

          {/* Right Scrollbar Track & Thumb */}
          <div
            style={{
              position: 'absolute',
              top: 0,
              right: 4,
              bottom: 0,
              width: 8,
              zIndex: 10,
              pointerEvents: 'none',
            }}
          >
            <div
              style={{
                width: 6,
                height: 120,
                borderRadius: 4,
                background: 'rgba(56, 189, 248, 0.5)',
                transform: `translateY(${scrollbarTop}px)`,
                boxShadow: '0 0 8px rgba(56, 189, 248, 0.4)',
              }}
            />
          </div>
        </div>
      </div>
    </div>
  );
};
