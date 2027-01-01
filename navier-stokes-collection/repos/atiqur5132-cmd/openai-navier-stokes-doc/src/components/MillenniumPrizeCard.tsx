import React from 'react';
import { interpolate, spring, useCurrentFrame, useVideoConfig } from 'remotion';
import { ClayInstituteSeal } from './RealLogos';

interface MillenniumPrizeCardProps {
  entryFrame?: number;
}

export const MillenniumPrizeCard: React.FC<MillenniumPrizeCardProps> = ({
  entryFrame = 0,
}) => {
  const frame = useCurrentFrame();
  const { fps } = useVideoConfig();

  const relFrame = Math.max(0, frame - entryFrame);

  const entrance = spring({
    frame: relFrame,
    fps,
    config: { damping: 14, stiffness: 120, mass: 0.8 },
  });

  const cardScale = interpolate(entrance, [0, 1], [0.85, 1.0]);
  const cardOpacity = interpolate(entrance, [0, 1], [0, 1]);

  const stampProgress = interpolate(
    relFrame,
    [30, 42],
    [0, 1],
    { extrapolateLeft: 'clamp', extrapolateRight: 'clamp' }
  );
  const stampScale = interpolate(stampProgress, [0, 1], [2.2, 1.0]);
  const stampOpacity = interpolate(stampProgress, [0, 1], [0, 1]);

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
          width: 780,
          background:
            'linear-gradient(145deg, rgba(20, 24, 38, 0.92) 0%, rgba(10, 14, 26, 0.95) 100%)',
          backdropFilter: 'blur(24px)',
          border: '1.5px solid rgba(245, 158, 11, 0.4)',
          borderRadius: 24,
          padding: '36px 44px',
          boxShadow:
            '0 32px 80px -16px rgba(0, 0, 0, 0.85), 0 0 40px rgba(245, 158, 11, 0.15)',
          transform: `scale(${cardScale}) rotateX(6deg) rotateY(-4deg)`,
          opacity: cardOpacity,
          position: 'relative',
          overflow: 'hidden',
        }}
      >
        {/* Header with Clay Seal */}
        <div
          style={{
            display: 'flex',
            alignItems: 'center',
            gap: 16,
            marginBottom: 24,
            borderBottom: '1px solid rgba(245, 158, 11, 0.25)',
            paddingBottom: 20,
          }}
        >
          <ClayInstituteSeal size={52} color="#F59E0B" />
          <div>
            <div
              style={{
                fontSize: 14,
                fontWeight: 800,
                letterSpacing: '0.14em',
                textTransform: 'uppercase',
                color: '#F59E0B',
              }}
            >
              Clay Mathematics Institute · Cambridge, MA
            </div>
            <div
              style={{
                fontSize: 26,
                fontWeight: 900,
                color: '#FFFFFF',
                letterSpacing: '-0.01em',
              }}
            >
              The Millennium Prize Problems
            </div>
          </div>
        </div>

        {/* Problem Title & Formulation */}
        <div style={{ marginBottom: 24 }}>
          <div
            style={{
              fontSize: 13,
              fontWeight: 700,
              letterSpacing: '0.1em',
              textTransform: 'uppercase',
              color: '#94A3B8',
              marginBottom: 6,
            }}
          >
            Problem Statement #5
          </div>
          <div
            style={{
              fontSize: 24,
              fontWeight: 800,
              color: '#38BDF8',
              lineHeight: 1.3,
            }}
          >
            Navier–Stokes Existence and Smoothness
          </div>
          <div
            style={{
              marginTop: 12,
              fontSize: 17,
              lineHeight: 1.5,
              color: '#CBD5E1',
            }}
          >
            "Prove or give a counter-example of the following statement: In three
            space dimensions and time, given an initial velocity field, there
            exists a smooth, physically reasonable vector solution with finite
            kinetic energy for all time."
          </div>
        </div>

        {/* Bounty Stamp */}
        <div
          style={{
            position: 'absolute',
            bottom: 32,
            right: 44,
            transform: `scale(${stampScale}) rotate(-12deg)`,
            opacity: stampOpacity,
            border: '3px solid #EF4444',
            borderRadius: 12,
            padding: '10px 24px',
            color: '#EF4444',
            fontWeight: 900,
            fontSize: 22,
            letterSpacing: '0.08em',
            textTransform: 'uppercase',
            boxShadow: '0 0 24px rgba(239, 68, 68, 0.4)',
            background: 'rgba(239, 68, 68, 0.08)',
          }}
        >
          $1,000,000 BOUNTY
        </div>
      </div>
    </div>
  );
};
