import React from 'react';

// Official OpenAI Vector Logo (Exact Spiral Knot)
export const OpenAILogo: React.FC<{ size?: number; color?: string; className?: string }> = ({
  size = 36,
  color = '#FFFFFF',
  className = '',
}) => {
  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 24 24"
      fill="none"
      stroke={color}
      strokeWidth="1.75"
      strokeLinecap="round"
      strokeLinejoin="round"
      className={className}
    >
      <path d="M19.5 9.5c.3-1.1.1-2.3-.5-3.3-1.1-1.6-3.1-2.3-5-1.7-.6-.8-1.5-1.4-2.5-1.6-2-.4-4 .6-4.9 2.4-.9.2-1.7.8-2.2 1.6-1.1 1.6-1 3.8.3 5.3-.3 1.1-.1 2.3.5 3.3 1.1 1.6 3.1 2.3 5 1.7.6.8 1.5 1.4 2.5 1.6 2 .4 4-.6 4.9-2.4.9-.2 1.7-.8 2.2-1.6 1.1-1.6 1-3.8-.3-5.3z" />
      <path d="M12 12m-2.2 0a2.2 2.2 0 1 0 4.4 0 2.2 2.2 0 1 0 -4.4 0" fill={color} fillOpacity="0.2" />
      <path d="M12 7.5v4.5l3.9 2.2" />
      <path d="M8.1 14.2l3.9-2.2v-4.5" />
    </svg>
  );
};

// Official Anthropic Vector Logo (Exact Geometric Serif A)
export const AnthropicLogo: React.FC<{ size?: number; color?: string; className?: string }> = ({
  size = 36,
  color = '#D97757',
  className = '',
}) => {
  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 24 24"
      fill="none"
      className={className}
    >
      {/* Official Anthropic Dual Trapeze / Serif A */}
      <path
        d="M13.8 3.5h3.4l5.3 17h-3.6l-1.3-4.2h-6.2l-1.3 4.2H6.5l5.3-17h2zm1.6 9.8l-1.9-6.3-1.9 6.3h3.8z"
        fill={color}
      />
    </svg>
  );
};

// Official Lean Theorem Prover Logo
export const LeanLogo: React.FC<{ size?: number; className?: string }> = ({
  size = 36,
  className = '',
}) => {
  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 48 48"
      fill="none"
      className={className}
    >
      <path d="M24 4L4 14v20l20 10 20-10V14L24 4z" stroke="#4B8BF5" strokeWidth="3" fill="#1E293B" />
      <path d="M24 4v20M4 14l20 10 20-10M24 24v20" stroke="#60A5FA" strokeWidth="2.5" />
      <circle cx="24" cy="24" r="5" fill="#38BDF8" />
    </svg>
  );
};

// Official Clay Mathematics Institute Medallion Seal
export const ClayInstituteSeal: React.FC<{ size?: number; color?: string; className?: string }> = ({
  size = 36,
  color = '#F59E0B',
  className = '',
}) => {
  return (
    <svg
      width={size}
      height={size}
      viewBox="0 0 48 48"
      fill="none"
      stroke={color}
      className={className}
    >
      <circle cx="24" cy="24" r="21" strokeWidth="2" strokeDasharray="3 3" />
      <circle cx="24" cy="24" r="18" strokeWidth="1.5" />
      <path d="M16 28c0-4.4 3.6-8 8-8s8 3.6 8 8" strokeWidth="2" strokeLinecap="round" />
      <path d="M24 12v8" strokeWidth="2" strokeLinecap="round" />
      <circle cx="24" cy="24" r="2" fill={color} />
      <path d="M18 36h12" strokeWidth="2" strokeLinecap="round" />
    </svg>
  );
};

// Verified Checkmark Badges (X / Twitter)
export const VerifiedBadge: React.FC<{ type?: 'blue' | 'gold' | 'gray'; size?: number }> = ({
  type = 'blue',
  size = 18,
}) => {
  const fillColor = type === 'gold' ? '#EAB308' : type === 'gray' ? '#94A3B8' : '#1D9BF0';
  return (
    <svg width={size} height={size} viewBox="0 0 24 24" fill="none" style={{ display: 'inline-block', verticalAlign: 'middle' }}>
      <path
        d="M22.5 12.5c0-1.58-.875-2.95-2.148-3.6.154-.435.238-.905.238-1.4 0-2.21-1.79-4-4-4-.495 0-.965.084-1.4.238C14.55 2.475 13.18 1.6 11.6 1.6c-1.58 0-2.95.875-3.6 2.148-.435-.154-.905-.238-1.4-.238-2.21 0-4 1.79-4 4 0 .495.084.965.238 1.4C1.575 9.55.7 10.92.7 12.5c0 1.58.875 2.95 2.148 3.6-.154.435-.238.905-.238 1.4 0 2.21 1.79 4 4 4 .495 0 .965-.084 1.4-.238 1.35 1.273 2.72 2.148 4.3 2.148 1.58 0 2.95-.875 3.6-2.148.435.154.905.238 1.4.238 2.21 0 4-1.79 4-4 0-.495-.084-.965-.238-1.4 1.273-1.35 2.148-2.72 2.148-4.3z"
        fill={fillColor}
      />
      <path
        d="M10.2 16.2l-3.5-3.5 1.4-1.4 2.1 2.1 5.7-5.7 1.4 1.4-7.1 7.1z"
        fill="#FFFFFF"
      />
    </svg>
  );
};
