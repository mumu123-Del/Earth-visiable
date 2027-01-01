import React from 'react';
import { Composition } from 'remotion';
import { NavierStokesDoc } from './compositions/NavierStokesDoc';
import timestamps from './timestamps.json';

export const RemotionRoot: React.FC = () => {
  const durationInFrames = timestamps.totalFrames || 8356;

  return (
    <Composition
      id="NavierStokesDoc"
      component={NavierStokesDoc}
      durationInFrames={durationInFrames}
      fps={30}
      width={1920}
      height={1080}
      defaultProps={{}}
    />
  );
};
