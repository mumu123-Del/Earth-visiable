import React from 'react';
import { AbsoluteFill, Audio, Series, staticFile } from 'remotion';
import { FluidSimulationBackground } from '../components/FluidSimulationBackground';
import { CinematicScreenRecord } from '../components/CinematicScreenRecord';

export const NavierStokesDoc: React.FC = () => {
  return (
    <AbsoluteFill style={{ backgroundColor: '#020617', color: '#F8FAFC' }}>
      {/* Broadcast Mastered Voiceover Audio */}
      <Audio src={staticFile('voiceover.wav')} />

      {/* Dynamic Ambient Fluid Streamlines Background (100% Coverage) */}
      <FluidSimulationBackground singularityIntensity={0.65} streamlineCount={16} />

      {/* =========================================================================
          BULLETPROOF SERIES TIMELINE (8,356 FRAMES | 4m 38s)
          Every scene is a 1760x960 Cinematic Screen Recording with smooth scrolling
      ========================================================================== */}
      <Series>
        {/* 1. Act 1: OpenAI Announcement Tweet with 3D Fluid Vortex (Frames 0 - 612 | 612f) */}
        <Series.Sequence durationInFrames={612}>
          <CinematicScreenRecord
            imageName="openai_tweet.png"
            sourceUrl="https://x.com/OpenAI/status/2097374640582668336"
            durationInFrames={612}
            startScrollY={0}
            endScrollY={240}
            zoomScale={1.34}
            tilt={{ x: 2, y: -2 }}
          />
        </Series.Sequence>

        {/* 2. Act 1: OpenAI 165-Page Research Blog Post (Frames 612 - 1010 | 398f) */}
        <Series.Sequence durationInFrames={398}>
          <CinematicScreenRecord
            imageName="openai_blog.png"
            sourceUrl="https://openai.com/index/navier-stokes-solution/"
            durationInFrames={398}
            startScrollY={0}
            endScrollY={280}
            zoomScale={1.12}
            tilt={{ x: 2, y: 2 }}
          />
        </Series.Sequence>

        {/* 3. Act 1: Matthew Berman AI Community Reaction Tweet (Frames 1010 - 1405 | 395f) */}
        <Series.Sequence durationInFrames={395}>
          <CinematicScreenRecord
            imageName="matthew_berman.png"
            sourceUrl="https://x.com/MatthewBerman/status/2097384421091680730"
            durationInFrames={395}
            startScrollY={0}
            endScrollY={200}
            zoomScale={1.35}
            tilt={{ x: -2, y: -2 }}
          />
        </Series.Sequence>

        {/* 4. Act 2: Navier-Stokes Fluid Equations & Scientific Physics (Frames 1405 - 2068 | 663f) */}
        <Series.Sequence durationInFrames={663}>
          <CinematicScreenRecord
            imageName="navier_stokes_physics.png"
            sourceUrl="https://en.wikipedia.org/wiki/Navier%E2%80%93Stokes_equations"
            durationInFrames={663}
            startScrollY={0}
            endScrollY={320}
            zoomScale={1.18}
            tilt={{ x: 2, y: -2 }}
          />
        </Series.Sequence>

        {/* 5. Act 2: Clay Mathematics Institute Official Millennium Problem Decree (Frames 2068 - 2899 | 831f) */}
        <Series.Sequence durationInFrames={831}>
          <CinematicScreenRecord
            imageName="clay_millennium.png"
            sourceUrl="https://www.claymath.org/millennium-problems/navier-stokes-equation/"
            durationInFrames={831}
            startScrollY={0}
            endScrollY={260}
            zoomScale={1.12}
            tilt={{ x: -2, y: 2 }}
          />
        </Series.Sequence>

        {/* 6. Act 3: Noam Brown (@polynoamial) 10,000-Agent Swarm Tweet (Frames 2899 - 3640 | 741f) */}
        <Series.Sequence durationInFrames={741}>
          <CinematicScreenRecord
            imageName="polynoamial_tweet.png"
            sourceUrl="https://x.com/polynoamial/status/2097375837670785447"
            durationInFrames={741}
            startScrollY={0}
            endScrollY={220}
            zoomScale={1.35}
            tilt={{ x: 2, y: -2 }}
          />
        </Series.Sequence>

        {/* 7. Act 3: Pigeon Tweet on Lean 4 Formal Verification (Frames 3640 - 4341 | 701f) */}
        <Series.Sequence durationInFrames={701}>
          <CinematicScreenRecord
            imageName="pigeon_lean.png"
            sourceUrl="https://x.com/pigeon__s/status/2097375842837938180"
            durationInFrames={701}
            startScrollY={0}
            endScrollY={220}
            zoomScale={1.35}
            tilt={{ x: -2, y: 2 }}
          />
        </Series.Sequence>

        {/* 8. Act 4: Haider Breakdown of Buckmaster & Alpöge Dispute (Frames 4341 - 4896 | 555f) */}
        <Series.Sequence durationInFrames={555}>
          <CinematicScreenRecord
            imageName="haider_timeline.png"
            sourceUrl="https://x.com/haider1/status/2097381955264283125"
            durationInFrames={555}
            startScrollY={0}
            endScrollY={220}
            zoomScale={1.35}
            tilt={{ x: 2, y: -2 }}
          />
        </Series.Sequence>

        {/* 9. Act 4: Haider Early Leak on Weekend NDAs (Frames 4896 - 5206 | 310f) */}
        <Series.Sequence durationInFrames={310}>
          <CinematicScreenRecord
            imageName="haider_early.png"
            sourceUrl="https://x.com/haider1/status/2097325631935840629"
            durationInFrames={310}
            startScrollY={0}
            endScrollY={200}
            zoomScale={1.35}
            tilt={{ x: 2, y: 2 }}
          />
        </Series.Sequence>

        {/* 10. Act 4: Dan Driscoll Analysis on Creative AI Discovery (Frames 5206 - 5770 | 564f) */}
        <Series.Sequence durationInFrames={564}>
          <CinematicScreenRecord
            imageName="driscoll_impact.png"
            sourceUrl="https://x.com/DanDr1s/status/2097379820728725976"
            durationInFrames={564}
            startScrollY={0}
            endScrollY={200}
            zoomScale={1.35}
            tilt={{ x: -2, y: -2 }}
          />
        </Series.Sequence>

        {/* 11. Act 5: Sam Altman Defending OpenAI Research Integrity (Frames 5770 - 6456 | 686f) */}
        <Series.Sequence durationInFrames={686}>
          <CinematicScreenRecord
            imageName="sama_integrity.png"
            sourceUrl="https://x.com/sama/status/2097380833388790253"
            durationInFrames={686}
            startScrollY={0}
            endScrollY={220}
            zoomScale={1.35}
            tilt={{ x: 2, y: 2 }}
          />
        </Series.Sequence>

        {/* 12. Act 5: Sam Altman Declining $1M Millennium Prize (Frames 6456 - 7200 | 744f) */}
        <Series.Sequence durationInFrames={744}>
          <CinematicScreenRecord
            imageName="sama_prize.png"
            sourceUrl="https://x.com/sama/status/2097380249910854023"
            durationInFrames={744}
            startScrollY={0}
            endScrollY={220}
            zoomScale={1.35}
            tilt={{ x: -2, y: -2 }}
          />
        </Series.Sequence>

        {/* 13. Act 6: Alex Getman on AGI Reasoning Scaling (Frames 7200 - 7740 | 540f) */}
        <Series.Sequence durationInFrames={540}>
          <CinematicScreenRecord
            imageName="alex_getman.png"
            sourceUrl="https://x.com/alexgetmancom/status/2097383018616742193"
            durationInFrames={540}
            startScrollY={0}
            endScrollY={200}
            zoomScale={1.35}
            tilt={{ x: 2, y: -2 }}
          />
        </Series.Sequence>

        {/* 14. Act 6: Sam Altman on Scientific Frontiers & 165-Page Review (Frames 7740 - 8356 | 616f) */}
        <Series.Sequence durationInFrames={616}>
          <CinematicScreenRecord
            imageName="sama_frontiers.png"
            sourceUrl="https://x.com/sama/status/2097385167002415140"
            durationInFrames={616}
            startScrollY={0}
            endScrollY={200}
            zoomScale={1.35}
            tilt={{ x: -2, y: 2 }}
          />
        </Series.Sequence>
      </Series>
    </AbsoluteFill>
  );
};
