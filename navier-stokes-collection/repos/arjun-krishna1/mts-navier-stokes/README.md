# MTS — How AI Solved the Million-Dollar Navier–Stokes Problem

An independent engineering interview recreation of the MTS AI mathematics drop, with an interactive explanation of OpenAI’s September 8, 2026 Navier–Stokes announcement.

[View the live drop](https://mts-navier-stokes.vercel.app)

## Development

- `npm install`
- `npm run dev`
- `npm run typecheck`
- `npm run build`

Routes: `/` and `/navier-stokes`. The chapter URL fragments can be shared; the earlier `#the-flow` link opens the combined problem chapter. Theme and non-technical mode preferences are saved locally. The existing Vercel project is `mts-navier-stokes`.

## The experience

Eight chapters introduce the problem in two short setup pages, then focus on how the AI search was organized, how findings moved between groups, and how the result was checked. The AI search begins on slide 4. The chapter controls work with mouse, keyboard, and touch. Every animated teaching visual has a pause control or respects reduced-motion preferences.

- `components/drop.tsx`: narrative, references, and chapter navigation
- `components/drop-opening.tsx`: original math-cat GIF, 2-second hold and 600ms fade
- `components/fluid-backdrop.tsx`: original two-radial-wave halftone pattern and color progression, adjusted to run consistently across display refresh rates
- `components/mts-chrome.tsx`: navigation, original sponsor strip, footer, and motion controls
- `components/vortex-canvas.tsx`: animated schematic of inward spiraling and axial outflow
- `components/research-network.tsx`: staged information flow between research teams
- `components/discovery-visuals.tsx`: vortex controls, research timeline, and result comparison
- `components/visuals.tsx`: equation explorer and proof workflow
- `components/flow-lab.tsx` and `lib/flow.ts`: finite 2D flow simulation with a caption explaining momentum transport and viscosity
- `lib/sources.ts`: primary source links

The opening uses the reference’s geometry, typography, cat asset, sponsor assets, and wave parameters. The footer is in document flow, below the full opening and sponsor strip. The reading header has an opaque backdrop to keep scrolled text legible. Mobile retains both swipe navigation and accessible chapter buttons.

## Scientific scope

The explainer attributes the claimed proof to OpenAI. It distinguishes the forced Navier–Stokes result from the concurrent forced and unforced Euler results, and formal proof checking from independent mathematical acceptance. No independent audit of the paper or Lean repository was performed.

The fluid playground uses a finite 2D grid, pressure projection, and semi-Lagrangian advection with numerical diffusion. It is not a simulation of the three-dimensional result. The shrinking vortex is schematic. Both core dimensions shrink, with radial size decreasing faster. The agent diagram represents information flow, not a recorded execution trace.

The MTS mark, cat GIF, sponsor logos, and reference styling were reused from the user-supplied drop for this recreation. Those sponsor relationships belong to the original reference. The independent status is stated in the References chapter.
