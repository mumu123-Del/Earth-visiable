# skills.md: ns-blowup-hunter

## Overview
Pseudo-spectral 3D Euler/Navier-Stokes solver with blowup diagnostics. Python + NumPy, CuPy optional.

## Commands
- Tests: `python -m pytest -q` (must pass after every change)
- Run: `python run.py --n 64 --nu 0 --t-end 4 --out runs/tg_n64`

## Layout
- `blowup/grid.py`: `Grid` (wavenumbers, FFTs, dealias mask, projection, curl). All array ops go through `grid.xp` so CuPy works.
- `blowup/solver.py`: `NavierStokes.rhs/step/stable_dt`. Rotational form, RK4.
- `blowup/initial.py`: initial conditions; register new ones in `INITIAL_CONDITIONS`.
- `blowup/diagnostics.py`: energy, enstrophy, max vorticity, spectrum, strip-width fit.
- `run.py`: CLI loop, CSV + plot output to `runs/`.

## Rules
- Use `grid.xp`, never `numpy` directly, inside solver/grid/diagnostics array math (keeps the GPU path working). Convert scalars with `float()`.
- Fourier fields must stay dealiased and divergence-free: build them with `NavierStokes.prepare(u)`, not raw `grid.fft`.
- Fields are shaped `(3, n, n, n)` physical and `(3, n, n, n//2+1)` spectral. FFT axes are always `(-3, -2, -1)`.
- `energy_spectrum` weights rfft modes with 0 < kz < n/2 by 2. Changing it breaks `test_spectrum_sums_to_energy`.

## Known edge cases
- `delta` is `nan` at t=0 for Taylor-Green: the initial spectrum lives in one shell, so there is nothing to fit. It shows as UNRESOLVED; that's expected.
- At 64³, inviscid Taylor-Green loses resolution (δ·kmax < 2) near t≈2. Treat anything after that as unreliable.

## Validation baselines
- 2D Taylor-Green decays exactly as exp(-2νt) (test tolerance 1e-8).
- Inviscid energy is conserved to ~1e-8 over a 64³ run to t=4.
