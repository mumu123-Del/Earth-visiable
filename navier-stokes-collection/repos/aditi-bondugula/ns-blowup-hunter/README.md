# ns-blowup-hunter

Numerical search for candidate finite-time singularities in the 3D incompressible
Euler and Navier-Stokes equations, the subject of a Clay Millennium Prize Problem.

This project does **not** prove anything. It reproduces the standard computational
evidence that researchers use, and it is careful to report when the grid can no longer
be trusted.

## What it computes

| Signal | Why it matters |
|---|---|
| `max_vorticity` | Beale-Kato-Majda (1984): a smooth Euler solution blows up at T only if ∫‖ω‖∞ dt diverges |
| `bkm_integral` | That integral, accumulated with the trapezoid rule |
| `delta` | Analyticity strip width from fitting E(k) ~ k⁻ⁿ e^(−2δk). δ → 0 in finite time means a real singularity (Brachet et al. 1983) |
| `resolved` | `delta * kmax >= 2`. After this fails, the run is under-resolved, so don't trust what follows |

## Method

- Pseudo-spectral on a periodic box [0, 2π)³, real FFTs
- 2/3-rule dealiasing, Leray projection for incompressibility
- Rotational form `u_t = P(u × ω) − ν k² u`, classical RK4, adaptive CFL time step
- `nu = 0` gives Euler

## Quick start

```bash
pip install -r requirements.txt
python -m pytest -q
python run.py --n 64 --nu 0 --t-end 4 --out runs/tg_n64
```

Outputs go to `runs/<name>/diagnostics.csv` and `diagnostics.png`. Add `--gpu`
to run on CuPy.

## First result: inviscid Taylor-Green, 64³

Energy is conserved to 8 digits. δ(t) decays roughly exponentially, matching
the early-time behavior reported by Brachet et al. Resolution is lost at
t ≈ 2, so higher N is needed to say anything about later times.

## Roadmap

1. GPU backend benchmarks (CuPy), 256³ to 512³ runs
2. Resolution study: δ(t) at several N, checking where the curves agree
3. Kerr-style anti-parallel vortex tubes initial condition
4. Fit δ(t) and max|ω| to blowup laws (T − t)^−α and estimate T
5. C++/CUDA (cuFFT) solver with speedup benchmarks against the Python version
6. Axisymmetric boundary blowup scenario (Hou-Luo) and self-similar profile search

## References

- Brachet et al., *Small-scale structure of the Taylor-Green vortex*, J. Fluid Mech. (1983)
- Beale, Kato, Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler equations*, Comm. Math. Phys. (1984)
- Clay Mathematics Institute, Navier-Stokes problem statement (Fefferman)
