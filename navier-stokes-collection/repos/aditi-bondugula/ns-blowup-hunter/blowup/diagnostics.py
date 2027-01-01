"""Blowup diagnostics.

- max_vorticity: Beale-Kato-Majda says a smooth Euler solution blows up at T
  only if the integral of max|omega| dt diverges as t -> T.
- strip_width: fit E(k) ~ C k^-n exp(-2 delta k). delta is the distance to the
  nearest complex singularity; delta -> 0 in finite time means real blowup.
  A run can be trusted only while delta * kmax >~ 2 (the grid resolves the decay).
"""
import numpy as np


def energy(u, xp=np):
    return float(0.5 * xp.mean((u**2).sum(axis=0)))


def enstrophy(w, xp=np):
    return float(0.5 * xp.mean((w**2).sum(axis=0)))


def max_vorticity(w, xp=np):
    return float(xp.sqrt((w**2).sum(axis=0).max()))


def energy_spectrum(grid, uh):
    """Shell-summed spectrum E(k), k = 0..n/2. sum(E) equals energy()."""
    xp, n = grid.xp, grid.n
    # rfft stores kz > 0 once; those modes stand for +kz and -kz.
    weight = xp.full(grid.k2.shape, 2.0)
    weight[..., 0] = 1.0
    if n % 2 == 0:
        weight[..., -1] = 1.0
    density = 0.5 * weight * (xp.abs(uh) ** 2).sum(axis=0) / n**6
    shell = xp.rint(xp.sqrt(grid.k2)).astype(int).ravel()
    E = xp.bincount(shell, weights=density.ravel(), minlength=n // 2 + 1)[: n // 2 + 1]
    E = E.get() if hasattr(E, "get") else E  # cupy -> numpy
    return np.arange(len(E)), np.asarray(E)


def strip_width(k, E, kmin=2, kmax=None, floor=1e-28):
    """Least-squares fit of log E = a - n log k - 2 delta k. Returns delta (nan if unfit)."""
    kmax = len(E) - 1 if kmax is None else kmax
    sel = (k >= kmin) & (k <= kmax) & (E > floor)
    if sel.sum() < 4:
        return float("nan")
    ks = k[sel].astype(float)
    A = np.column_stack([np.ones_like(ks), np.log(ks), ks])
    coef, *_ = np.linalg.lstsq(A, np.log(E[sel]), rcond=None)
    return float(-coef[2] / 2.0)
