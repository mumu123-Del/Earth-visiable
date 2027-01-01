"""Measure the amplification exponent of the manufactured force ||f||_inf(t)."""
import sys

import numpy as np

sys.path.insert(0, "/home/z/my-project/download/vortex_model")
from vortex_model import ConcentratingVortex  # noqa: E402
from symbolic_forcing import build_lambdified  # noqa: E402

cv = ConcentratingVortex()
funs = build_lambdified()
fU, fV, fW = funs["f_U"], funs["f_V"], funs["f_W"]

rows = []
for t in [0.0, 0.5, 0.9, 0.99]:
    s = cv.s(t)
    ell, L = cv.ell(t), cv.L(t)
    x = np.linspace(-4 * ell, 4 * ell, 320)
    z = np.linspace(-1.6 * L, 1.6 * L, 320)
    X, Z = np.meshgrid(x, z, indexing="ij")
    Y = np.zeros_like(X)
    F = np.sqrt(fU(X, Y, Z, s) ** 2 + fV(X, Y, Z, s) ** 2
                + fW(X, Y, Z, s) ** 2)
    rows.append((t, s, float(F.max())))
    print(f"t={t:5.2f}  s={s:.4e}  ||f||_inf={F.max():.4e}")

ss = np.array([r[1] for r in rows])
ff = np.array([r[2] for r in rows])
# fit log|f| = c - alpha log s over the last three points (power-law regime)
m = slice(1, 4)
alpha, c = np.polyfit(np.log(ss[m]), np.log(ff[m]), 1)
print(f"measured exponent  ||f||_inf ~ s^(-{alpha:.3f})")
