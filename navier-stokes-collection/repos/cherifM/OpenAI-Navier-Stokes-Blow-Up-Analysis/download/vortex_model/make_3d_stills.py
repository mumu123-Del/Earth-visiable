"""
make_3d_stills.py
=================

Static 3D visualisations of the concentrating manufactured vortex.

Figure 1 (hero)  : annotated 3D scene at t = 0.60 T -- swirl cut-plane,
                   streamlines, tracer particles, core-scale ellipsoids.
Figure 2 (panel) : 2x2 self-similar evolution, t/T = 0, 0.50, 0.75, 0.90,
                   fixed colour scale for |u| (brightness encodes the
                   s^(-1/2) amplification).

Outputs 300-dpi PNGs into figures/.
"""

import os
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import Normalize

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vortex_model import ConcentratingVortex
import vortex_3d_scene as sc

HERE = os.path.dirname(os.path.abspath(__file__))
FIGDIR = os.path.join(HERE, "figures")
os.makedirs(FIGDIR, exist_ok=True)

plt.rcParams.update({
    "figure.facecolor": sc.BG,
    "savefig.facecolor": sc.BG,
    "text.color": sc.TEXT,
    "font.family": "DejaVu Sans",
    "axes.unicode_minus": False,
})

cv = ConcentratingVortex()
speed_norm = sc.SPEED_NORM
swirl_norm = Normalize(0.0, 1.0)


def add_colorbars(fig, ax, share_axes=None, hero=False):
    """|u| colourbar (fixed scale) + normalised swirl colourbar."""
    sm_u = plt.cm.ScalarMappable(norm=speed_norm, cmap=sc.CMAP_SPEED)
    sm_s = plt.cm.ScalarMappable(norm=swirl_norm, cmap=sc.CMAP_SWIRL)
    if hero:
        cb1 = fig.colorbar(sm_u, ax=ax, location="right", shrink=0.38,
                           anchor=(0.5, 1.0), pad=0.015)
        cb2 = fig.colorbar(sm_s, ax=ax, location="right", shrink=0.38,
                           anchor=(0.5, 0.42), pad=0.015)
    else:
        cb1 = fig.colorbar(sm_u, ax=share_axes, location="right",
                           shrink=0.48, anchor=(0.5, 0.92), pad=0.015)
        cb2 = fig.colorbar(sm_s, ax=share_axes, location="bottom",
                           shrink=0.26, anchor=(0.5, 1.0), pad=0.10,
                           aspect=26)
    cb1.set_label("|u|  (streamlines & tracers)", color=sc.TEXT, fontsize=9)
    cb2.set_label(r"$|u_\theta|\,/\,u_{\theta,\max}$  (y = 0 plane)",
                  color=sc.TEXT, fontsize=9)
    for cb in (cb1, cb2):
        cb.ax.tick_params(colors=sc.MUTED, labelsize=7.5)
        cb.outline.set_visible(False)
    return cb1, cb2


# ---------------------------------------------------------------------------
# Figure 1: hero scene at t = 0.60 T
# ---------------------------------------------------------------------------
T_HERO = 0.60

fig = plt.figure(figsize=(12.0, 9.4), constrained_layout=True)
ax = fig.add_subplot(111, projection="3d")
P = sc.particles_at(cv, T_HERO, n=650, seed=7)
sc.draw_scene(ax, cv, T_HERO, azim=-68, elev=18, zoom=1.45,
              speed_norm=speed_norm, particles=P)
ax.set_title("Concentrating vortex at t = 0.60 T  —  swirl cut-plane, "
             "streamlines, tracers, core scale (\u2113, \u2113, L)",
             color=sc.TEXT, fontsize=12.5, pad=2)
add_colorbars(fig, ax, hero=True)

out1 = os.path.join(FIGDIR, "vortex_3d_hero.png")
fig.savefig(out1, dpi=300)
plt.close(fig)
print(f"saved {out1}")

# ---------------------------------------------------------------------------
# Figure 2: 2x2 evolution panel
# ---------------------------------------------------------------------------
TIMES = (0.0, 0.50, 0.75, 0.90)

fig = plt.figure(figsize=(13.2, 12.2), constrained_layout=True)
fig.suptitle("Self-similar concentration of the forced vortex   "
             "(\u03b2 = 1/4, \u03b4 = 1/2, fixed |u| colour scale)",
             color=sc.TEXT, fontsize=14.5, weight="bold")

axes = []
for i, t in enumerate(TIMES):
    ax = fig.add_subplot(2, 2, i + 1, projection="3d")
    P = sc.particles_at(cv, t, n=550, seed=11 + i)
    sc.draw_scene(ax, cv, t, azim=-68, elev=18, zoom=1.0 + 0.18 * i,
                  speed_norm=speed_norm, particles=P, tick_fs=6.5, lw=1.5,
                  annot=False)
    ax.set_title(f"t = {t:.2f} T  (s = {cv.s(t):.2f})   "
                 f"\u2113/\u2113\u2080 = {cv.ell(t)/cv.p.l0:.2f}   "
                 f"L/L\u2080 = {cv.L(t)/cv.p.L0:.2f}   "
                 f"V/V\u2080 = {cv.V(t):.2f}",
                 color=sc.TEXT, fontsize=10, pad=6)
    axes.append(ax)

add_colorbars(fig, ax, share_axes=axes, hero=False)

out2 = os.path.join(FIGDIR, "vortex_3d_evolution.png")
fig.savefig(out2, dpi=300)
plt.close(fig)
print(f"saved {out2}")
