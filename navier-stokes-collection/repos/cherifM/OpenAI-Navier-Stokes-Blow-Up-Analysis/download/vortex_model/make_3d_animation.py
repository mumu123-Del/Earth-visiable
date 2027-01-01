"""
make_3d_animation.py
====================

Evolution animation of the concentrating manufactured vortex (Model 2).

Design
------
* 240 frames @ 24 fps = 10 s.  Pacing is uniform in tau = -ln s, so the
  self-similar contraction ell(t) ~ e^{-tau/4} proceeds at a constant
  visual rate from s = 1 down to s = e^{-3.2} ~ 0.041 (t = 0.959 T).
* Camera orbits 130 degrees and slowly zooms in as the core contracts.
* Tracers (600) are advected through the *unsteady* field u(x, t) with
  RK2; escapees are recycled and ~1.5%/frame are re-injected near the
  instantaneous core edge to keep the spiral infall texture alive.
* Instantaneous streamlines (seeded relative to the current core scales)
  are re-integrated every frame -- always crisp, never degenerate.
* Fixed |u| colour scale: brightening encodes the s^(-1/2) amplification.

Output: animations/vortex_concentrating.mp4 (H.264, yuv420p).
"""

import os
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, FFMpegWriter
from matplotlib.colors import Normalize

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vortex_model import ConcentratingVortex
import vortex_3d_scene as sc

HERE = os.path.dirname(os.path.abspath(__file__))
ANIMDIR = os.path.join(HERE, "animations")
os.makedirs(ANIMDIR, exist_ok=True)

cv = ConcentratingVortex()
T, EPS = cv.p.T, cv.p.eps

N_FRAMES = 240
FPS = 24
TAU_MAX = 3.2                       # s: 1 -> e^-3.2 = 0.0408
N_PART = 600

taus = np.linspace(0.0, TAU_MAX, N_FRAMES)
t_of_tau = T * (1.0 - np.exp(-taus) + EPS)

speed_norm = sc.SPEED_NORM

plt.rcParams.update({
    "figure.facecolor": sc.BG,
    "savefig.facecolor": sc.BG,
    "text.color": sc.TEXT,
    "font.family": "DejaVu Sans",
    "axes.unicode_minus": False,
})

rng = np.random.default_rng(7)
P = sc.seed_particles(N_PART, rng, cloud=True)

fig = plt.figure(figsize=(10.8, 9.0), constrained_layout=True)
ax = fig.add_subplot(111, projection="3d")


def draw_frame(fi):
    t = t_of_tau[fi]
    prog = fi / (N_FRAMES - 1)
    sc.draw_scene(ax, cv, t,
                  azim=-68.0 - 102.0 * prog, elev=18.0,
                  zoom=1.05 + 0.75 * prog,
                  speed_norm=speed_norm, particles=P,
                  annot=True, lw=1.8, n_pts=140, plane_rcount=64)
    ax.set_title("Concentrating vortex \u2014 exact solution of the forced "
                 "3D Navier\u2013Stokes equations",
                 color=sc.TEXT, fontsize=12, weight="bold", pad=2)


def update(fi):
    global P
    if fi > 0:
        t0, t1 = t_of_tau[fi - 1], t_of_tau[fi]
        P = sc.advect_particles(cv, t0, t1 - t0, P, n_sub=2)
        out = (np.hypot(P[:, 0], P[:, 1]) > 2.2) | (np.abs(P[:, 2]) > 2.8)
        if out.any():                                   # recycle escapees
            P[out] = sc.seed_particles(int(out.sum()), rng, cloud=True)
        n_inj = max(1, int(0.015 * N_PART))             # fresh tracers
        idx = rng.choice(N_PART, size=n_inj, replace=False)
        P[idx] = sc.seed_particles(n_inj, rng, cloud=False,
                                   ell=cv.ell(t1), L=cv.L(t1))
    draw_frame(fi)
    return []


# draw frame 0 once so constrained_layout settles, then attach colourbars
draw_frame(0)
sm_u = plt.cm.ScalarMappable(norm=speed_norm, cmap=sc.CMAP_SPEED)
sm_u.set_array([])
cb1 = fig.colorbar(sm_u, ax=ax, location="right", shrink=0.42,
                   anchor=(0.5, 1.0), pad=0.015)
cb1.set_label("|u|  (streamlines & tracers)", color=sc.TEXT, fontsize=9)
sm_s = plt.cm.ScalarMappable(norm=Normalize(0.0, 1.0), cmap=sc.CMAP_SWIRL)
sm_s.set_array([])
cb2 = fig.colorbar(sm_s, ax=ax, location="bottom", shrink=0.30,
                   anchor=(0.5, 1.0), pad=0.06, aspect=26)
cb2.set_label(r"$|u_\theta|\,/\,u_{\theta,\max}$  (y = 0 plane)",
              color=sc.TEXT, fontsize=9)
for cb in (cb1, cb2):
    cb.ax.tick_params(colors=sc.MUTED, labelsize=7.5)
    cb.outline.set_visible(False)

anim = FuncAnimation(fig, update, frames=N_FRAMES, blit=False)
writer = FFMpegWriter(fps=FPS, codec="libx264",
                      extra_args=["-pix_fmt", "yuv420p", "-crf", "21",
                                  "-preset", "medium"])
mp4 = os.path.join(ANIMDIR, "vortex_concentrating.mp4")
anim.save(mp4, writer=writer, dpi=100,
          progress_callback=lambda i, n: print(f"frame {i + 1}/{n}",
                                               flush=True)
          if (i % 40 == 0 or i == n - 1) else None)
plt.close(fig)
print(f"saved {mp4}")
