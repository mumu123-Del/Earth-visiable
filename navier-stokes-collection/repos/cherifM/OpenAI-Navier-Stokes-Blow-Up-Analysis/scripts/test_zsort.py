"""Empirical test: z-ordering of Line3DCollection vs plot_surface plane,
and streamline existence/speed sanity check at t = 0.6."""
import os, sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import art3d

sys.path.insert(0, "/home/z/my-project/download/vortex_model")
from vortex_model import ConcentratingVortex
import vortex_3d_scene as sc

cv = ConcentratingVortex()
t = 0.6

# 1) do streamlines exist and what speeds do they carry?
lines = sc.streamlines(cv, t, sc.build_seeds(cv, t), n_pts=300, step=0.022)
lens = [len(l) for l in lines]
segs, vals = sc.line_segments(lines, cv, t)
print("lines:", len(lines), "lens min/max:", min(lens), max(lens))
print("segments:", len(segs), "|u| range: %.3f .. %.3f" % (vals.min(), vals.max()))

# 2) ordering experiment
BG = "#0F172A"
fig = plt.figure(figsize=(12, 5), facecolor=BG)
for k, zsort in enumerate(("average", "min", "max")):
    ax = fig.add_subplot(1, 3, k + 1, projection="3d", facecolor=BG)
    ax.view_init(elev=17, azim=-58)
    ax.set_xlim(-1.9, 1.9); ax.set_ylim(-1.9, 1.9); ax.set_zlim(-2.6, 2.6)
    # translucent red plane at y = 0
    xx, zz = np.meshgrid(np.linspace(-1.9, 1.9, 20), np.linspace(-2.6, 2.6, 20))
    yy = np.zeros_like(xx)
    surf = ax.plot_surface(xx, yy, zz, color="red", alpha=0.55,
                           linewidth=0, shade=False, rcount=19, ccount=19)
    try:
        surf.set_zsort(zsort)
        tag = zsort
    except Exception as e:
        tag = f"avg (set_zsort failed: {e})"
    # green line clearly in FRONT of plane (y = -1.2), blue line BEHIND (y = +1.2)
    th = np.linspace(0, 4 * np.pi, 200)
    ax.plot(0.8 * np.cos(th), np.full_like(th, -1.2), 1.2 * np.sin(th) / np.pi,
            color="#4ADE80", lw=2.5)
    ax.plot(0.8 * np.cos(th), np.full_like(th, +1.2), 1.2 * np.sin(th) / np.pi,
            color="#60A5FA", lw=2.5)
    ax.set_title(f"plane zsort = {tag}", color="white", fontsize=9)
fig.savefig("/home/z/my-project/scripts/test_zsort.png", dpi=110, facecolor=BG)
print("saved test_zsort.png")
