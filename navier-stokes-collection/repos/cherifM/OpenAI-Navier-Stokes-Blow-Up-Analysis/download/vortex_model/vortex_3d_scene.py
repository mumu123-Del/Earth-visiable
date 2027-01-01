"""
vortex_3d_scene.py
==================

Shared 3D rendering utilities for the concentrating manufactured vortex
(Model 2 in vortex_model.py).

Provides
--------
* dark cinematic theme constants (charts-skill dark palette)
* batched RK4 streamline integration (arc-length parameterised)
* Gaussian-core envelope ellipsoids + core outline rings
* meridional swirl cut-plane (y = 0)
* tracer-particle seeding and advection through the *unsteady* field
* draw_scene(): one reusable 3D scene used by the stills and the animation

Every field is evaluated in closed form from
vortex_model.ConcentratingVortex, so the visuals are exact solutions of
the forced 3D Navier-Stokes equations, not PDE solves.

Used by make_3d_stills.py, make_3d_animation.py and make_3d_interactive.py.
"""

from __future__ import annotations

import os
import sys

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.colors import Normalize, to_rgba
from mpl_toolkits.mplot3d import art3d

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vortex_model import ConcentratingVortex  # noqa: E402

# --------------------------------------------------------------------------
# dark theme (charts skill: bg #0F172A, text #F1F5F9, muted #94A3B8)
# --------------------------------------------------------------------------
BG = "#0F172A"          # figure background
PANE = "#132036"        # 3D axis panes (slightly lighter than BG)
TEXT = "#F1F5F9"        # primary text
MUTED = "#94A3B8"       # secondary text / ticks
ACCENT = "#22D3EE"      # cyan core outline / envelopes
GRIDC = (0.28, 0.36, 0.48, 0.30)

CMAP_SPEED = plt.cm.viridis   # streamlines + tracers (fixed colour scale)
CMAP_SWIRL = plt.cm.magma     # y = 0 cut plane (normalised per snapshot)

# fixed visual domain in model units
DOMAIN_R = 1.9            # radial extent for x and y
DOMAIN_Z = 2.6            # axial extent for z

SPEED_VMAX = 1.15         # fixed colour scale for |u|: tracers saturate
                          # (brighten) as the vortex amplifies -> visual
                          # encoding of the s^(-1/2) growth.  The floor
                          # 0.08 keeps slow material visible on dark bg.
SPEED_NORM = Normalize(0.08, SPEED_VMAX)


def _rgba(hex_color, alpha=1.0):
    r, g, b, _ = to_rgba(hex_color)
    return (r, g, b, alpha)


def speed_cart(cv, x, y, z, t):
    """Fluid speed |u| at Cartesian points."""
    U, V, W = cv.u_cart(x, y, z, t)
    return np.sqrt(U * U + V * V + W * W)


# --------------------------------------------------------------------------
# streamline machinery
# --------------------------------------------------------------------------

def build_seeds(cv, t):
    """Streamline seed set.

    Rings tied to the *instantaneous* core scales (ell, L) always resolve
    the vortex; a few fixed laboratory-frame seeds show the capture zone
    and the exponential localisation of the flow.
    """
    ell, L = cv.ell(t), cv.L(t)
    seeds = []
    for k in range(8):                                   # inner ring, z = 0
        th = 2.0 * np.pi * k / 8.0 + 0.35
        seeds.append((1.45 * ell * np.cos(th),
                      1.45 * ell * np.sin(th), 0.0))
    for k in range(4):                                   # off-plane rings
        th = 0.5 * np.pi * k + 0.15
        for sgn in (+1.0, -1.0):
            seeds.append((sgn * 1.25 * ell * np.cos(th),
                          1.25 * ell * np.sin(th),
                          sgn * 0.72 * L))
    for (a, b) in ((0.30, 0.12), (-0.26, 0.30),           # fixed-frame seeds
                   (-0.34, -0.18), (0.18, -0.34)):
        seeds.append((a, b, 0.0))
    seeds.append((0.34, 0.10, 0.85))
    seeds.append((-0.30, -0.10, -0.85))
    return np.asarray(seeds, dtype=float)


def streamlines(cv, t, seeds, n_pts=300, step=0.022,
                r_bound=DOMAIN_R, z_bound=DOMAIN_Z):
    """Integrate instantaneous streamlines for all seeds simultaneously.

    Velocity-direction RK4 with a fixed arc-length step, so points are
    equally spaced along each line.  Lines terminate when they leave the
    visual domain or hit a stagnation point (frozen thereafter).
    Returns a list of (n_i, 3) float arrays.
    """
    seeds = np.atleast_2d(np.asarray(seeds, dtype=float))
    n = seeds.shape[0]
    paths = np.empty((n, n_pts, 3), dtype=float)
    P = seeds.copy()
    paths[:, 0, :] = P
    alive = np.ones(n, dtype=bool)

    def unit_field(Pv):
        U, V, W = cv.u_cart(Pv[:, 0], Pv[:, 1], Pv[:, 2], t)
        sp = np.sqrt(U * U + V * V + W * W)
        inv = 1.0 / np.maximum(sp, 1e-12)
        return np.column_stack((U * inv, V * inv, W * inv)), sp

    for k in range(1, n_pts):
        idx = np.where(alive)[0]
        if idx.size == 0:
            paths[:, k:, :] = paths[:, k - 1:k, :]
            break
        Pa = P[idx]
        k1, s1 = unit_field(Pa)
        k2, _ = unit_field(Pa + 0.5 * step * k1)
        k3, _ = unit_field(Pa + 0.5 * step * k2)
        k4, _ = unit_field(Pa + step * k3)
        Pn = Pa + (step / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        r_new = np.hypot(Pn[:, 0], Pn[:, 1])
        dead = (s1 < 1e-10) | (r_new > r_bound) | (np.abs(Pn[:, 2]) > z_bound)
        Pn[dead] = Pa[dead]
        P[idx] = Pn
        alive[idx[dead]] = False
        paths[:, k, :] = P

    lines = []
    for i in range(n):
        seg = paths[i]
        d = np.linalg.norm(np.diff(seg, axis=0), axis=1)
        frozen = d < 1e-11
        stop = int(np.argmax(frozen)) + 1 if frozen.any() else n_pts
        lines.append(seg[:max(stop, 2)])
    return lines


def line_segments(lines, cv, t, chunk=6, stride=3):
    """Split streamlines into short polylines, each coloured by the local
    speed at its midpoint (gradient effect via Line3DCollection)."""
    segs, mids = [], []
    for ln in lines:
        if len(ln) < 4:
            continue
        if len(ln) <= chunk:
            segs.append(ln)
            mids.append(ln[len(ln) // 2])
            continue
        for i in range(0, len(ln) - chunk, stride):
            s = ln[i:i + chunk + 1]
            segs.append(s)
            mids.append(s[len(s) // 2])
    if not segs:
        return segs, np.array([])
    mids = np.asarray(mids)
    vals = speed_cart(cv, mids[:, 0], mids[:, 1], mids[:, 2], t)
    return segs, vals


# --------------------------------------------------------------------------
# core geometry: envelope ellipsoids + outline rings
# --------------------------------------------------------------------------

def ellipsoid(cv, t, scale=1.0, n_th=44, n_ph=20):
    """Level set of the Gaussian envelope E = exp(-r^2/2 ell^2 - z^2/2 L^2):
    an ellipsoid with semi-axes (scale*ell, scale*ell, scale*L)."""
    a = scale * cv.ell(t)
    c = scale * cv.L(t)
    th = np.linspace(0.0, 2.0 * np.pi, n_th)
    ph = np.linspace(0.0, np.pi, n_ph)
    TH, PH = np.meshgrid(th, ph)
    return (a * np.cos(TH) * np.sin(PH),
            a * np.sin(TH) * np.sin(PH),
            c * np.cos(PH))


def core_rings(cv, t, n=180):
    """Crisp outline curves of the core scale: the equator circle
    (r = ell, z = 0) plus two meridian ellipses (semi-axes ell, L) in
    vertical planes at azimuth 55 deg / 145 deg.  The meridians are
    deliberately NOT coplanar with the y = 0 cut-plane to avoid
    z-fighting with it."""
    ell, L = cv.ell(t), cv.L(t)
    th = np.linspace(0.0, 2.0 * np.pi, n)
    equator = np.column_stack((ell * np.cos(th), ell * np.sin(th),
                               np.zeros_like(th)))
    rings = [equator]
    for az in (55.0, 145.0):
        a = np.deg2rad(az)
        e_r = np.array([np.cos(a), np.sin(a), 0.0])
        pts = (np.outer(np.cos(th), e_r) * ell
               + np.outer(np.sin(th), np.array([0.0, 0.0, 1.0])) * L)
        rings.append(pts)
    return rings


# --------------------------------------------------------------------------
# meridional cut-plane
# --------------------------------------------------------------------------

def swirl_plane(cv, t, nx=49, nz=65, r_span=DOMAIN_R, z_span=DOMAIN_Z):
    """Swirl magnitude |u_theta| on the y = 0 plane."""
    x = np.linspace(-r_span, r_span, nx)
    z = np.linspace(-z_span, z_span, nz)
    X, Z = np.meshgrid(x, z, indexing="ij")
    R = np.abs(X)
    ell, L, V = cv.ell(t), cv.L(t), cv.V(t)
    S = V * (R / ell) * np.exp(-R ** 2 / (2.0 * ell ** 2)) \
        * np.exp(-Z ** 2 / (2.0 * L ** 2))
    return X, np.zeros_like(X), Z, S


# --------------------------------------------------------------------------
# tracer particles
# --------------------------------------------------------------------------

def seed_particles(n, rng, ell=None, L=None, cloud=True):
    """Tracer positions.

    cloud=True  : compact initial cloud around the core (used once at t=0)
    cloud=False : continuous injection near the instantaneous core edge
                  (keeps the spiral-infall texture alive in the animation)
    """
    if cloud:
        r = 0.08 + 0.50 * rng.random(n) ** 1.7
        z = np.clip(rng.normal(0.0, 0.5, n), -1.3, 1.3)
    else:
        r = (1.1 + 1.2 * rng.random(n)) * ell
        z = np.clip(rng.normal(0.0, 0.6 * L, n), -1.6 * L, 1.6 * L)
    th = rng.random(n) * 2.0 * np.pi
    return np.column_stack((r * np.cos(th), r * np.sin(th), z))


def advect_particles(cv, t0, dt, P, n_sub=2):
    """RK2 (midpoint) advection through the unsteady field u(x, t)."""
    h = dt / n_sub
    for _ in range(n_sub):
        U1, V1, W1 = cv.u_cart(P[:, 0], P[:, 1], P[:, 2], t0)
        k1 = np.column_stack((U1, V1, W1))
        Pm = P + 0.5 * h * k1
        U2, V2, W2 = cv.u_cart(Pm[:, 0], Pm[:, 1], Pm[:, 2], t0 + 0.5 * h)
        k2 = np.column_stack((U2, V2, W2))
        P = P + h * k2
        t0 += h
    return P


def particles_at(cv, t_target, n=650, substeps=160, seed=7):
    """Pre-advect a tracer cloud from t = 0 to t_target (for stills)."""
    rng = np.random.default_rng(seed)
    P = seed_particles(n, rng, cloud=True)
    ts = np.linspace(0.0, t_target, substeps + 1)
    for i in range(substeps):
        P = advect_particles(cv, ts[i], ts[i + 1] - ts[i], P, n_sub=1)
    return P


# --------------------------------------------------------------------------
# axis styling + the reusable scene
# --------------------------------------------------------------------------

def style_axes(ax, tick_fs=7):
    ax.set_facecolor(BG)
    for axis in (ax.xaxis, ax.yaxis, ax.zaxis):
        axis.set_pane_color(_rgba(PANE, 1.0))
        axis._axinfo["grid"].update(color=GRIDC, linewidth=0.4)
    ax.set_xlabel("x", color=MUTED, labelpad=-8)
    ax.set_ylabel("y", color=MUTED, labelpad=-8)
    ax.set_zlabel("z", color=MUTED, labelpad=-8)
    ax.tick_params(colors=MUTED, labelsize=tick_fs, pad=-3)
    ax.set_xlim(-DOMAIN_R, DOMAIN_R)
    ax.set_ylim(-DOMAIN_R, DOMAIN_R)
    ax.set_zlim(-DOMAIN_Z, DOMAIN_Z)


def draw_scene(ax, cv, t, *, azim=-68.0, elev=18.0, zoom=1.0,
               speed_norm=None, show_plane=True, particles=None,
               annot=True, tick_fs=7, lw=2.0, line_alpha=0.95,
               plane_rcount=72, plane_alpha=(0.05, 0.75),
               n_pts=140, step=0.024, core_rings_on=True,
               min_seed_speed=0.18):
    """Draw one full 3D scene at time t onto the 3D axes `ax`.

    The function calls ax.clear() first, so it is safe to call repeatedly
    (animation).  Set ax.set_title(...) *after* calling draw_scene.
    """
    if speed_norm is None:
        speed_norm = SPEED_NORM
    ax.clear()
    ax.view_init(elev=elev, azim=azim)
    ax.set_box_aspect((DOMAIN_R, DOMAIN_R, DOMAIN_Z), zoom=zoom)
    style_axes(ax, tick_fs=tick_fs)

    # -- y = 0 swirl cut-plane, normalised by the current peak swirl.
    #    Per-face alpha ramp: transparent where the field is dead (no
    #    black wall), glowing where the vortex lives. ---------------------
    if show_plane:
        X, Y, Z, S = swirl_plane(cv, t, nx=plane_rcount + 1,
                                 nz=plane_rcount + 1)
        pk = cv.peak_swirl(t)
        S_n = np.clip(S / max(pk, 1e-12), 0.0, 1.0)
        colors = CMAP_SWIRL(S_n)
        colors[..., :3] *= 0.72          # dim the plane so bright lines pop
        a0, a1 = plane_alpha
        colors[..., 3] = a0 + (a1 - a0) * S_n ** 0.85
        ax.plot_surface(X, Y, Z, facecolors=colors, shade=False,
                        rcount=plane_rcount, ccount=plane_rcount,
                        linewidth=0, antialiased=False)

    # -- translucent Gaussian-envelope ellipsoids --------------------------
    for scale, alpha in ((1.9, 0.07), (1.0, 0.14)):
        Xe, Ye, Ze = ellipsoid(cv, t, scale)
        ax.plot_surface(Xe, Ye, Ze, color=ACCENT, alpha=alpha,
                        linewidth=0, shade=False, antialiased=False)

    if core_rings_on:
        for ring in core_rings(cv, t):
            ax.plot(ring[:, 0], ring[:, 1], ring[:, 2], color=ACCENT,
                    lw=1.0, alpha=0.85)

    # -- instantaneous streamlines, gradient-coloured by |u| ---------------
    seeds = build_seeds(cv, t)
    sp0 = speed_cart(cv, seeds[:, 0], seeds[:, 1], seeds[:, 2], t)
    seeds = seeds[sp0 >= min_seed_speed]        # drop dead-zone seeds
    lines = streamlines(cv, t, seeds, n_pts=n_pts, step=step)
    segs, vals = line_segments(lines, cv, t)
    if segs:
        for lw_f, al in ((3.6 * lw, 0.15), (lw, line_alpha)):
            lc = art3d.Line3DCollection(segs, cmap=CMAP_SPEED,
                                        norm=speed_norm, linewidths=lw_f,
                                        alpha=al, capstyle="round")
            lc.set_array(vals)
            ax.add_collection3d(lc)

    # -- tracer particles ---------------------------------------------------
    if particles is not None:
        ps = speed_cart(cv, particles[:, 0], particles[:, 1],
                        particles[:, 2], t)
        ax.scatter(particles[:, 0], particles[:, 1], particles[:, 2],
                   c=ps, cmap=CMAP_SPEED, norm=speed_norm,
                   s=5.0 + 14.0 * np.clip(ps / speed_norm.vmax, 0.0, 1.0),
                   depthshade=False, alpha=0.95, linewidths=0)

    # -- live parameter annotation -----------------------------------------
    if annot:
        txt = (f"t = {t:6.3f} T    s = {cv.s(t):6.3f}\n"
               f"ell/l0 = {cv.ell(t)/cv.p.l0:5.3f}"
               f"    L/L0 = {cv.L(t)/cv.p.L0:5.3f}\n"
               f"V/V0 = {cv.V(t):5.3f}"
               f"    Re_l = {cv.Re(t):5.3f}")
        ax.text2D(0.015, 0.975, txt, transform=ax.transAxes,
                  family="DejaVu Sans Mono", fontsize=8, color=TEXT,
                  va="top", ha="left", linespacing=1.5,
                  bbox=dict(boxstyle="round,pad=0.45", fc="#1E293B",
                            ec="#334155", alpha=0.85))
