"""
make_3d_interactive.py
======================

Self-contained INTERACTIVE 3D view of the concentrating vortex at the
snapshot t = 0.60 T (same instant as the hero still), rendered with
plotly and exported as a single offline HTML file.

Contents
--------
* two vorticity-magnitude isosurfaces |w| (inner shell near the axis,
  outer shell at the core edge),
* the y = 0 swirl cut-plane |u_theta| / u_theta_max,
* 3D streamlines coloured by local speed |u| (RK4 integration),
* translucent core-scale envelope ellipsoids (semi-axes ell, ell, L).

Rotate / zoom / hover in any browser; no internet or server required.

Output: figures/vortex_3d_interactive.html
"""

import os
import sys

import numpy as np
import plotly.graph_objects as go

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vortex_model import ConcentratingVortex
import vortex_3d_scene as sc

HERE = os.path.dirname(os.path.abspath(__file__))
FIGDIR = os.path.join(HERE, "figures")
os.makedirs(FIGDIR, exist_ok=True)

cv = ConcentratingVortex()
t = 0.60

ell, L, V, A = cv.ell(t), cv.L(t), cv.V(t), cv.A(t)

# ---------------------------------------------------------------------------
# volumetric grid: vorticity magnitude |w|
# ---------------------------------------------------------------------------
nx = ny = 46
nz = 54
x = np.linspace(-0.75, 0.75, nx)
y = np.linspace(-0.75, 0.75, ny)
z = np.linspace(-1.6, 1.6, nz)
X, Y, Z = np.meshgrid(x, y, z, indexing="ij")

R = np.maximum(np.sqrt(X ** 2 + Y ** 2), 1e-12)
w_r, w_th, w_z = cv.vorticity_cyl(R, Z, t)
Wx = w_r * X / R - w_th * Y / R
Wy = w_r * Y / R + w_th * X / R
Wm = np.sqrt(Wx ** 2 + Wy ** 2 + w_z ** 2)
print(f"|w| range on grid: {Wm.min():.3f} .. {Wm.max():.3f}")

# compact export: one trace carrying BOTH shells (plotly places
# surface_count surfaces evenly between isomin and isomax), values
# rounded to keep the HTML small
Wm_e = np.round(Wm, 1)


def isosurface(lo, hi, count, opacity, name):
    return go.Isosurface(
        x=np.round(X, 3).ravel(), y=np.round(Y, 3).ravel(),
        z=np.round(Z, 3).ravel(), value=Wm_e.ravel(),
        isomin=lo, isomax=hi, surface_count=count,
        colorscale=[[0, "#31688e"], [1, "#fde725"]], showscale=False,
        opacity=opacity, name=name, legendgroup=name,
        caps=dict(x_show=False, y_show=False, z_show=False),
        hovertemplate=name + " |w| = %{value:.2f}<extra></extra>",
    )


# ---------------------------------------------------------------------------
# y = 0 swirl cut-plane
# ---------------------------------------------------------------------------
Xp, Yp, Zp, S = sc.swirl_plane(cv, t, nx=90, nz=110, r_span=0.9, z_span=2.0)
S_n = S / cv.peak_swirl(t)
# magma stops with a RISING alpha ramp: transparent where the field is
# dead (no black wall), glowing at the core
PLANE_SCALE = [
    [0.00, "rgba(0,0,4,0.05)"],
    [0.25, "rgba(64,9,98,0.38)"],
    [0.50, "rgba(180,50,80,0.62)"],
    [0.75, "rgba(248,149,90,0.82)"],
    [1.00, "rgba(252,253,191,0.95)"],
]
plane = go.Surface(
    x=Xp, y=Yp, z=Zp, surfacecolor=S_n,
    colorscale=PLANE_SCALE, cmin=0, cmax=1, opacity=1.0, showscale=True,
    colorbar=dict(title="|u\u03b8|/max", x=0.02, len=0.35, thickness=12,
                  tickfont=dict(color="#94A3B8", size=10),
                  title_font=dict(color="#F1F5F9", size=11)),
    name="swirl cut-plane (y = 0)",
    hovertemplate="y=0 plane | |u\u0389|/max = %{surfacecolor:.2f}<extra></extra>",
)

# ---------------------------------------------------------------------------
# core-scale envelope ellipsoids (translucent, cyan)
# ---------------------------------------------------------------------------
def ellipsoid_surface(scale, opacity, name):
    Xe, Ye, Ze = sc.ellipsoid(cv, t, scale, n_th=72, n_ph=36)
    return go.Surface(
        x=Xe, y=Ye, z=Ze,
        colorscale=[[0, "#22D3EE"], [1, "#22D3EE"]],
        opacity=opacity, showscale=False, name=name, showlegend=True,
        hoverinfo="skip",
    )


# ---------------------------------------------------------------------------
# streamlines coloured by |u|
# ---------------------------------------------------------------------------
seeds = sc.build_seeds(cv, t)
sp0 = sc.speed_cart(cv, seeds[:, 0], seeds[:, 1], seeds[:, 2], t)
seeds = seeds[sp0 >= 0.15]
lines = sc.streamlines(cv, t, seeds, n_pts=240, step=0.024)

line_traces = []
for i, ln in enumerate(lines):
    if len(ln) < 8:
        continue
    spd = sc.speed_cart(cv, ln[:, 0], ln[:, 1], ln[:, 2], t)
    line_traces.append(go.Scatter3d(
        x=ln[:, 0], y=ln[:, 1], z=ln[:, 2], mode="lines",
        line=dict(color=spd, colorscale="Viridis", cmin=0.08, cmax=1.15,
                  width=5),
        name="streamlines" if i == 0 else None,
        legendgroup="sl", showlegend=(i == 0),
        hovertemplate="streamline | |u| = %{customdata:.2f}<extra></extra>",
        customdata=spd,
    ))

# ---------------------------------------------------------------------------
# layout (dark theme)
# ---------------------------------------------------------------------------
fig = go.Figure(data=[
    isosurface(3.4, 10.8, 2, 0.34, "|w| isosurfaces"),
    plane,
    ellipsoid_surface(1.9, 0.06, "envelope 1.9\u00b7(\u2113, \u2113, L)"),
    ellipsoid_surface(1.0, 0.14, "core scale (\u2113, \u2113, L)"),
] + line_traces)

fig.update_layout(
    title=dict(
        text=("Concentrating vortex \u2014 interactive 3D view at "
              "t = 0.60 T<br><sup>exact solution of the forced 3D "
              "Navier\u2013Stokes equations \u00b7 drag to rotate, scroll "
              "to zoom</sup>"),
        font=dict(color="#F1F5F9", size=20),
        x=0.5, xanchor="center",
    ),
    paper_bgcolor="#0F172A",
    plot_bgcolor="#0F172A",
    font=dict(color="#F1F5F9", family="Inter, DejaVu Sans, sans-serif"),
    width=1150, height=900,
    margin=dict(l=10, r=10, t=90, b=10),
    legend=dict(font=dict(size=11, color="#F1F5F9"),
                bgcolor="rgba(30,41,59,0.7)",
                bordercolor="#334155", borderwidth=1),
    scene=dict(
        aspectmode="manual",
        aspectratio=dict(x=1, y=1, z=1.35),
        camera=dict(eye=dict(x=1.55, y=-1.05, z=0.62)),
        xaxis=dict(title="x", range=[-1.9, 1.9],
                   backgroundcolor="#132036", gridcolor="#243447",
                   zerolinecolor="#334155",
                   tickfont=dict(color="#94A3B8", size=10)),
        yaxis=dict(title="y", range=[-1.9, 1.9],
                   backgroundcolor="#132036", gridcolor="#243447",
                   zerolinecolor="#334155",
                   tickfont=dict(color="#94A3B8", size=10)),
        zaxis=dict(title="z", range=[-2.6, 2.6],
                   backgroundcolor="#132036", gridcolor="#243447",
                   zerolinecolor="#334155",
                   tickfont=dict(color="#94A3B8", size=10)),
    ),
)

out = os.path.join(FIGDIR, "vortex_3d_interactive.html")
fig.write_html(out, include_plotlyjs=True, full_html=True,
               config={"displaylogo": False, "scrollZoom": True,
                       "responsive": True})
size_mb = os.path.getsize(out) / 1e6
print(f"saved {out}  ({size_mb:.1f} MB)")
