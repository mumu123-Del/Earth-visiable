"""
3D visualization of the OpenAI Euler blowup flow.

  fig3d_sheets.png   the packet as a stack of vortex sheets, pivoting about q
  fig3d_base.png     3D streamlines of the base datum u_B,0 of eq. (5.1)
  fig3d_nested.png   the cascade: nested envelopes, each with its own stack
  anim3d_sheets.gif  the stack pivoting and compressing
  sheets3d.html      the same, interactive (plotly), rotate/zoom locally

WHY SHEETS

The leading gradient increment is rank one (eq. 3.13):

    grad w_lead = alpha chi_1 (v tensor m) f'_delta(theta),   theta = k m0 . y

and f'_delta is a spike of height 1/delta at theta = 0 mod 2 pi over a floor of
bounded depth (eq. 3.4).  So the gradient -- hence the vorticity -- is
CONCENTRATED ON THE PLANES theta = 0 mod 2 pi, with weak reverse shear between
them.  The packet is literally a stack of vortex sheets.

Each sheet is a plane with normal m/|m| and the sheets are spaced
2 pi ell/(k|m|) apart.  Since m stays in the (p,n) plane while v ~ V q, the
sheets all CONTAIN the q axis: they pivot about q as m turns from n to p, and
crowd together as |m| = sqrt(1+x^4) grows.  The fluid slides along q, in
alternating directions between neighbouring sheets.

Intersecting a plane with the viewing ball of radius R gives a disk, so each
sheet renders exactly as a flat disk of radius sqrt(R^2 - d^2) at distance d
along m/|m| -- no isosurfacing needed.

VIEW WINDOW, NOT ENVELOPE.  As in flowviz.py: in label coordinates the envelope
is the fixed ball |y| < 1/2, but in physical space it is X(t, that ball), a
sliver enormously elongated along q (the parent shear maps p -> q).  The ball
drawn here is a fixed view window near the origin with O(ell) extent in (p,n).
The crest normal and spacing come from m alone, which is exact.
"""
import os
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter
from mpl_toolkits.mplot3d.art3d import Poly3DCollection, Line3DCollection
from scipy.integrate import solve_ivp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from fields import base_velocity
from amplification import run_stage as ideal_stage

BETA_VIS = 0.25
plt.rcParams.update({"font.size": 9, "axes.titlesize": 10})

# frame: p = e_x, q = e_y, n = e_z
EP, EQ, EN = np.eye(3)


# ------------------------------------------------------------------- geometry
def sheet_normal(x):
    """m/|m| and |m| at scaled time x.  m/s0 = (x^2, eps Q, 1); the eps Q
    component is dropped (it is O(eps) and only tilts the sheets out of the
    (p,n) plane by that much)."""
    m = np.array([x ** 2, 0.0, 1.0])
    return m / np.linalg.norm(m), np.sqrt(1.0 + x ** 4)


def sheet_disks(x, k=20.0, R=0.5, n_poly=72):
    """The vortex sheets inside the viewing ball, as disks.

    Returns (polys, signs, nhat, spacing): polys are (n_poly, 3) vertex arrays,
    signs alternate the slide direction along q between neighbours.
    """
    nhat, mnorm = sheet_normal(x)
    spacing = 2.0 * np.pi / (k * mnorm)          # in units of ell
    # in-plane basis: q is always perpendicular to m (m lies in the (p,n) plane)
    e1 = EQ
    e2 = np.cross(nhat, e1); e2 /= np.linalg.norm(e2)
    ang = np.linspace(0.0, 2.0 * np.pi, n_poly)
    circ = np.cos(ang)[:, None] * e1 + np.sin(ang)[:, None] * e2

    jmax = int(np.floor(R / spacing))
    polys, signs, ds = [], [], []
    for j in range(-jmax, jmax + 1):
        d = j * spacing
        rad = np.sqrt(max(R ** 2 - d ** 2, 0.0))
        if rad < 1e-3:
            continue
        polys.append(d * nhat + rad * circ)
        signs.append(1 if j % 2 == 0 else -1)
        ds.append(d)
    return polys, np.array(signs), nhat, spacing


def _style_3d(ax, R=0.5, lab=True, pad=1.10):
    ax.set_xlim(-R * pad, R * pad); ax.set_ylim(-R * pad, R * pad)
    ax.set_zlim(-R * pad, R * pad)
    try:
        ax.set_box_aspect((1, 1, 1))
    except Exception:
        pass
    ax.set_xticks([]); ax.set_yticks([]); ax.set_zticks([])
    if lab:
        ax.set_xlabel("$p$", labelpad=-12)
        ax.set_ylabel("$q$", labelpad=-12)
        ax.set_zlabel("$n$", labelpad=-12)
    ax.grid(False)
    for a in (ax.xaxis, ax.yaxis, ax.zaxis):
        a.pane.set_alpha(0.04)


def draw_stack(ax, x, k=20.0, R=0.5, alpha=0.55, arrows=True, frame=True):
    """Draw the sheet stack at scaled time x into a 3D axes.

    Colour = slide direction along q: red +q, blue -q.  A single
    Poly3DCollection is used so matplotlib's per-polygon painter sort
    (zsort="average") resolves the depth ordering correctly -- do NOT call
    set_sort_zpos here, that collapses every disk onto one depth.
    """
    polys, signs, nhat, spacing = sheet_disks(x, k=k, R=R)
    cols = [(0.78, 0.15, 0.15) if s > 0 else (0.15, 0.30, 0.75) for s in signs]
    pc = Poly3DCollection(polys, facecolors=cols, edgecolors="none",
                          alpha=alpha, zsort="average")
    ax.add_collection3d(pc)

    if frame:                                   # the wave normal m
        ax.quiver(0, 0, 0, *(0.95 * R * nhat), color="k", lw=2.2,
                  arrow_length_ratio=0.18)
        ax.text(*(1.16 * R * nhat), "$m$", fontsize=12, weight="bold")
    if arrows and len(polys) >= 2:              # the sliding velocity, along q
        for pol, s in zip(polys, signs):
            c = pol.mean(axis=0)
            ax.quiver(*(c - s * 0.19 * R * EQ), *(s * 0.38 * R * EQ),
                      color="0.1", lw=1.5, arrow_length_ratio=0.32)
    return len(polys), spacing, nhat


# =========================================================== the sheet figure
def fig3d_sheets(x_prev=16.0, x_snaps=(0.0, 0.6, 1.2, 2.4), k=20.0):
    beta = x_prev ** -2.0
    r = ideal_stage(beta, x_tar=max(x_snaps) * 1.02 + 0.1)
    Vof = lambda xx: np.interp(xx, r["x"], np.abs(r["V"]))

    n = len(x_snaps)
    fig = plt.figure(figsize=(3.55 * n, 5.0))
    for i, x in enumerate(x_snaps):
        ax = fig.add_subplot(1, n, i + 1, projection="3d")
        nd, sp, nhat = draw_stack(ax, x, k=k, arrows=(i < 2),
                                  alpha=0.55 if i < 3 else 0.40)
        _style_3d(ax)
        ax.view_init(elev=17, azim=-58)
        ax.set_title(f"$x={x:g}$\n{nd} sheets, spacing "
                     f"${sp:.3f}\\,\\ell$\n$|v|\\sim10^{{{np.log10(Vof(x)):.1f}}}$",
                     fontsize=9)
    fig.subplots_adjust(top=0.70, bottom=0.01, left=0.01, right=0.99,
                        wspace=0.02)
    fig.suptitle("The packet is a stack of vortex sheets, all containing the "
                 "$q$ axis.  The parent shear PIVOTS them about $q$ "
                 "(normal $m$: $n\\to p$) and CROWDS them together "
                 "($|m|=\\sqrt{1+x^4}$),\nwhile the sliding along $q$ "
                 "-- red $+q$, blue $-q$, arrows -- is amplified "
                 "exponentially.   Ball = view window, not envelope.",
                 y=0.975, fontsize=9.5)
    out = os.path.join(HERE, "fig3d_sheets.png")
    fig.savefig(out, dpi=140, bbox_inches="tight"); plt.close(fig)
    return out


# ============================================================ the base flow 3D
def _traj(z0, beta, T, n=420):
    rhs = lambda t, z: base_velocity(z.reshape(-1, 3), beta).ravel()
    sol = solve_ivp(rhs, (0, T), np.asarray(z0, dtype=float), method="RK45",
                    rtol=1e-9, atol=1e-11, dense_output=True, max_step=0.05)
    tt = np.linspace(0, sol.t[-1], n)
    return sol.sol(tt).T


def fig3d_base(beta=BETA_VIS, T=3.2, t_def=2.5):
    """(a) 3D streamlines of u_B,0.   (b) a material sphere being sheared.

    Seeds must satisfy |a| < 2 (outside that u_B,0 is identically zero) and
    a_q != 0 (on a_q = 0 the core field L_B a vanishes, since L_B p = L_B n = 0).
    """
    fig = plt.figure(figsize=(11.8, 5.4))

    # ---- (a) streamlines ---------------------------------------------------
    ax = fig.add_subplot(1, 2, 1, projection="3d")
    segs, spds = [], []
    for aq in (-1.2, -0.8, -0.4, 0.4, 0.8, 1.2):
        for an in (-0.5, 0.0, 0.5):
            z0 = np.array([-1.1, aq, an])
            if np.linalg.norm(z0) >= 1.9:
                continue
            Z = _traj(z0, beta, T)
            sp = np.linalg.norm(base_velocity(Z, beta), axis=-1)
            segs.append(np.stack([Z[:-1], Z[1:]], axis=1))
            spds.append(0.5 * (sp[:-1] + sp[1:]))
    lc = Line3DCollection(np.concatenate(segs), array=np.concatenate(spds),
                          cmap="viridis", lw=1.0)
    ax.add_collection3d(lc)
    u, v = np.mgrid[0:2 * np.pi:44j, 0:np.pi:22j]
    for R, al in ((1.0, 0.11), (2.0, 0.045)):
        ax.plot_surface(R * np.cos(u) * np.sin(v), R * np.sin(u) * np.sin(v),
                        R * np.cos(v), color="r", alpha=al, linewidth=0,
                        shade=False)
    for a_, lim in zip("xyz", (2.2, 2.2, 2.2)):
        getattr(ax, f"set_{a_}lim")(-lim, lim)
    try:
        ax.set_box_aspect((1, 1, 1))
    except Exception:
        pass
    ax.set_xlabel("$a_p$"); ax.set_ylabel("$a_q$"); ax.set_zlabel("$a_n$")
    ax.view_init(elev=20, azim=-62)
    ax.set_title("(a) $u_{B,0}$ streamlines: straight shear in the core,\n"
                 "bending inside $r{=}2$ (shells at $r{=}1,2$).  "
                 "Speed $\\propto a_q$", fontsize=9.5)
    plt.colorbar(lc, ax=ax, label="$|u_{B,0}|$", fraction=.032, pad=.10)

    # ---- (b) a material sphere -> ellipsoid  (this IS F = grad_a X) --------
    ax = fig.add_subplot(1, 2, 2, projection="3d")
    th, ph = np.mgrid[0:2 * np.pi:56j, 0:np.pi:28j]
    R0 = 0.75
    S0 = np.stack([R0 * np.cos(th) * np.sin(ph), R0 * np.sin(th) * np.sin(ph),
                   R0 * np.cos(ph)], axis=-1)
    flat = S0.reshape(-1, 3)
    rhs = lambda t, Y: base_velocity(Y.reshape(-1, 3), beta).ravel()
    sol = solve_ivp(rhs, (0, t_def), flat.ravel(), method="RK45",
                    rtol=1e-9, atol=1e-11)
    Zg = sol.y[:, -1].reshape(S0.shape)
    ax.plot_wireframe(S0[..., 0], S0[..., 1], S0[..., 2], color="0.45",
                      lw=0.35, rstride=4, cstride=3)
    ax.plot_surface(Zg[..., 0], Zg[..., 1], Zg[..., 2], color="C3",
                    alpha=0.45, linewidth=0, shade=True)

    # F = grad_a X at the origin, by central differences of the flow map
    hh = 1e-4
    cols = []
    for j in range(3):
        e = np.zeros(3); e[j] = hh
        sp_ = solve_ivp(rhs, (0, t_def), e.copy(), method="RK45",
                        rtol=1e-11, atol=1e-13).y[:, -1]
        sm_ = solve_ivp(rhs, (0, t_def), -e.copy(), method="RK45",
                        rtol=1e-11, atol=1e-13).y[:, -1]
        cols.append((sp_ - sm_) / (2 * hh))
    F = np.column_stack(cols)
    sv = np.linalg.svd(F, compute_uv=False)
    ax.text2D(0.0, 0.085,
              f"$F$ at origin, $t={t_def}$:  $\\sigma="
              f"({sv[0]:.2f}, {sv[1]:.2f}, {sv[2]:.2f})$\n"
              f"$\\det F={np.linalg.det(F):.6f}$ (volume preserved)",
              transform=ax.transAxes, fontsize=8)
    for a_ in "xyz":
        getattr(ax, f"set_{a_}lim")(-2.0, 2.0)
    try:
        ax.set_box_aspect((1, 1, 1))
    except Exception:
        pass
    ax.set_xlabel("$a_p$"); ax.set_ylabel("$a_q$"); ax.set_zlabel("$a_n$")
    ax.view_init(elev=20, azim=-62)
    ax.set_title(f"(b) a material sphere (grey wireframe) advected to "
                 f"$t={t_def}$\n(red).  This deformation IS $F=\\nabla_aX$; "
                 "$m=F^{-T}m_0$\nis exactly why the wave normal turns",
                 fontsize=9.5)

    fig.tight_layout()
    out = os.path.join(HERE, "fig3d_base.png")
    fig.savefig(out, dpi=140, bbox_inches="tight"); plt.close(fig)
    return out


# ============================================================ nested cascade
def fig3d_nested(x_at=1.2, ks=(9.0, 40.0, 180.0), shrink=3.0):
    """The cascade, two ways.

    (a-c) each stage in ITS OWN units y = a/ell_j, so the box is always
    |y| < 1/2.  The number of sheets in the box is k_j |m|/(2 pi) -- it depends
    on k_j ALONE, not on ell_j -- so it grows stage over stage.
    (d) the same stages in common physical units, where the boxes nest as
    ell_j shrinks and the inner ones become invisible.

    Real ratios are ell_{j+1}/ell_j = exp(-x_j/j^{7/2}) and
    k_{j+1}/k_j = exp(x_j/j^2); these are drawable stand-ins.
    """
    n = len(ks)
    fig = plt.figure(figsize=(3.4 * (n + 1), 4.6))
    for i, k in enumerate(ks):
        ax = fig.add_subplot(1, n + 1, i + 1, projection="3d")
        nd, sp, _ = draw_stack(ax, x_at, k=k, R=0.5, alpha=0.5, arrows=False)
        _style_3d(ax, R=0.5)
        ax.view_init(elev=17, azim=-58)
        ax.set_title(f"stage $j{'+' + str(i) if i else ''}$ in its own units\n"
                     f"$k={k:.0f}$: {nd} sheets in $|y|<1/2$", fontsize=9)

    # all stages in common physical units
    ax = fig.add_subplot(1, n + 1, n + 1, projection="3d")
    for i, k in enumerate(ks):
        R = 0.5 / shrink ** i
        polys, signs, nhat, sp = sheet_disks(x_at, k=k, R=R)
        cols = [(0.78, 0.15, 0.15) if sg > 0 else (0.15, 0.30, 0.75)
                for sg in signs]
        pc = Poly3DCollection(polys, facecolors=cols, edgecolors="none",
                              alpha=0.22 + 0.3 * i, zsort="average")
        pc.set_sort_zpos(float(-i))   # separate collections DO need this
        ax.add_collection3d(pc)
    _style_3d(ax, R=0.5)
    ax.view_init(elev=17, azim=-58)
    ax.set_title(f"all stages, common units\n"
                 f"$\\ell_{{j+1}}/\\ell_j=1/{shrink:.0f}$ here; really "
                 f"$e^{{-x_j/j^{{7/2}}}}$", fontsize=9)

    fig.subplots_adjust(top=0.72, bottom=0.01, left=0.01, right=0.99,
                        wspace=0.02)
    fig.suptitle("The cascade: each stage repeats the same sheet geometry in "
                 "its own box, but with FAR more sheets in it (left three), "
                 "while the boxes themselves\nnest down to nothing (right).  "
                 "That is why no single resolution can hold two consecutive "
                 "stages.", y=0.975, fontsize=9.5)
    out = os.path.join(HERE, "fig3d_nested.png")
    fig.savefig(out, dpi=140, bbox_inches="tight"); plt.close(fig)
    return out


# ================================================================= animation
def anim3d_sheets(x_prev=16.0, x_max=2.4, n_frames=90, k=20.0, spin=45.0):
    beta = x_prev ** -2.0
    r = ideal_stage(beta, x_tar=x_max * 1.02 + 0.1)
    Vof = lambda xx: np.interp(xx, r["x"], np.abs(r["V"]))
    xs = np.linspace(0.0, x_max, n_frames)

    fig = plt.figure(figsize=(6.4, 6.0))
    ax = fig.add_subplot(111, projection="3d")
    fig.subplots_adjust(left=0.0, right=1.0, top=0.90, bottom=0.0)

    def upd(i):
        ax.clear()
        x = xs[i]
        nd, sp, nhat = draw_stack(ax, x, k=k)
        _style_3d(ax)
        ax.view_init(elev=17, azim=-58 + spin * i / max(n_frames - 1, 1))
        ax.set_title(f"$x={x:.2f}$    {nd} sheets    spacing "
                     f"${sp:.3f}\\,\\ell$\n"
                     f"$|m|={np.sqrt(1+x**4):.2f}$    "
                     f"$|v|\\sim10^{{{np.log10(Vof(x)):.1f}}}$", fontsize=13)
        return []

    out = os.path.join(HERE, "anim3d_sheets.gif")
    FuncAnimation(fig, upd, frames=n_frames, blit=False).save(
        out, writer=PillowWriter(fps=15), dpi=104)
    plt.close(fig)
    return out


# ============================================== interactive plotly (optional)
def html3d_sheets(x_snaps=None, k=20.0, R=0.5):
    """Self-contained interactive HTML: a slider over x, rotate/zoom locally."""
    try:
        import plotly.graph_objects as go
    except ImportError:
        return None
    if x_snaps is None:
        x_snaps = np.round(np.linspace(0.0, 2.4, 13), 2)
    ang = np.linspace(0, 2 * np.pi, 60)
    frames, first = [], None
    for x in x_snaps:
        polys, signs, nhat, sp = sheet_disks(x, k=k, R=R, n_poly=60)
        data = []
        for pol, s in zip(polys, signs):
            data.append(go.Mesh3d(
                x=pol[:, 0], y=pol[:, 1], z=pol[:, 2],
                i=[0] * (len(ang) - 2), j=list(range(1, len(ang) - 1)),
                k=list(range(2, len(ang))),
                color="#c62828" if s > 0 else "#2743bf", opacity=0.55,
                flatshading=True, hoverinfo="skip", showscale=False))
        data.append(go.Scatter3d(
            x=[0, nhat[0] * R], y=[0, nhat[1] * R], z=[0, nhat[2] * R],
            mode="lines+text", line=dict(color="black", width=7),
            text=["", "m"], textposition="top center", hoverinfo="skip"))
        frames.append(go.Frame(data=data, name=f"{x:g}"))
        if first is None:
            first = data
    fig = go.Figure(data=first, frames=frames)
    fig.update_layout(
        title="Vortex-sheet stack pivoting about q  (drag to rotate)",
        scene=dict(xaxis_title="p", yaxis_title="q", zaxis_title="n",
                   aspectmode="cube",
                   xaxis=dict(range=[-R, R]), yaxis=dict(range=[-R, R]),
                   zaxis=dict(range=[-R, R])),
        sliders=[dict(active=0, currentvalue=dict(prefix="x = "),
                      steps=[dict(method="animate", label=f"{x:g}",
                                  args=[[f"{x:g}"],
                                        dict(mode="immediate",
                                             frame=dict(duration=0,
                                                        redraw=True))])
                             for x in x_snaps])],
        showlegend=False, margin=dict(l=0, r=0, t=44, b=0))
    out = os.path.join(HERE, "sheets3d.html")
    fig.write_html(out, include_plotlyjs=True, full_html=True)
    return out


if __name__ == "__main__":
    print(__doc__.split("WHY SHEETS")[0])
    for f in (fig3d_sheets, fig3d_base, fig3d_nested, anim3d_sheets,
              html3d_sheets):
        p = f()
        print("wrote", p if p else f"(skipped {f.__name__}: plotly missing)")
