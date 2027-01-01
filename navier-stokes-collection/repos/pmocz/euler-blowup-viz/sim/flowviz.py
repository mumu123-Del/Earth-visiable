"""
Visualization of the OpenAI Euler blowup flow.  Writes three figures and a GIF.

  fig_flow.png           the real fields: base datum (5.1), profile (3.4), packet (2.4)
  fig_amplification.png  the mechanism: wave crests rotating + compressing, |v| growing
  fig_cascade.png        the blowup: nested initial datum, and the (T-t)^-2 rate
  anim_amplification.gif animation of the amplifying wave

GEOMETRY OF THE WAVE (the thing actually being visualized)

The phase is Phi = k m0 . y, frozen in particle labels.  Its physical gradient
is (k/ell) m with m = F^{-T} m0  (this is the sign that makes m_dot = -M^T m;
the PDF's text layer drops it).  So in physical space:

    crest normal   ~  m/|m|,     crest spacing = 2 pi ell/(k |m|)

In the moving frame, m/s0 = (P, eps Q, N) = (x^2, -2 eps sqrt(beta) x, 1), so
the normal turns from n (x=0) toward p (x large) and |m| = sqrt(1+x^4) grows:
the crests ROTATE BY 90 DEGREES AND COMPRESS.  Meanwhile v = (eps U, V, eps W)
is dominated by its q component, i.e. the fluid velocity in the wave points
ALONG q, out of the (p,n) plane.

So the flow is a stack of shear sheets -- normal in the (p,n) plane, sliding
past each other along q -- which the parent shear tilts, squeezes, and
exponentially accelerates.  The resulting gradient alpha chi_1 (v tensor m)
f'_delta is a rank-one shear q2 tensor p2 in the NEW frame: the next stage's
amplifier, rotated.

The parent shear h q p^T also stretches the packet envelope: in physical space
the support is X(t, {|y|<1/2}), a sliver enormously elongated along q, since
h q p^T maps p -> q.  The plots therefore show a fixed VIEW WINDOW near the
origin, whose (p,n) extent is O(ell) -- not the envelope itself.  Nothing about
the crest geometry depends on this: the normal and the spacing come from m
alone, which the ODE gives exactly.
"""
import os
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter
from matplotlib.colors import LogNorm
from matplotlib.patches import Circle
from mpmath import log as mlog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from fields import (L_B, base_velocity, base_velocity_gradient, chi_1,
                    f_delta, packet_velocity)
from amplification import run_stage as ideal_stage
from scales import ladder, min_x0_for_monotone_shear

BETA_VIS = 0.25          # = x0^{-2} with x0 = 2; the real x0 is astronomical
plt.rcParams.update({"font.size": 9, "axes.titlesize": 10})


# ============================================================ figure 1: fields
def fig_flow():
    fig = plt.figure(figsize=(12.5, 8.6))
    gs = fig.add_gridspec(2, 2, hspace=0.30, wspace=0.24)

    # ---- (a) the base datum in the (p,q) plane -----------------------------
    ax = fig.add_subplot(gs[0, 0])
    g = np.linspace(-2.4, 2.4, 260)
    P, Q = np.meshgrid(g, g)
    pts = np.stack([P, Q, np.zeros_like(P)], axis=-1)
    U = base_velocity(pts, BETA_VIS)
    spd = np.linalg.norm(U, axis=-1)
    im = ax.pcolormesh(P, Q, spd, cmap="viridis", shading="auto")
    ax.streamplot(P, Q, U[..., 0], U[..., 1], color="w", density=1.15,
                  linewidth=0.6, arrowsize=0.7)
    for r, ls in ((1.0, "-"), (2.0, "--")):
        ax.add_patch(Circle((0, 0), r, fill=False, ec="r", ls=ls, lw=1.1))
    ax.set_xlabel("$a_p$"); ax.set_ylabel("$a_q$"); ax.set_aspect("equal")
    ax.set_title("(a) base datum $u_{B,0}=\\mathrm{curl}(-\\frac{1}{3}\\chi_B\\,"
                 "a\\times L_Ba)$, $(p,q)$ slice\n"
                 "$=L_Ba$ inside $r{=}1$ (solid), zero outside $r{=}2$ (dashed)")
    plt.colorbar(im, ax=ax, label="$|u_{B,0}|$", fraction=.046)

    # ---- (b) its vorticity -------------------------------------------------
    ax = fig.add_subplot(gs[0, 1])
    G = base_velocity_gradient(pts, BETA_VIS, h=1e-5)
    w = np.stack([G[..., 2, 1] - G[..., 1, 2],
                  G[..., 0, 2] - G[..., 2, 0],
                  G[..., 1, 0] - G[..., 0, 1]], axis=-1)
    wn = np.linalg.norm(w, axis=-1)
    im = ax.pcolormesh(P, Q, wn, cmap="magma", shading="auto",
                       norm=LogNorm(vmin=1e-2, vmax=wn.max()))
    for r, ls in ((1.0, "-"), (2.0, "--")):
        ax.add_patch(Circle((0, 0), r, fill=False, ec="c", ls=ls, lw=1.1))
    ax.set_xlabel("$a_p$"); ax.set_ylabel("$a_q$"); ax.set_aspect("equal")
    ax.set_title("(b) $|\\omega_{B,0}|$: a localized shear layer.\n"
                 "$\\omega=(\\beta,0,-1)$ where $\\chi_B=1$ -- uniform, along $-n$")
    plt.colorbar(im, ax=ax, label="$|\\mathrm{curl}\\,u_{B,0}|$", fraction=.046)

    # ---- (c) the profile f_delta ------------------------------------------
    ax = fig.add_subplot(gs[1, 0])
    th = np.linspace(-np.pi, np.pi, 6000)
    for d, c in ((0.30, "C0"), (0.15, "C1"), (0.05, "C3")):
        ax.plot(th, f_delta(th, d, deriv=1), c, lw=1.3,
                label=f"$f'_\\delta$, $\\delta={d}$")
    ax.plot(th, f_delta(th, 0.15), "k--", lw=1.2, label="$f_\\delta$, $\\delta=0.15$")
    ax.axhline(0, color="0.5", lw=.6)
    ax.set_yscale("symlog", linthresh=1.0)
    ax.set_xlabel("$\\theta$"); ax.set_ylabel("$f_\\delta,\\ f'_\\delta$")
    ax.set_title("(c) profile of eq. (3.4): $f'_\\delta(0)=1/\\delta$ but "
                 "$f'_\\delta\\geq -C$.\nTall narrow spike, shallow bounded floor "
                 "$\\Rightarrow$ pressure cost stays summable")
    ax.legend(fontsize=7.5, ncol=2); ax.grid(alpha=.3)

    # ---- (d) the packet: small velocity, large gradient -------------------
    ax = fig.add_subplot(gs[1, 1])
    ell, k, alpha, delta = 1.0, 60.0, 1.0, 0.15
    m0, v = np.array([0., 0., 1.]), np.array([0., 1., 0.])   # m0 = n, v = q
    s = np.linspace(-0.6, 0.6, 40001)
    a = np.stack([np.zeros_like(s), np.zeros_like(s), s], axis=-1)
    wq = packet_velocity(a, ell, k, alpha, delta, m0, v)[:, 1]
    dwq = np.gradient(wq, s)
    ax.plot(s, wq, "C0", lw=1.0, label="$w_q$  (velocity)")
    ax.plot(s, chi_1(np.abs(s) / ell) * (ell * alpha / k) / delta, "C0:", lw=.9,
            label="envelope $\\pm(\\ell\\alpha/k)\\chi_1/\\delta$")
    ax.plot(s, -chi_1(np.abs(s) / ell) * (ell * alpha / k) / delta, "C0:", lw=.9)
    ax.set_xlabel("$a_n$  (along the phase normal $m_0=n$)")
    ax.set_ylabel("$w_q$", color="C0"); ax.tick_params(axis="y", labelcolor="C0")
    ax2 = ax.twinx()
    ax2.plot(s, dwq, "C3", lw=.7, alpha=.8, label="$\\partial_n w_q$  (gradient)")
    ax2.set_ylabel("$\\partial_n w_q$", color="C3")
    ax2.tick_params(axis="y", labelcolor="C3")
    ax.set_title(f"(d) packet at $t=0$, $k={k:.0f}$: velocity vs gradient\n"
                 f"$\\max|w_q|={np.abs(wq).max():.3g}$ but "
                 f"$\\max|\\partial_n w_q|={np.abs(dwq).max():.3g}$ "
                 f"(ratio $\\approx{np.abs(dwq).max()/np.abs(wq).max():.0f}$)")
    h1, l1 = ax.get_legend_handles_labels(); h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, fontsize=7.5, loc="upper left")
    ax.grid(alpha=.3)

    out = os.path.join(HERE, "fig_flow.png")
    fig.savefig(out, dpi=135, bbox_inches="tight"); plt.close(fig)
    return out


# ==================================================== the amplifying wave field
def wave_slice(x, beta, V, n_pix=340, half=0.62, k=26.0, delta=0.15):
    """q-velocity of the wave in the (p,n) plane at scaled time x.

    PHYSICAL space near the origin, in units of ell: the phase is
    (k/ell) m . z, so the crest normal is m/|m| ~ (x^2, 0, 1)/sqrt(1+x^4) and
    the spacing is 2 pi ell/(k|m|) with |m| = sqrt(1+x^4).  Both the rotation
    and the compression come straight out of m.

    CAVEAT the dashed circle is a VIEW WINDOW, not the packet envelope.  In
    label coordinates the envelope is the fixed ball |y| < 1/2, but in physical
    space it is X(t, that ball) -- and the parent shear h q p^T maps p -> q, so
    the physical envelope is a sliver enormously elongated along q.  Its (p,n)
    cross-section through the origin stays O(ell), which is the window drawn.
    The radial taper applied below is cosmetic (it fades the window edge).

    Colour is normalized per frame -- the true amplitude spans e^{b x_prev} and
    is reported separately.
    """
    gp = np.linspace(-half, half, n_pix)
    Yp, Yn = np.meshgrid(gp, gp)
    m = np.array([x ** 2, 1.0])                 # (p, n) components of m
    phase = k * (m[0] * Yp + m[1] * Yn)         # = (k/ell) m . z
    env = chi_1(np.sqrt(Yp ** 2 + Yn ** 2))
    return Yp, Yn, env * f_delta(phase, delta), m / np.linalg.norm(m)


def fig_amplification(x_prev=16.0, x_snaps=(0.0, 0.5, 1.0, 2.0, 4.0)):
    beta = x_prev ** -2.0
    r = ideal_stage(beta, x_tar=max(x_snaps) * 1.02 + 0.1)
    Vof = lambda xx: np.interp(xx, r["x"], np.abs(r["V"]))

    n = len(x_snaps)
    fig, axs = plt.subplots(1, n + 1, figsize=(3.0 * (n + 1), 3.5),
                            gridspec_kw=dict(wspace=0.22))
    vmax = None
    for i, x in enumerate(x_snaps):
        ax = axs[i]
        Yp, Yn, F, nrm = wave_slice(x, beta, Vof(x))
        vmax = np.abs(F).max()
        ax.pcolormesh(Yp, Yn, F, cmap="RdBu_r", vmin=-vmax, vmax=vmax,
                      shading="auto", rasterized=True)
        ax.add_patch(Circle((0, 0), 0.5, fill=False, ec="k", lw=1.0, ls="--"))
        ax.annotate("", xy=(0.42 * nrm[0], 0.42 * nrm[1]), xytext=(0, 0),
                    arrowprops=dict(arrowstyle="-|>", color="k", lw=1.8))
        ax.text(0.44 * nrm[0], 0.44 * nrm[1], "$m$", fontsize=11, weight="bold")
        ax.set_xlim(-0.62, 0.62); ax.set_ylim(-0.62, 0.62)
        ax.set_aspect("equal"); ax.set_xticks([]); ax.set_yticks([])
        ax.set_xlabel("$z_p/\\ell$")
        if i == 0:
            ax.set_ylabel("$z_n/\\ell$")
        ax.set_title(f"$x={x:g}$\n$|v|\\sim10^{{{np.log10(Vof(x)):.1f}}}$, "
                     f"$|m|={np.sqrt(1+x**4):.1f}$")
    # growth curve
    ax = axs[n]
    ax.yaxis.set_label_position("right"); ax.yaxis.tick_right()
    ax.semilogy(r["x"], np.abs(r["V"]), "C3", lw=1.6)
    for x in x_snaps:
        ax.plot(x, Vof(x), "ko", ms=4)
    ax.axvline(1.0, color="k", ls=":", lw=1)
    ax.set_xlabel("$x=\\sqrt{\\beta}\\,\\tau$"); ax.set_ylabel("$|v|$")
    ax.set_title(f"$x_{{prev}}={x_prev:g}$, $\\beta=x_{{prev}}^{{-2}}$\n"
                 "growth ends at $x=1$")
    ax.grid(alpha=.3)
    fig.suptitle("Shear sheets normal to $m$, sliding along $q$ (out of plane): "
                 "the parent shear rotates $m$ from $n$ to $p$, compresses the "
                 "crests ($|m|=\\sqrt{1+x^4}$), and amplifies $|v|$ "
                 "exponentially.  Colour normalized per panel; dashed circle is a "
                 "view window, not the envelope.", y=1.09,
                 fontsize=10)
    out = os.path.join(HERE, "fig_amplification.png")
    fig.savefig(out, dpi=135, bbox_inches="tight"); plt.close(fig)
    return out


# ================================================== figure 3: the whole cascade
def fig_cascade():
    """The cascade: scale nesting, the velocity/gradient scissors, the rate."""
    fig, axs = plt.subplots(1, 3, figsize=(15.0, 4.3),
                            gridspec_kw=dict(wspace=0.30))

    # ---- (a) scale nesting, each packet normalized to unit amplitude -------
    # Near the origin the base velocity is L_B a, lying in span(p,n), while
    # every packet velocity is v = q.  So u_q isolates the packets exactly.
    ax = axs[0]
    ells = [0.55, 0.55 / 6, 0.55 / 36]
    ks = [14.0, 34.0, 82.0]          # drawable stand-ins; see the title
    m0, v = np.array([0., 0., 1.]), np.array([0., 1., 0.])
    for i, (ell, k) in enumerate(zip(ells, ks)):
        t = np.linspace(-0.62 * ell, 0.62 * ell, 400001)
        a = np.stack([np.zeros_like(t), np.zeros_like(t), t], axis=-1)
        w = packet_velocity(a, ell, k, 1.0, 0.15, m0, v)[:, 1]
        w = w / np.abs(w).max()
        ax.plot(t / ell, w - 2.6 * i, "k", lw=0.5)
        ax.text(-0.60, 1.15 - 2.6 * i,
                f"stage $j{'+' + str(i) if i else ''}$:  "
                f"$\\ell={ell:.3g}$,  $k/\\ell={k/ell:.0f}$",
                fontsize=8, color="C3")
    ax.set_xlabel("$a_n/\\ell_j$   (rescaled by each packet's own length)")
    ax.set_yticks([]); ax.set_ylabel("$u_q$, each normalized to unit amplitude")
    ax.set_title("(a) scale nesting: same envelope, ever more oscillations,\n"
                 "in an ever smaller box $|a|\\leq \\ell_j/2$   (drawable"
                 " stand-in $k$'s; the real\n"
                 "ratios $\\ell_{j+1}/\\ell_j$, $k_{j+1}/k_j$ are astronomical)")
    ax.grid(alpha=.3, axis="x")

    # ---- (b) the scissors: velocity down, gradient up ---------------------
    ax = axs[1]
    rows, info = ladder(min_x0_for_monotone_shear(5), J=5, jmax=11)
    j = np.array([r["j"] for r in rows])
    # gradient at the target ~ h_j;  initial velocity increment ~ eq. (6.1) at m=0
    lg_grad = np.array([float(r["logh"] / mlog(10)) for r in rows])
    lg_vel = np.array([float(-info["b"] * r["x_prev"] / mlog(10)) for r in rows])
    ax.plot(j, lg_grad, "o-", color="C3", ms=6,
            label="$\\log_{10}\\|\\nabla U_j(t_j)\\|\\sim\\log_{10}h_j$")
    ax.plot(j, lg_vel, "s-", color="C0", ms=6,
            label="$\\log_{10}\\|U_j(0)-U_{j-1}(0)\\|_{L^2}$")
    ax.axhline(0, color="0.5", lw=.7)
    ax.set_yscale("symlog", linthresh=10.0)
    ax.set_xlabel("stage $j$"); ax.set_ylabel("$\\log_{10}$ of the quantity")
    ax.set_title("(b) the scissors that make the theorem work:\n"
                 "gradients diverge, initial increments stay summable")
    ax.legend(fontsize=8, loc="center left"); ax.grid(alpha=.3)

    # ---- (c) the rate ------------------------------------------------------
    ax = axs[2]
    lh = np.array([float(r["logh"] / mlog(10)) for r in rows[:-1]])
    lgap = np.array([float(n["logdt"] / mlog(10)) for n in rows[1:]])
    ax.plot(-lgap, lh, "o-", color="C0", ms=6,
            label="stages $j$ of the construction")
    ax.plot(-lgap, 2 * (-lgap), "k--", lw=1.2,
            label="$\\|\\nabla u\\|=(T_\\infty-t)^{-2}$")
    ax.plot(-lgap, 1 * (-lgap), ":", color="0.5", lw=1.2,
            label="BKM-critical $(T_\\infty-t)^{-1}$")
    for jj, xx, yy in zip([r["j"] for r in rows[:-1]], -lgap, lh):
        ax.annotate(f"$j={jj}$", (xx, yy), textcoords="offset points",
                    xytext=(6, -9), fontsize=7)
    ax.set_xscale("log"); ax.set_yscale("log")
    ax.set_xlabel("$\\log_{10}\\,1/(T_\\infty-t_j)$")
    ax.set_ylabel("$\\log_{10}\\,\\|\\nabla U_j(t_j)\\|\\ \\ (\\sim h_j)$")
    ax.set_title("(c) the blowup rate: one power PAST the BKM-critical\n"
                 "self-similar rate, so no self-similar profile exists")
    ax.legend(fontsize=8, loc="upper left"); ax.grid(alpha=.3, which="both")

    out = os.path.join(HERE, "fig_cascade.png")
    fig.savefig(out, dpi=135, bbox_inches="tight"); plt.close(fig)
    return out


# ========================================================== the animation
def anim_amplification(x_prev=16.0, x_max=4.0, n_frames=96, n_pix=240):
    beta = x_prev ** -2.0
    r = ideal_stage(beta, x_tar=x_max * 1.02 + 0.1)
    Vof = lambda xx: np.interp(xx, r["x"], np.abs(r["V"]))
    xs = np.linspace(0.0, x_max, n_frames)

    fig, (ax, axg) = plt.subplots(1, 2, figsize=(10.2, 4.7),
                                  gridspec_kw=dict(width_ratios=[1, 0.85]))
    Yp, Yn, F, nrm = wave_slice(0.0, beta, 1.0, n_pix=n_pix)
    vmax = np.abs(F).max()
    qm = ax.pcolormesh(Yp, Yn, F, cmap="RdBu_r", vmin=-vmax, vmax=vmax,
                       shading="auto")
    ax.add_patch(Circle((0, 0), 0.5, fill=False, ec="k", lw=1.0, ls="--"))
    arr = ax.annotate("", xy=(0, .42), xytext=(0, 0),
                      arrowprops=dict(arrowstyle="-|>", color="k", lw=2.0))
    ax.set_xlim(-.62, .62); ax.set_ylim(-.62, .62); ax.set_aspect("equal")
    ax.set_xlabel("$z_p/\\ell$"); ax.set_ylabel("$z_n/\\ell$")
    ttl = ax.set_title("")
    axg.semilogy(r["x"], np.abs(r["V"]), "C3", lw=1.5)
    axg.axvline(1.0, color="k", ls=":", lw=1)
    dot, = axg.plot([0], [1], "ko", ms=6)
    axg.set_xlabel("$x=\\sqrt{\\beta}\\,\\tau$"); axg.set_ylabel("$|v|$")
    axg.set_title(f"transverse velocity, $x_{{prev}}={x_prev:g}$")
    axg.grid(alpha=.3)

    def upd(i):
        x = xs[i]
        _, _, F, nrm = wave_slice(x, beta, Vof(x), n_pix=n_pix)
        qm.set_array(F.ravel())
        vm = np.abs(F).max(); qm.set_clim(-vm, vm)
        arr.xy = (0.42 * nrm[0], 0.42 * nrm[1])
        ttl.set_text(f"$x={x:.2f}$   $|m|={np.sqrt(1+x**4):.2f}$   "
                     f"$|v|\\sim10^{{{np.log10(Vof(x)):.1f}}}$")
        dot.set_data([x], [Vof(x)])
        return qm, arr, ttl, dot

    out = os.path.join(HERE, "anim_amplification.gif")
    FuncAnimation(fig, upd, frames=n_frames, blit=False).save(
        out, writer=PillowWriter(fps=16), dpi=78)
    plt.close(fig)
    return out


if __name__ == "__main__":
    print(__doc__.split("GEOMETRY")[0])
    for f in (fig_flow, fig_amplification, fig_cascade, anim_amplification):
        print("wrote", f())
