"""
make_figures.py
===============

Generates the four figure groups of the report as vector PDFs (plus 200-dpi
PNG previews) into ./figures/:

  fig1_snapshots.pdf      meridional structure at t = 0, 0.5T, 0.9T and
                          self-similar swirl profiles
  fig2_scaling.pdf        similarity scaling laws vs remaining time s
  fig3_history.pdf        energy / enstrophy / ||omega||_inf histories
  fig4_verification.pdf   finite-difference residual convergence (N2-N4)

All figures follow the chart style rules: no top/right spines, dashed 20%-alpha
grid, frameless legends placed away from data, no internal chart titles (the
LaTeX captions identify the figure), panel tags (a)(b)(c) only.
"""

from __future__ import annotations

import os
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from vortex_model import ConcentratingVortex  # noqa: E402
from numerical_checks import check_lamb_oseen, convergence_study  # noqa: E402

FIGDIR = os.path.join(HERE, "figures")
os.makedirs(FIGDIR, exist_ok=True)

# ---------------------------------------------------------------- style ----
INK = "#162032"
BLUE = "#1e3a5f"
ORANGE = "#C05028"
TEAL = "#2d7f6f"
GRAY = "#666666"
LIGHT = "#8898A8"

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans"],
    "font.size": 9,
    "axes.labelsize": 9.5,
    "axes.titlesize": 9.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.linewidth": 0.8,
    "axes.edgecolor": "#444444",
    "xtick.color": "#444444",
    "ytick.color": "#444444",
    "axes.labelcolor": "#222222",
    "grid.linestyle": "--",
    "grid.linewidth": 0.5,
    "grid.alpha": 0.25,
    "legend.frameon": False,
    "lines.linewidth": 1.8,
    "figure.dpi": 120,
    "savefig.dpi": 200,
})


def save(fig, name):
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(FIGDIR, f"{name}.{ext}"))
    plt.close(fig)
    print(f"  wrote figures/{name}.pdf (+png)")


def panel_tag(ax, tag, dx=0.02, dy=0.94):
    ax.text(dx, dy, tag, transform=ax.transAxes, fontsize=10,
            fontweight="bold", color="#222222", va="top")


def slope2_guide(ax, h_ref, e_ref, hs, color=GRAY):
    """O(h^2) reference line anchored at (h_ref, e_ref)."""
    hh = np.array([min(hs), max(hs)])
    ax.plot(hh, e_ref * (hh / h_ref) ** 2, ls="--", lw=1.0, color=color,
            zorder=1)


# ================================================================ Figure 1 ==
def fig1_snapshots():
    cv = ConcentratingVortex()
    times = [0.0, 0.5, 0.9]
    fig = plt.figure(figsize=(6.3, 5.4), constrained_layout=True)
    gs = fig.add_gridspec(2, 3, height_ratios=[1.15, 1.0])
    axs = [fig.add_subplot(gs[0, i]) for i in range(3)]
    axd = fig.add_subplot(gs[1, :])

    im = None
    for k, (ax, t) in enumerate(zip(axs, times)):
        ell, L, A, V = cv.ell(t), cv.L(t), cv.A(t), cv.V(t)
        rmax, zmax = 4.0 * ell, 1.5 * L
        r = np.linspace(0.0, rmax, 240)
        z = np.linspace(-zmax, zmax, 300)
        R, Z = np.meshgrid(r, z, indexing="ij")
        u_r, u_th, u_z = cv.u_cyl(R, Z, t)
        Unorm = u_th / V                       # self-similar swirl profile
        psi = A * R ** 2 * Z * np.exp(-R ** 2 / (2 * ell ** 2)
                                      - Z ** 2 / (2 * L ** 2))

        im = ax.pcolormesh(Z, R, Unorm, cmap="viridis", shading="gouraud",
                           vmin=0.0, vmax=0.62)
        # meridional streamlines = contours of the Stokes streamfunction
        lvl = np.array([0.10, 0.30, 0.55]) * psi.max()
        ax.contour(Z, R, psi, levels=sorted(list(lvl) + list(-lvl)),
                   colors="white", linewidths=0.7, linestyles="--", alpha=0.75)
        # core-radius and axial half-length markers
        ax.axhline(ell, color="white", ls=":", lw=1.0, alpha=0.9)
        for zs in (-L, L):
            ax.axvline(zs, color="white", ls=":", lw=1.0, alpha=0.9)
        ax.text(0.03, 0.95,
                f"t = {t:.1f} T\n$\\ell$ = {ell:.3f},  L = {L:.3f}\n"
                f"$V_{{pk}}$ = {cv.peak_swirl(t):.3f}",
                transform=ax.transAxes, va="top", ha="left", fontsize=7.5,
                color="white",
                bbox=dict(facecolor="black", alpha=0.4, pad=2.0,
                          edgecolor="none"))
        ax.set_xlabel("z")
        ax.set_title("") if False else None
        if k == 0:
            ax.set_ylabel("r")
        ax.set_xticks([-zmax, 0.0, zmax])
        ax.set_xticklabels([f"{-zmax:.2f}", "0", f"{zmax:.2f}"])
        ax.set_yticks([0.0, rmax])
        ax.set_yticklabels(["0", f"{rmax:.2f}"])
        panel_tag(ax, "abc"[k], dy=1.04)
    cb = fig.colorbar(im, ax=axs, orientation="vertical", shrink=0.9,
                      pad=0.02)
    cb.set_label(r"$u_\theta\,/\,V(t)$")
    cb.outline.set_visible(False)

    # (d) swirl profiles: physical amplitude vs self-similar radius
    rr = np.linspace(0.0, 1.05 * cv.ell(0.0) * 4, 400)
    for t, c in zip(times, [BLUE, TEAL, ORANGE]):
        ell = cv.ell(t)
        u = cv.V(t) * (rr / ell) * np.exp(-rr ** 2 / (2 * ell ** 2))
        axd.plot(rr / ell, u, color=c, label=f"t = {t:.1f} T  "
                 f"(peak {u.max():.3f})")
        axd.plot([1.0], [u[np.argmin(np.abs(rr / ell - 1.0))]],
                 marker="o", ms=4, color=c)
    axd.axvline(1.0, color=GRAY, ls=":", lw=1.0)
    axd.text(1.04, 0.35, r"$r=\ell(t)$", rotation=90, fontsize=8,
             color=GRAY, va="bottom", ha="left", transform=axd.transData)
    axd.set_xlabel(r"$r\,/\,\ell(t)$")
    axd.set_ylabel(r"$u_\theta(r, z=0)$")
    axd.set_xlim(0, 4)
    axd.set_ylim(0, 2.1)
    axd.grid(True)
    axd.legend(loc="upper right")
    panel_tag(axd, "d", dy=1.03)
    save(fig, "fig1_snapshots")


# ================================================================ Figure 2 ==
def fig2_scaling():
    d = np.load(os.path.join(HERE, "history.npz"))
    s = (1.0 - d["t_fine"]) + 1.0e-6        # remaining-time variable
    ell, L, Vpk = d["ell"], d["L"], d["Vpk"]
    Re = d["Re"]

    fig, (axa, axb) = plt.subplots(1, 2, figsize=(6.3, 2.95),
                                   constrained_layout=True)
    # (a) scale ratios with reference power laws
    ss = np.logspace(-3, 0, 50)
    axa.loglog(s, ell / ell[0], color=BLUE, label=r"$\ell(t)/\ell_0$")
    axa.loglog(s, L / L[0], color=TEAL, label=r"$L(t)/L_0$")
    axa.loglog(s, Vpk / Vpk[0], color=ORANGE, label=r"$V_{pk}(t)/V_{pk}(0)$")
    axa.loglog(ss, ss ** 0.25, ls="--", lw=1.0, color=GRAY)
    axa.loglog(ss, ss ** 0.5, ls="--", lw=1.0, color=GRAY)
    axa.loglog(ss, ss ** (-0.5), ls="--", lw=1.0, color=GRAY)
    axa.text(2.0e-3, ss[0] ** 0.25 * 1.35, r"$s^{1/4}$", fontsize=8,
             color=GRAY, rotation=-15)
    axa.text(2.6e-3, 0.024, r"$s^{1/2}$", fontsize=8, color=GRAY, rotation=-28)
    axa.text(0.055, 2.0, r"$s^{-1/2}$", fontsize=8, color=GRAY, rotation=22)
    axa.set_xlabel(r"remaining time  $s = (T-t)/T + \varepsilon$")
    axa.set_ylabel("scale ratio (log-log)")
    axa.set_xlim(1e-3, 1.2)
    axa.grid(True, which="both")
    axa.legend(loc="upper left", bbox_to_anchor=(0.34, 1.0), ncol=1,
               labelspacing=0.35)
    panel_tag(axa, "a", dy=1.06)

    # (b) aspect ratio and swirl Reynolds number
    axb.loglog(s, L / ell, color=BLUE, label=r"aspect ratio  $L/\ell$")
    axb.loglog(s, Re, color=ORANGE, label=r"swirl Reynolds  $Re = V\ell/\nu$")
    axb.loglog(ss, 5.0 * ss ** 0.25, ls="--", lw=1.0, color=GRAY)
    axb.loglog(ss, 0.2 * ss ** (-0.25), ls="--", lw=1.0, color=GRAY)
    axb.text(1.15e-3, 1.45, r"$\propto s^{1/4}$", fontsize=8, color=GRAY,
             rotation=-12)
    axb.text(0.09, 0.21, r"$\propto s^{-1/4}$", fontsize=8, color=GRAY,
             rotation=-15)
    axb.set_xlabel(r"remaining time  $s$")
    axb.set_ylabel("ratio (log-log)")
    axb.set_xlim(1e-3, 1.2)
    axb.grid(True, which="both")
    axb.legend(loc="center right", labelspacing=0.35)
    panel_tag(axb, "b", dy=1.06)
    save(fig, "fig2_scaling")


# ================================================================ Figure 3 ==
def fig3_history():
    d = np.load(os.path.join(HERE, "history.npz"))
    t, E = d["t_fine"], d["E"]
    tq, Z, w_inf, bkm = d["t_quad"], d["Z"], d["w_inf"], float(d["bkm"])

    fig, (axa, axb) = plt.subplots(1, 2, figsize=(6.3, 2.95),
                                   constrained_layout=True)
    # (a) kinetic energy: closed form + quadrature validation dots
    cv = ConcentratingVortex()
    t_dots = np.array([0.0, 0.25, 0.5, 0.75, 0.9, 0.99])
    E_dots = np.array([cv.energy_quadrature(tt, nr=600, nz=600)
                       for tt in t_dots])
    axa.plot(t, E, color=BLUE, label="closed form")
    axa.plot(t_dots, E_dots, ls="none", marker="o", ms=4.5, color=ORANGE,
             label="numerical quadrature")
    axa.fill_between(t, E.min(), E, color=BLUE, alpha=0.08, lw=0)
    axa.annotate(f"bounded:  {E.min():.3f} " + r"$\leq E(t) \leq$ "
                 + f" {E.max():.3f}",
                 xy=(0.26, 0.117), fontsize=8, color="#222222")
    axa.set_xlabel("t / T")
    axa.set_ylabel("kinetic energy  E(t)")
    axa.set_xlim(0, 1)
    axa.set_ylim(0.09, 0.25)
    axa.grid(True)
    axa.legend(loc="upper right", labelspacing=0.35)
    panel_tag(axa, "a", dy=1.06)

    # (b) enstrophy and pointwise vorticity maximum (BKM diagnostic)
    axb.semilogy(tq, Z, color=TEAL, label=r"enstrophy  $\mathcal{Z}(t)$")
    axb.semilogy(tq, w_inf, color=INK, label=r"$\|\omega\|_{\infty}(t)$")
    axb.annotate(r"$\int_0^{T}\ \|\omega\|_{\infty}\,\mathrm{d}t \approx "
                 f"{bkm:.1f}$" + "\n(finite, " + r"$\varepsilon$"
                 "-regularized)",
                 xy=(0.06, 0.90), xycoords="axes fraction", fontsize=8,
                 color="#222222")
    axb.set_xlabel("t / T")
    axb.set_ylabel("vorticity measures")
    axb.set_xlim(0, 1)
    axb.grid(True, which="both")
    axb.legend(loc="lower left", bbox_to_anchor=(0.0, 1.02), ncol=2,
               columnspacing=1.4, labelspacing=0.35)
    panel_tag(axb, "b", dy=1.06)
    save(fig, "fig3_history")


# ================================================================ Figure 4 ==
def fig4_verification():
    print("  recomputing N2/N3 convergence study ...")
    rows = convergence_study()
    hs = [r[0] for r in rows]
    res = [r[1] for r in rows]
    div = [r[2] for r in rows]
    fmax = rows[-1][3]

    print("  recomputing N4 Lamb-Oseen residual sweep ...")
    hs4 = [0.1, 0.05, 0.025, 0.0125]
    res4 = [check_lamb_oseen(h=h, t=3.0, verbose=False) for h in hs4]

    fig, (axa, axb) = plt.subplots(1, 2, figsize=(6.3, 2.95),
                                   constrained_layout=True)
    # (a) manufactured-vortex residuals N2/N3
    axa.loglog(hs, res, marker="o", ms=4.5, color=BLUE,
               label=r"$\|NS_{FD}(u,p) - f_{sym}\|_\infty$   (N2)")
    axa.loglog(hs, div, marker="s", ms=4, color=TEAL,
               label=r"$\|\nabla_h\cdot u\|_\infty$   (N3)")
    slope2_guide(axa, hs[1], res[1], hs)
    slope2_guide(axa, hs[1], div[1], hs)
    axa.text(hs[-1] * 1.15, res[-1] * 1.5, "O(h$^2$)", fontsize=8,
             color=GRAY, rotation=32)
    axa.annotate("unforced residual\n" + r"$\|f\|_\infty \approx "
                 f"{fmax:.0f}$",
                 xy=(0.72, 0.62), xycoords="axes fraction", fontsize=8,
                 color="#222222")
    axa.set_xlabel("grid spacing h")
    axa.set_ylabel("residual ($\\infty$-norm)")
    axa.set_xticks(hs, labels=[f"{h:g}" for h in hs])
    axa.xaxis.set_minor_formatter(mticker.NullFormatter())
    axa.grid(True, which="both")
    axa.legend(loc="lower right", labelspacing=0.35)
    panel_tag(axa, "a", dy=1.06)

    # (b) Lamb-Oseen exactness N4
    axb.loglog(hs4, res4, marker="o", ms=4.5, color=ORANGE,
               label=r"$\|NS_{FD}^{2D}(u,p)\|_\infty$   (N4)")
    slope2_guide(axb, hs4[1], res4[1], hs4)
    axb.text(hs4[-1] * 1.15, res4[-1] * 1.6, "O(h$^2$)", fontsize=8,
             color=GRAY, rotation=32)
    rate = np.log2(res4[-2] / res4[-1])
    axb.annotate(f"observed order {rate:.2f}",
                 xy=(0.55, 0.72), xycoords="axes fraction", fontsize=8,
                 color="#222222")
    axb.set_xlabel("grid spacing h")
    axb.set_ylabel("residual ($\\infty$-norm)")
    axb.set_xticks(hs4, labels=[f"{h:g}" for h in hs4])
    axb.xaxis.set_minor_formatter(mticker.NullFormatter())
    axb.grid(True, which="both")
    axb.legend(loc="lower right", labelspacing=0.35)
    panel_tag(axb, "b", dy=1.06)
    save(fig, "fig4_verification")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    jobs = {
        "1": ("Figure 1: snapshots ...", fig1_snapshots),
        "2": ("Figure 2: scaling laws ...", fig2_scaling),
        "3": ("Figure 3: histories ...", fig3_history),
        "4": ("Figure 4: verification ...", fig4_verification),
    }
    sel = list(jobs) if which == "all" else [which]
    for k in sel:
        msg, fn = jobs[k]
        print(msg)
        fn()
    print("All figures written to", FIGDIR)
