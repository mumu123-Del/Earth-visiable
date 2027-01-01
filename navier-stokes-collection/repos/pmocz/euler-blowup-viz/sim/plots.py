"""Figures for the OpenAI Euler blowup mechanism.  Writes euler_blowup.png."""
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpmath import log as mlog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from amplification import run_stage as ideal_stage
from stage import run_stage as exact_stage
from scales import ladder, min_x0_for_monotone_shear

fig, ax = plt.subplots(2, 2, figsize=(12, 9))

# ---- (a) transverse amplitude V(x): growth on x<1, saturation after -----------
for x_prev in (4, 8, 16, 32):
    r = ideal_stage(1.0 / x_prev ** 2, x_tar=4.0 * x_prev)
    ax[0, 0].semilogy(r["x"], np.abs(r["V"]), label=f"$x_{{prev}}={x_prev}$")
ax[0, 0].axvline(1.0, color="k", ls=":", lw=1)
ax[0, 0].text(1.05, 1.5, "end of main growth\n($x=1$)", fontsize=8)
ax[0, 0].set_xlabel("$x=\\sqrt{\\beta}\\,\\tau$")
ax[0, 0].set_ylabel("$|V|$  (transverse velocity)")
ax[0, 0].set_title("(a) Amplification: $V(x{=}1)\\sim e^{b/\\sqrt{\\beta}}"
                   "=e^{b\\,x_{prev}}$  [eq. 4.22]")
ax[0, 0].set_xlim(0, 8); ax[0, 0].legend(fontsize=8); ax[0, 0].grid(alpha=.3)

# ---- (b) Figure 2: the ray turns from n toward p ------------------------------
r = ideal_stage(1.0 / 16 ** 2, x_tar=3.0)
den = np.sqrt(1.0 + r["x"] ** 4)
ax[0, 1].plot(r["x"] ** 2 / den, 1.0 / den, lw=2, color="C3")
for xm in (0.0, 0.5, 1.0, 2.0, 3.0):
    d = np.sqrt(1 + xm ** 4)
    ax[0, 1].plot([0, xm ** 2 / d], [0, 1 / d], color="0.6", lw=.8)
    ax[0, 1].plot(xm ** 2 / d, 1 / d, "o", ms=5, color="C3")
    ax[0, 1].annotate(f"$x={xm:g}$", (xm ** 2 / d, 1 / d),
                      textcoords="offset points", xytext=(6, 4), fontsize=8)
ax[0, 1].set_xlabel("$p$ component"); ax[0, 1].set_ylabel("$n$ component")
ax[0, 1].set_title("(b) Normalized ray $(x^2 p + n)/\\sqrt{1+x^4}$  [Figure 2]")
ax[0, 1].set_aspect("equal"); ax[0, 1].grid(alpha=.3)

# ---- (c) exact stage: |m|, |v| and the amplitude |m||v| -----------------------
r = exact_stage(16.0, 64.0, h_star=1e24)
ax[1, 0].semilogy(r["x"], np.exp(r["log_m"]), label="$|m|/s_0$ (algebraic, $\\sim x^2$)")
ax[1, 0].semilogy(r["x"], np.exp(np.clip(r["log_v"], -700, 700)),
                  label="$|v|$ (exponential)")
ax[1, 0].semilogy(r["x"], np.exp(np.clip(r["log_A"], -700, 700)), "k--",
                  label="$|m||v|$  (eq. 4.12)")
ax[1, 0].axvline(1.0, color="k", ls=":", lw=1)
ax[1, 0].set_xlabel("$x$"); ax[1, 0].set_ylabel("magnitude")
ax[1, 0].set_title("(c) EXACT stage, $x_{prev}=16$, $x_{tar}=64$")
ax[1, 0].legend(fontsize=8); ax[1, 0].grid(alpha=.3)

# ---- (d) the ladder: shear vs. remaining time --------------------------------
x0 = min_x0_for_monotone_shear(5)
rows, info = ladder(x0, J=5, jmax=11)
j = [r["j"] for r in rows[:-1]]
lh = [float(r["logh"] / mlog(10)) for r in rows[:-1]]
lt = [float(-n["logdt"] / mlog(10)) for n in rows[1:]]
ax[1, 1].plot(j, lh, "o-", label="$\\log_{10} h_j$   ($\\sim\\|\\nabla U_j\\|$)")
ax[1, 1].plot(j, lt, "s-", label="$\\log_{10} 1/(T_\\infty-t_j)$")
ax[1, 1].plot(j, [2 * v for v in lt], "^--",
              label="$2\\log_{10} 1/(T_\\infty-t_j)$")
ax[1, 1].set_yscale("log")
ax[1, 1].set_xlabel("stage $j$"); ax[1, 1].set_ylabel("$\\log_{10}(\\cdot)$")
ax[1, 1].set_title("(d) Rate: $\\|\\nabla u\\|\\sim(T-t)^{-2}$, one power past BKM")
ax[1, 1].legend(fontsize=8); ax[1, 1].grid(alpha=.3)

fig.tight_layout()
out = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "euler_blowup.png")
fig.savefig(out, dpi=140)
print("wrote", out)
