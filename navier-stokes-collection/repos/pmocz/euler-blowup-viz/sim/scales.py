"""
The scale ladder of the OpenAI Euler blowup paper (Section 5.3, eq. 5.6-5.9)
and the two competing sums it has to balance (Section 6.1, eq. 6.1-6.2).

Everything is computed in LOGARITHMS: the actual numbers overflow any float
(and any conceivable computer) within a handful of stages.  That is the whole
point of this script -- it is the quantitative reason the construction cannot
be simulated directly.

    x_{J-1} = x0,                x_j = j^2 x_{j-1}          (j >= J)
    h_{J-1} = x0^{D0}            log h_j       = x_{j-1}/j^5     (shear)
    k_{J-1} = x0^{Dk}            log k_j       = x_{j-1}/j^2     (frequency)
    d_{J-1} = x0^{-(D0+10)}      log 1/delta_j = x_{j-1}/j^3     (profile conc.)
    l_{J-1} = x0^{-D0} = r       log 1/ell_j   = x_{j-1}/j^{7/2} (localization)

    W_j     = 3 x_j x_{j-1} / sqrt(h_{j-1})              (available width)
    S_base  = 2 W_J = 6 J^2 x0^{2 - D0/2}
    t_j     = t_{j-1} + x_j / sqrt(beta a h_{j-1})
            ~ t_{j-1} + x_j x_{j-1} / sqrt(h_{j-1})     (beta = x_{j-1}^{-2}, a = 1)

D0 = 1000 (fixed); Dk, J, x0 are "sufficiently large" in that order.  Section 5.2
only says "sufficiently large"; `min_x0_for_monotone_shear` below computes the
first place where the stated inequalities actually start to hold.
"""
import sys
import numpy as np
from mpmath import mp, mpf, log, exp, sqrt, nstr, inf

mp.dps = 80

D0 = 1000
THETA = mpf(10) ** -6          # eq. (3.12)


def min_x0_for_monotone_shear(J, D0=D0, safety=mpf(4)):
    """Smallest x0 with  log h_J = x0/J^5  >>  log h_{J-1} = D0 log x0.

    Section 5.2 defers x0 to last precisely so this holds.  Solve
    x0 / J^5 = safety * D0 * log(x0)  by fixed-point iteration.
    """
    c = safety * D0 * mpf(J) ** 5
    x = mpf(10) ** 6
    for _ in range(400):
        x = c * log(x)
    return x


def ladder(x0, J=5, Dk=10_000, jmax=12, b=sqrt(2)):
    """Build the stage table.  Returns (rows, info)."""
    x0 = mpf(x0)
    x = {J - 1: x0}
    for j in range(J, jmax + 2):
        x[j] = mpf(j) ** 2 * x[j - 1]

    logh = {J - 1: D0 * log(x0)}
    logk = {J - 1: Dk * log(x0)}
    logdinv = {J - 1: (D0 + 10) * log(x0)}
    loglinv = {J - 1: D0 * log(x0)}          # = 1/r, the initial core radius
    for j in range(J, jmax + 2):
        logh[j] = x[j - 1] / mpf(j) ** 5
        logk[j] = x[j - 1] / mpf(j) ** 2
        logdinv[j] = x[j - 1] / mpf(j) ** 3
        loglinv[j] = x[j - 1] / mpf(j) ** mpf('3.5')

    W = {j: 3 * x[j] * x[j - 1] * exp(-logh[j - 1] / 2) for j in range(J, jmax + 2)}
    rows, t = [], mpf(0)
    for j in range(J, jmax + 1):
        logdt = log(x[j]) + log(x[j - 1]) - logh[j - 1] / 2
        dt = exp(logdt)
        t += dt
        rows.append(dict(
            j=j, x_prev=x[j - 1], x=x[j],
            logh=logh[j], logk=logk[j], logdinv=logdinv[j], loglinv=loglinv[j],
            logdt=logdt, dt=dt, t=t,
            beta=1 / x[j - 1] ** 2,               # eq. (4.4), a = 1
            log_eps=-logh[j - 1] / 2,             # eps = sqrt(a/h*)
            Theta=1 + x[j] * x[j - 1],            # eq. (5.10)
            log_gain=b * x[j - 1],                # eq. (4.22) amplification
            log_bj=-b * x[j - 1] / 2,             # eq. (5.15) history pressure cost
            log_dhh=-x[j - 1] / mpf(j) ** 3,      # eq. (5.16) target pressure cost
        ))
    return rows, dict(x0=x0, J=J, Dk=Dk, Sbase=2 * W[J], W=W, T_inf=t,
                      logh=logh, logk=logk, loglinv=loglinv, logdinv=logdinv,
                      x=x, b=b)


def check_hypotheses(rows, info):
    """Verify the scale inequalities the induction actually needs (Sec. 5.5)."""
    logh, x, J = info["logh"], info["x"], info["J"]
    out = []
    for r in rows:
        j = r["j"]
        out.append(dict(
            j=j,
            # eq. (5.14): h_j >= h_{j-1}^2
            shear_sep=r["logh"] >= 2 * logh[j - 1],
            # eq. (5.14): sqrt(h_{j-1})/(x_{j-1} x_j) <= G*+1 = 2+h_{j-2}
            # eq. (5.14): ell_j < r  (r = ell_{J-1})
            loc_inside=r["loglinv"] > info["loglinv"][J - 1],
            # eq. (4.4): beta*x_prev^2 in [1/2,2]  (exactly 1 by construction)
            beta_ok=abs(r["beta"] * x[j - 1] ** 2 - 1) < mpf('1e-30'),
            # eq. (4.4): x_tar >= 2, beta <= beta0 small
            xtar_ok=r["x"] >= 2 and r["beta"] < mpf('1e-3'),
            # widths nest: W_{j+1} < W_j  => horizons nest, S_j <= S_{j-1}
            width_nest=info["W"][j + 1] < info["W"][j],
            # time steps shrink (needed for t_j -> T_inf fast)
            dt_shrink=(r["dt"] < rows[0]["dt"] if j > J else True),
        ))
    return out


def sobolev_increment_logs(rows, m, b=sqrt(2)):
    """Eq. (6.1)/(6.2): log of the H^m norm of the stage-j initial increment.
    (The P_j^{cm} factor is dropped: log P_j = o(log k_j) by eq. 5.12.)"""
    m = mpf(m)
    out = []
    for r in rows:
        j, xp = r["j"], r["x_prev"]
        hi = -b * xp + m * xp / mpf(j) ** 2 + m * xp / mpf(j) ** mpf('3.5')
        me = -2 * xp / mpf(j) ** 2 + m * xp / mpf(j) ** mpf('3.5')
        out.append((j, hi, me))
    return out


def _e(v, n=4):
    """Render exp(v) as a power of ten."""
    return f"10^{nstr(v / log(10), n)}"


if __name__ == "__main__":
    print(__doc__)
    J, Dk, jmax = 5, 10_000, 12
    x0 = mpf(sys.argv[1]) if len(sys.argv) > 1 else min_x0_for_monotone_shear(J)
    rows, info = ladder(x0, J, Dk, jmax)

    print("=" * 104)
    print(f"Illustrative choices:  J = {J},  Dk = {Dk},  D0 = {D0}")
    print(f"  x0 = {nstr(x0, 8)}   (smallest x0 making log h_J = x0/J^5 dominate")
    print(f"                            log h_(J-1) = D0 log x0 with a factor-4 margin)")
    print("The proof needs J >> Q/theta with theta = 1e-6, THEN x0 large depending")
    print("on J -- so admissible values are vastly larger than these.")
    print("=" * 104)
    hdr = (f"{'j':>3} {'x_(j-1)':>13} {'shear h_j':>15} {'freq k_j':>15} "
           f"{'1/ell_j':>15} {'t_j-t_(j-1)':>15} {'gain e^(b x)':>14}")
    print(hdr); print("-" * len(hdr))
    for r in rows:
        print(f"{r['j']:>3} {nstr(r['x_prev'],6):>13} {_e(r['logh']):>15} "
              f"{_e(r['logk']):>15} {_e(r['loglinv']):>15} "
              f"{_e(r['logdt']):>15} {_e(r['log_gain']):>14}")
    print()
    print(f"  S_base = 2 W_J   = {_e(log(info['Sbase']), 8)}")
    print(f"  T_inf  = lim t_j = {_e(log(info['T_inf']), 8)}"
          f"    (T_inf <= S_base: {info['T_inf'] <= info['Sbase']})")
    print(f"  t_J / T_inf      = {nstr(rows[0]['t']/info['T_inf'], 10)}"
          f"   -> stage J consumes essentially the entire lifespan")

    print()
    print("=" * 104)
    print("Scale inequalities required by the induction (Section 5.5)")
    print("=" * 104)
    chk = check_hypotheses(rows, info)
    keys = [k for k in chk[0] if k != "j"]
    print(f"  {'j':>3} " + " ".join(f"{k:>12}" for k in keys))
    for c in chk:
        print(f"  {c['j']:>3} " + " ".join(
            f"{('OK' if c[k] else 'FAIL'):>12}" for k in keys))

    print()
    print("=" * 104)
    print("Blowup rate: |grad U_j(t_j,0)| ~ h_j   vs   the BKM-critical rate 1/(T-t)")
    print("=" * 104)
    hdr2 = (f"{'j':>3} {'log10 h_j':>18} {'log10 (T_inf-t_j)':>20} "
            f"{'log10 1/(T-t_j)':>18} {'exponent p':>12}")
    print(hdr2); print("-" * len(hdr2))
    # T_inf - t_j = sum_{i>j} dt_i, utterly dominated by its first term dt_{j+1};
    # forming the difference directly underflows, so use the tail's leading term.
    for r, nxt in zip(rows[:-1], rows[1:]):
        lg = nxt["logdt"] / log(10)
        p = r["logh"] / (-nxt["logdt"])      # h_j ~ (T-t_j)^{-p}
        print(f"{r['j']:>3} {nstr(r['logh']/log(10),8):>18} {nstr(lg,8):>20} "
              f"{nstr(-lg,8):>18} {nstr(p,6):>12}")
    print("  -> p -> 2 :  ||grad U_j(t_j)|| ~ (T_inf - t_j)^(-2), because")
    print("     1/(T-t_j) ~ 1/dt_(j+1) = sqrt(h_j)/(x_(j+1) x_j).")
    print("     That is one power FASTER than the BKM-critical self-similar rate")
    print("     (T-t)^(-1), which is why the vorticity time-integral diverges.")

    print()
    print("=" * 104)
    print("Why u0 is still smooth (eq. 6.1, 6.2): log10 H^m norm of the stage-j")
    print("initial increment must be summable for EVERY fixed m.")
    print("=" * 104)
    for m in (0, 3, 10, 100, 1000):
        s = sobolev_increment_logs(rows, m)
        # analytic threshold: m/j^2 + m/j^3.5 < b
        jstar = next(j for j in range(1, 10**6)
                     if mpf(m)/mpf(j)**2 + mpf(m)/mpf(j)**mpf('3.5') < info["b"])
        print(f"  m = {m:<5} first j with ||u_high,0||_H^m < 1: j = {jstar}")
        print(f"    {'high':>8}: " + "  ".join(
            f"{nstr(hi/log(10),3):>10}" for j, hi, me in s[:6]))
        print(f"    {'mean':>8}: " + "  ".join(
            f"{nstr(me/log(10),3):>10}" for j, hi, me in s[:6]))
    print("  -> the high increment turns negative once m/j^2 + m/j^3.5 < b ~ 1.41,")
    print("     i.e. after ~sqrt(m/b) stages; earlier terms are finitely many.")
    print("     Tails decay like exp(-b x_(j-1)/2) and exp(-x_(j-1)/j^2) with")
    print("     x_(j-1) = x0 ((j-1)!/(J-1)!)^2 -- FACTORIAL growth, hence summable.")
