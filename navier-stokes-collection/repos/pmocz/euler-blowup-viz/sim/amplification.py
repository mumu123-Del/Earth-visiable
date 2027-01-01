"""
Core amplification mechanism of the OpenAI Euler blowup paper (Sections 4.3-4.4).

We integrate the "ideal" ray + transverse-velocity system that governs one
amplification stage, and measure the per-stage gain.

--- Setup (paper eq. 4.3, 4.4, 4.16, 4.17, 4.20) ---------------------------

The parent velocity gradient at the origin is

    M(t,0) = B(t) + h(t) q(t) p(t)^T + E(t),      |E| <= E*

where B is the *previous* stage's gradient (size O(G*)), and h(t) >> |B| is the
current shear amplitude.  (p,q,n) is an orthonormal frame carried by B via

    p_dot = -B^T p + B_pp p,   q_dot = -B q + 2 B_pq p + B_qq q,   n = p x q.

A WKB wave packet with phase normal m and transverse amplitude v obeys the
Lifschitz-Hameiri / Friedlander-Vishik equations (paper eq. 2.3 / 4.1):

    m_dot = -M^T m,      v_dot = -M v + 2 m (m . M v)/|m|^2,     m . v = 0.

Scalings at activation time t0 (paper eq. 4.4):

    a = B_pq(t0) ~ 1,   beta = B_nq(t0)/a,   eps = sqrt(a/h*),
    tau = a (t - t0)/eps,   x = sqrt(beta) tau,
    beta * x_prev^2 ~ 1   (the previous stage's target sets this stage's beta)

In the rotating frame, with  m/s0 = (P, eps*Q, N),  v = (eps*U, V, eps*W),
the leading-order ("ideal") system is (eq. 4.17, 4.20):

    P' = -Q,   Q' = -2 beta N,   N' = 0     =>   P0 = beta tau^2 = x^2,
                                                 Q0 = -2 beta tau,  N0 = 1
    U' = -2V + 2 P0 [ (P0+beta) V + Q0 U ] / (1 + P0^2),     V' = -U

which collapses to the single scalar equation (eq. 4.21)

    ( D V' )' = 2 (1 - beta P0) V,        D = 1 + P0^2
or, in the x variable (eq. after 4.22),
    ( (1+x^4) V_x )_x = (2/beta - 2 x^2) V.

NOTE ON SIGNS: the PDF text drops unicode minus signs.  The signs above are
recovered by re-deriving from m_dot = -M^T m / v_dot = -M v + ...; they are
confirmed by the fact that they reproduce eq. (4.21) exactly, and by the
ray direction "x^2 p - 2 eps sqrt(beta) x q + n" quoted under Figure 2.

--- What this shows ------------------------------------------------------
For x in [0,1] the right-hand coefficient 2/beta is huge, so V grows like
exp(sqrt(2/beta) x); over the whole interval that is the paper's

    V(x=1) >= exp(b0 / sqrt(beta)) = exp(b0 * x_prev).       (eq. 4.22)

For x > 1 the (1+x^4) coefficient shuts the growth off: V saturates, |m| grows
only algebraically (~x^2), and the packet is handed on to the next stage.
"""
import numpy as np
from scipy.integrate import solve_ivp


# ---------------------------------------------------------------- ideal system
def ideal_rhs_tau(tau, s, beta):
    """(P,Q,N,U,V) in scaled time tau.  Eq. (4.17) + (4.20)."""
    P, Q, N, U, V = s
    D = 1.0 + P * P
    J = (P + beta) * V + Q * U          # = (m/s0).Mv/a  , eq. (4.19)
    return [-Q,
            -2.0 * beta * N,
            0.0,
            -2.0 * V + 2.0 * P * J / D,
            -U]


def scalar_rhs_x(x, s, beta):
    """((1+x^4) V_x)_x = (2/beta - 2x^2) V, as a first-order system (V, W=(1+x^4)V_x)."""
    V, W = s
    return [W / (1.0 + x ** 4), (2.0 / beta - 2.0 * x ** 2) * V]


def run_stage(beta, x_tar, lam=0.0, n_out=4001):
    """Integrate one amplification stage. Returns dict of diagnostics."""
    # --- scalar form in x, exact and stiff-safe
    sol = solve_ivp(scalar_rhs_x, (0.0, x_tar), [1.0, lam * np.sqrt(beta)],
                    args=(beta,), method="Radau", rtol=1e-11, atol=1e-14,
                    dense_output=True)
    x = np.linspace(0.0, x_tar, n_out)
    V, W = sol.sol(x)
    Vx = W / (1.0 + x ** 4)

    # --- ray components (exact solution of the ideal ray system)
    tau = x / np.sqrt(beta)
    eps_placeholder = 0.0          # |m| to leading order ignores the eps*Q entry
    P0, Q0, N0 = x ** 2, -2.0 * beta * tau, np.ones_like(x)
    m_norm = np.sqrt(P0 ** 2 + N0 ** 2)           # |m|/s0, leading order
    v_norm = np.abs(V)                            # |v| ~ |V| (U,W carry eps)
    A = m_norm * v_norm                           # the amplitude |m||v| of eq. (4.12)

    i1 = np.searchsorted(x, 1.0)
    return dict(beta=beta, x_tar=x_tar, x=x, V=V, Vx=Vx, tau=tau,
                P0=P0, Q0=Q0, m_norm=m_norm, A=A,
                V_at_x1=V[min(i1, n_out - 1)],
                A_tar=A[-1], gain=A[-1] / A[0],
                r_tar=Vx[-1] / V[-1])            # direction ratio U/V at target


def check_eq_421(beta=0.01, tau_max=None):
    """Cross-check: integrate the (P,Q,N,U,V) system and the scalar eq. 4.21;
    they must agree.  This validates the recovered signs."""
    if tau_max is None:
        tau_max = 1.5 / np.sqrt(beta)
    s0 = [0.0, 0.0, 1.0, 0.0, 1.0]               # P=Q=0,N=1, U=lam=0, V=1
    a = solve_ivp(ideal_rhs_tau, (0, tau_max), s0, args=(beta,),
                  method="Radau", rtol=1e-11, atol=1e-14)
    b = solve_ivp(scalar_rhs_x, (0, np.sqrt(beta) * tau_max), [1.0, 0.0],
                  args=(beta,), method="Radau", rtol=1e-11, atol=1e-14)
    return a.y[4, -1], b.y[0, -1]


if __name__ == "__main__":
    print(__doc__.split("--- What this shows")[0])

    print("=" * 74)
    print("1. Consistency check: full (P,Q,N,U,V) system vs scalar eq. (4.21)")
    print("=" * 74)
    for beta in (1e-1, 1e-2, 1e-3):
        va, vb = check_eq_421(beta)
        print(f"  beta={beta:<8g}  V_full={va:.10e}   V_scalar={vb:.10e}"
              f"   rel.diff={abs(va-vb)/abs(vb):.2e}")

    print()
    print("=" * 74)
    print("2. Per-stage gain vs beta.   beta = 1/x_prev^2, target x_tar = x_new")
    print("   Paper eq. (4.22):  V(x=1) >= exp(b0/sqrt(beta)),  b0 absolute")
    print("=" * 74)
    print(f"  {'x_prev':>8} {'beta':>10} {'V(x=1)':>13} {'log V(x=1)':>12}"
          f" {'/x_prev':>9} {'|m||v| gain':>13} {'U/V(tar)':>10}")
    for x_prev in (2, 4, 8, 16, 32, 64, 128):
        beta = 1.0 / x_prev ** 2
        x_tar = 4.0 * x_prev          # a representative x_tar >= 2
        r = run_stage(beta, x_tar)
        lv = np.log(r["V_at_x1"])
        print(f"  {x_prev:>8} {beta:>10.3e} {r['V_at_x1']:>13.4e} {lv:>12.4f}"
              f" {lv/x_prev:>9.4f} {r['gain']:>13.4e} {r['r_tar']:>10.4f}")
    print()
    print("  -> log V(x=1)/x_prev converges to the absolute constant b0 ~ sqrt(2).")
    print("     Amplification per stage is exp(b0 * x_prev): exponential in the")
    print("     PREVIOUS stage's target.  Since x_j = j^2 x_{j-1}, the gains")
    print("     compound factorially.")
