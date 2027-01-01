"""
One EXACT amplification stage of the OpenAI Euler blowup paper (Section 4).

`amplification.py` integrates the leading-order ("ideal") system of eq. (4.17)
and (4.20).  Here we integrate the *exact* central system instead -- nothing
truncated -- and check the quantitative claims of Proposition 4.1:

  Claim 1  sign:      m . M v > 0 for tau >= 1                             (4.9)
  Claim 2  transfer:  a2/a = 1 + O(..)  and  beta2 * x_tar^2 = 1 + O(..)  (4.10)
  Claim 3  gain:      |m||v|(target) / |m||v|(activation) ~ exp(b x_prev)  (4.12)

--- The exact system ------------------------------------------------------

Parent gradient at the origin (eq. 4.3):

    M(t) = B(t) + h(t) q(t) p(t)^T + E(t),        |E| <= E*

with (p,q,n) the orthonormal frame carried by the OLDER field B (eq. 4.2):

    p_dot = -B^T p + B_pp p,   q_dot = -B q + 2 B_pq p + B_qq q,   n = p x q
    h_dot / h = B_pp - B_qq

and the packet's phase normal / transverse velocity (eq. 2.3, 4.1):

    m_dot = -M^T m,     v_dot = -M v + 2 m (m . M v)/|m|^2,     m . v = 0.

At activation:  m(t0) = s0 n(t0),  v(t0) = q(t0)   (the t0 = 0 prescription;
positive-history stages instead solve the displacement problem of Sec. 4.2 to
pick the endpoint, which only changes v(t0) by a bounded rotation).

--- Rescaling: why it is needed and why it loses nothing -------------------

h is astronomically larger than |B| (h_j = exp(x_(j-1)/j^5)), so M is
hopelessly badly scaled in raw coordinates -- putting h itself in the ODE
state destroys any integrator's error control.  The paper's substitution
(eq. 4.16) fixes this exactly:

    m_hat = R_f^T m = s0 diag(1, eps, 1) (P, Q, N)
    v_hat = R_f^T v =    diag(eps, 1, eps) (U, V, W)
    tau   = a (t - t0)/eps,   eps = sqrt(a/h*),   x = sqrt(beta) tau

Under it the rank-one shear term contributes exactly

    -eta Q e_p   to   dz/dtau,      -eta U e_q   to   dw/dtau,
    eta = h/h*,   because   eps^2 h* = a   ("h eps^2 = a", Sec. 4.3)

so we apply that term in closed form and never form h at all.  Every other
entry of the scaled system is O(1) or O(eps).  This is the exact system,
merely well-conditioned -- no term is dropped.

Second conditioning step: |v| grows like exp(b x_prev), which overflows the
integrator's error control by x_prev ~ 64.  The w-equation is exactly LINEAR
in w (the packet is passive -- p, q, eta, z do not depend on w), so we split

    w = exp(L) w_unit,   |w_unit| = 1,
    dw_unit/dtau = A w_unit - (w_unit . A w_unit) w_unit,
    dL/dtau      = w_unit . A w_unit

and read the amplification off L.  Again exact, not an approximation.

--- The base flow (Section 5.1) -------------------------------------------
The seed field is  u_B,0 = curl(-(1/3) chi_B(a) a x L_B a),  equal to L_B a
near the origin, with the trace-free

    L_B q = p + x0^{-2} n,     L_B p = L_B n = 0

so that at activation  a = B_pq = 1  and  beta = B_nq/a = x0^{-2}  exactly,
i.e. beta * x_prev^2 = 1 with x_prev = x0.  (Sections 5.1, 5.6.)
"""
import numpy as np
from scipy.integrate import solve_ivp

B_CONST = np.sqrt(2.0)            # the amplification constant b of eq. (4.22)

EP = np.array([1.0, 0.0, 0.0])    # e_p, e_q, e_n in the moving frame
EQ = np.array([0.0, 1.0, 0.0])


def base_B(x_prev):
    """B in the (p,q,n) basis: B q = p + x_prev^{-2} n, B p = B n = 0."""
    B = np.zeros((3, 3))
    B[0, 1] = 1.0                 # B_pq = a = 1
    B[2, 1] = x_prev ** -2.0      # B_nq = a * beta
    return B                      # trace-free by construction


def _unpack(s):
    """state = [p(3), q(3), eta(1), z(3)=(P,Q,N), w_unit(3), L(1)]"""
    return s[0:3], s[3:6], s[6], s[7:10], s[10:13], s[13]


def _frame(p, q, B):
    """Eq. (4.2) plus the frame matrix and S_f = R_f^T R_f_dot."""
    Bpp, Bpq, Bqq = p @ B @ p, p @ B @ q, q @ B @ q
    pd = -B.T @ p + Bpp * p
    qd = -B @ q + 2.0 * Bpq * p + Bqq * q
    n = np.cross(p, q)
    nd = np.cross(pd, q) + np.cross(p, qd)
    Rf = np.column_stack((p, q, n))
    Sf = Rf.T @ np.column_stack((pd, qd, nd))
    return pd, qd, n, Rf, Sf, Bpp, Bqq


def _pieces(s, eps, a, B, E):
    """The frame, the scaled vectors, and the 3x3 generator A of dw/dtau = A w."""
    p, q, eta, z, wu, L = _unpack(s)
    pd, qd, n, Rf, Sf, Bpp, Bqq = _frame(p, q, B)
    Bh = Rf.T @ (B + E) @ Rf                       # smooth part in the frame
    mh = np.array([z[0], eps * z[1], z[2]])        # = diag(1,eps,1) z
    c = eps / a                                    # d/dtau = c d/dt
    Dv = np.array([eps, 1.0, eps])                 # v_hat = diag(eps,1,eps) w
    iDv = 1.0 / Dv

    # m_hat . M_hat v_hat  as a row vector r acting on w:
    #   m.Mv = (Bh^T m_hat).(Dv w) + (a/eps) eta m_hat[1] w[0]
    r = Dv * (Bh.T @ mh) + (a / eps) * eta * mh[1] * EP

    # dw/dtau = A w:  smooth transport, rank-one shear, transversality projection
    A = (-c * (iDv[:, None] * (Bh + Sf) * Dv[None, :])
         - eta * np.outer(EQ, EP)
         + c * np.outer(iDv * (2.0 * mh / (mh @ mh)), r))

    return (p, q, eta, z, wu, L, pd, qd, n, Rf, Sf, Bh, Bpp, Bqq, mh, Dv, r, A)


def rhs(tau, s, eps, a, Bfun, Efun):
    """Exact central system in the scaled variables of eq. (4.16)."""
    t = eps * tau / a                              # physical time since t0
    (p, q, eta, z, wu, L, pd, qd, n, Rf, Sf, Bh, Bpp, Bqq,
     mh, Dv, r, A) = _pieces(s, eps, a, Bfun(t), Efun(t))
    c = eps / a
    iDm = np.array([1.0, 1.0 / eps, 1.0])

    # dz/dtau: smooth part, then the shear in closed form
    dz = -c * iDm * ((Bh - Sf).T @ mh) - eta * z[1] * EP

    # w = exp(L) w_unit with |w_unit| = 1
    Aw = A @ wu
    rate = wu @ Aw
    dwu = Aw - rate * wu

    return np.concatenate((c * pd, c * qd, [c * eta * (Bpp - Bqq)],
                           dz, dwu, [rate]))


def run_stage(x_prev, x_tar, h_star=1e24, E_star=0.0, Bdot_scale=0.0,
              seed=0, n_out=600):
    """Integrate one exact stage from activation (tau=0) to the target."""
    rng = np.random.default_rng(seed)
    a = 1.0
    beta = x_prev ** -2.0                          # so beta * x_prev^2 = 1
    eps = np.sqrt(a / h_star)                      # eq. (4.4)
    tau_tar = x_tar / np.sqrt(beta)                # x = sqrt(beta) tau
    B0 = base_B(x_prev)
    G_star = 1.0 + np.linalg.norm(B0)

    # |B_dot| <= C G*^2 is a hypothesis of (i), not a consequence; probe it.
    dB = rng.standard_normal((3, 3)); dB -= np.trace(dB) / 3.0 * np.eye(3)
    dB *= Bdot_scale * G_star ** 2 / max(np.linalg.norm(dB), 1e-300)
    Bfun = (lambda t: B0) if Bdot_scale == 0.0 else (lambda t: B0 + t * dB)

    Em = rng.standard_normal((3, 3))
    Em *= E_star / max(np.linalg.norm(Em), 1e-300)
    Efun = lambda t: Em

    s0 = np.concatenate((EP, EQ, [1.0],           # p=e_p, q=e_q, eta=1
                         [0.0, 0.0, 1.0],         # m = s0 n  -> z = (0,0,1)
                         [0.0, 1.0, 0.0],         # v = q     -> w_unit=(0,1,0)
                         [0.0]))                  # L = log|w| = 0

    sol = solve_ivp(rhs, (0.0, tau_tar), s0, args=(eps, a, Bfun, Efun),
                    method="DOP853", rtol=1e-12, atol=1e-13, dense_output=True)
    if not sol.success:
        raise RuntimeError(sol.message)

    tau = np.linspace(0.0, tau_tar, n_out)
    Y = sol.sol(tau)
    log_mn = np.log(np.linalg.norm(np.array([Y[7], eps * Y[8], Y[9]]), axis=0))
    # |v| = exp(L) |Dv w_unit|
    log_vn = Y[13] + np.log(np.linalg.norm(
        np.array([eps * Y[10], Y[11], eps * Y[12]]), axis=0))
    log_A = log_mn + log_vn                        # log of eq. (4.12) amplitude

    sgn = np.empty(n_out)                          # sign of m . M v (eq. 4.9)
    for i, ti in enumerate(tau):
        t = eps * ti / a
        pc = _pieces(Y[:, i], eps, a, Bfun(t), Efun(t))
        sgn[i] = pc[16] @ Y[10:13, i]              # r . w_unit, same sign as m.Mv

    # --- frame transfer at the target (Claim 2, eq. 4.10)
    (p, q, eta, z, wu, L, pd, qd, n, Rf, Sf, Bh, Bpp, Bqq,
     mh, Dv, r, A) = _pieces(Y[:, -1], eps, a, Bfun(eps * tau_tar / a),
                             Efun(0.0))
    vh = Dv * wu                                   # direction only; scale cancels
    Mvh = Bh @ vh + (a / eps) * eta * wu[0] * EQ
    p2h, q2h = mh / np.linalg.norm(mh), vh / np.linalg.norm(vh)
    n2h = np.cross(p2h, q2h)
    a2 = (mh @ Mvh) / (np.linalg.norm(mh) * np.linalg.norm(vh))   # p2 . M q2
    beta2 = (n2h @ Mvh / np.linalg.norm(vh)) / a2                 # (n2 . M q2)/a2
    # p2 . M p2 : the compression estimate (4.11), must stay negative
    Mp2 = Bh @ p2h + (a / eps) * eta * p2h[0] * EQ
    log_gain = log_A[-1] - log_A[0]
    return dict(
        x_prev=x_prev, x_tar=x_tar, h_star=h_star, eps=eps, beta=beta,
        tau=tau, x=np.sqrt(beta) * tau, log_m=log_mn, log_v=log_vn, log_A=log_A,
        log_gain=log_gain, gain=np.exp(min(log_gain, 700.0)),
        log_v_gain=log_vn[-1] - log_vn[0],
        log_gain_over_xprev=log_gain / x_prev,
        sign_ok=bool((sgn[tau >= 1.0] > 0).all()),
        transversality=abs(mh @ vh) / (np.linalg.norm(mh) * np.linalg.norm(vh)),
        a2=a2, a2_over_a=a2 / a, beta2=beta2, beta2_xtar2=beta2 * x_tar ** 2,
        p2_M_p2=p2h @ Mp2, eta_tar=eta,
        eps_Theta=eps * (2.0 + x_prev + x_tar * x_prev),   # Theta of eq. (4.4)
    )


if __name__ == "__main__":
    print(__doc__)
    print("=" * 102)
    print("EXACT stage, frozen older field, x_tar = 4 x_prev, h* = 1e24.")
    print("Claims 1-3 of Proposition 4.1, measured:")
    print("=" * 102)
    hdr = (f"{'x_prev':>7} {'x_tar':>7} {'eps*Theta':>10} {'log10 gain':>11} "
           f"{'log(gain)/x_prev':>17} {'a2/a':>10} {'beta2*xtar^2':>13} "
           f"{'m.Mv>0':>7} {'m.v':>8}")
    print(hdr); print("-" * len(hdr))
    for x_prev in (4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0):
        r = run_stage(x_prev, 4.0 * x_prev)
        print(f"{x_prev:>7.0f} {r['x_tar']:>7.0f} {r['eps_Theta']:>10.1e} "
              f"{r['log_gain']/np.log(10):>11.4g} {r['log_gain_over_xprev']:>17.4f} "
              f"{r['a2_over_a']:>10.6f} {r['beta2_xtar2']:>13.6f} "
              f"{str(r['sign_ok']):>7} {r['transversality']:>8.1e}")
    print()
    print("  a2/a -> 1 and beta2*x_tar^2 -> 1 : the target frame is a valid")
    print("  ACTIVATION frame for the next stage -- that is what closes the")
    print("  induction of Sec. 5.7.  m.v = 0 to round-off, so the projection")
    print("  term in (4.1) does its job.  log(gain)/x_prev -> b ~ sqrt(2).")

    print()
    print("=" * 102)
    print("Sensitivity: eq. (4.5) demands e* Theta^60 <= x_prev^-10, where")
    print("e* ~ C(eps Theta G*^2 + E* + ...).  Degrade h* and watch it break.")
    print("=" * 102)
    hdr2 = (f"{'h*':>10} {'eps*Theta':>10} {'log10 gain':>11} {'a2/a':>12} "
            f"{'beta2*xtar^2':>13} {'m.Mv>0':>8}")
    print(hdr2); print("-" * len(hdr2))
    for h_star in (1e24, 1e18, 1e14, 1e12, 1e10, 1e8, 1e6):
        r = run_stage(16.0, 64.0, h_star=h_star)
        print(f"{h_star:>10.0e} {r['eps_Theta']:>10.1e} "
              f"{r['log_gain']/np.log(10):>11.4f} "
              f"{r['a2_over_a']:>12.6f} {r['beta2_xtar2']:>13.6f} "
              f"{str(r['sign_ok']):>8}")

    print()
    print("=" * 102)
    print("Sensitivity to the older field drifting (hypothesis |B_dot| <= C G*^2)")
    print("and to the inherited packet error E* (both feed e* in eq. 4.5).")
    print("=" * 102)
    hdr3 = (f"{'Bdot scale':>11} {'E*':>10} {'log10 gain':>11} {'a2/a':>12} "
            f"{'beta2*xtar^2':>13} {'m.Mv>0':>8}")
    print(hdr3); print("-" * len(hdr3))
    for bd, es in ((0.0, 0.0), (1e3, 0.0), (1e9, 0.0), (1e12, 0.0),
                   (0.0, 1e-6), (0.0, 1e-2), (0.0, 1.0)):
        r = run_stage(16.0, 64.0, h_star=1e24, E_star=es, Bdot_scale=bd)
        print(f"{bd:>11.0e} {es:>10.0e} {r['log_gain']/np.log(10):>11.4f} "
              f"{r['a2_over_a']:>12.6f} {r['beta2_xtar2']:>13.6f} "
              f"{str(r['sign_ok']):>8}")
    print()
    print("  -> the transfer identities hold to O(e*).  The paper buys that margin")
    print("     with h_j = exp(x_(j-1)/j^5) (so eps_j is doubly-exponentially")
    print("     small) and with the frequency error |E| <= k_(j-1)^(-1/4).")
