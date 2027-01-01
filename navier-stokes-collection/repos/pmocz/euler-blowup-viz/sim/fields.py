"""
The concrete velocity fields of the OpenAI Euler blowup construction.

Two things here are literally the paper's objects:

  base_velocity   the seed datum u_B,0 = curl(-(1/3) chi_B(a) a x L_B a)   (5.1)
  packet_velocity the leading oscillatory increment
                  w_lead = (ell alpha/k) chi_1(y) v(t,y) f_delta(k m0 . y)  (2.4)

Everything is in the orthonormal frame (p, q, n) = (e1, e2, e3).

Gevrey-2 cutoffs (Sec. 3.1): built from exp(-1/z), whose Cauchy estimates give
the required C^{n+1}(n!)^2 derivative bounds.  chi_1 has support |y| < 1/2 with
chi_1(0) = 1; chi_B equals one near the origin.

The profile f_delta (eq. 3.4) is the odd primitive of
    h_delta(theta) = (delta^{-1} g(theta/delta) - c_g)/(1 - c_g delta)
with g an even bump, g(0) = 1, and c_g = <delta^{-1} g(theta/delta)>_theta
independent of delta.  So f'_delta(0) = 1/delta while f'_delta >= -C: a tall
narrow positive spike, a shallow bounded negative elsewhere.  That asymmetry is
exactly what makes the leading pressure-Hessian increment (2.7) negative
semidefinite where it is large while its positive part stays summable.
"""
import numpy as np

__all__ = ["L_B", "chi_B", "chi_1", "f_delta", "base_velocity",
           "base_velocity_gradient", "packet_velocity", "smoothstep"]


# ------------------------------------------------------------ Gevrey-2 pieces
def _g(z):
    """exp(-1/z) for z > 0, else 0."""
    z = np.asarray(z, dtype=float)
    out = np.zeros_like(z)
    m = z > 0
    with np.errstate(over="ignore", under="ignore"):
        out[m] = np.exp(-1.0 / z[m])
    return out


def smoothstep(z, deriv=False):
    """Smooth (Gevrey-2) transition: 0 for z<=0, 1 for z>=1."""
    z = np.asarray(z, dtype=float)
    a, b = _g(z), _g(1.0 - z)
    s = a + b
    inner = (z > 0) & (z < 1) & (s > 0)
    if not deriv:
        out = np.where(z >= 1.0, 1.0, 0.0)
        out = np.where(inner, np.divide(a, s, out=np.zeros_like(a), where=s > 0),
                       out)
        return out
    d = np.zeros_like(z)
    zz = np.where(inner, z, 0.5)
    num = a * b * (1.0 / zz ** 2 + 1.0 / (1.0 - zz) ** 2)
    d = np.where(inner, np.divide(num, s ** 2, out=np.zeros_like(num),
                                  where=s > 0), 0.0)
    return d


def _bump(z, deriv=False):
    """Even bump, = 1 at 0, supported in |z| <= 1.  bump = smoothstep(1-|z|)."""
    z = np.asarray(z, dtype=float)
    if not deriv:
        return smoothstep(1.0 - np.abs(z))
    return -np.sign(z) * smoothstep(1.0 - np.abs(z), deriv=True)


def chi_B(a_norm, r1=1.0, r2=2.0, deriv=False):
    """Even cutoff, = 1 for |a| <= r1, = 0 for |a| >= r2.  a_norm = |a|."""
    t = (np.asarray(a_norm, dtype=float) - r1) / (r2 - r1)
    if not deriv:
        return 1.0 - smoothstep(t)
    return -smoothstep(t, deriv=True) / (r2 - r1)


def chi_1(y_norm, deriv=False):
    """Sec. 3.1 cutoff: supp in |y| < 1/2, chi_1(0) = 1."""
    t = 2.0 * np.asarray(y_norm, dtype=float)          # |y| = 1/2  ->  t = 1
    if not deriv:
        return _bump(t)
    return 2.0 * _bump(t, deriv=True)


def f_delta(theta, delta=0.15, deriv=0, n_quad=200_001):
    """Eq. (3.4).  deriv=0 -> f_delta, deriv=1 -> f'_delta.

    f'_delta(0) = 1/delta, f'_delta >= -C, f_delta odd with zero mean.
    """
    theta = np.asarray(theta, dtype=float)
    # c_g = <delta^{-1} g(theta/delta)>_theta = (1/2pi) int g(s) ds
    s = np.linspace(-1.0, 1.0, n_quad)
    c_g = np.trapezoid(_bump(s), s) / (2.0 * np.pi)

    def h(th):
        th = (th + np.pi) % (2.0 * np.pi) - np.pi          # wrap to (-pi, pi]
        return (_bump(th / delta) / delta - c_g) / (1.0 - c_g * delta)

    if deriv == 1:
        return h(theta)
    # odd primitive of h, by quadrature on (-pi, pi]
    grid = np.linspace(-np.pi, np.pi, n_quad)
    F = np.concatenate(([0.0], np.cumsum(np.diff(grid) * 0.5 *
                                         (h(grid[:-1]) + h(grid[1:])))))
    F -= np.interp(0.0, grid, F)                            # f_delta(0) = 0
    th = (theta + np.pi) % (2.0 * np.pi) - np.pi
    return np.interp(th, grid, F)


# ------------------------------------------------------------- the base flow
def L_B(beta):
    """Trace-free L_B: L_B q = p + beta n, L_B p = L_B n = 0.   (Sec. 5.1)

    beta = x0^{-2}, so a = B_pq = 1 and beta = B_nq/a exactly.
    """
    M = np.zeros((3, 3))
    M[0, 1] = 1.0
    M[2, 1] = beta
    return M


def base_velocity(a, beta, r1=1.0, r2=2.0):
    """u_B,0 = curl(-(1/3) chi_B(|a|) a x L_B a),  eq. (5.1).

    Using curl(chi V) = chi curl V + grad chi x V and curl(a x L_B a) = -3 L_B a:
        u = chi_B L_B a - (1/3) chi_B'(|a|) a_hat x (a x L_B a)

    `a` has shape (..., 3).  Returns the same shape.  Exactly divergence-free
    and odd; equals L_B a wherever chi_B = 1.
    """
    a = np.asarray(a, dtype=float)
    La = a @ L_B(beta).T
    rn = np.linalg.norm(a, axis=-1)
    ahat = np.divide(a, rn[..., None], out=np.zeros_like(a), where=rn[..., None] > 0)
    cross2 = np.cross(ahat, np.cross(a, La))
    return chi_B(rn, r1, r2)[..., None] * La \
        - (1.0 / 3.0) * chi_B(rn, r1, r2, deriv=True)[..., None] * cross2


def base_velocity_gradient(a, beta, h=1e-6, **kw):
    """grad u_B,0 by central differences.  Returns shape (..., 3, 3):
    G[..., i, j] = d u_i / d a_j."""
    a = np.asarray(a, dtype=float)
    G = np.empty(a.shape[:-1] + (3, 3))
    for j in range(3):
        e = np.zeros(3); e[j] = h
        G[..., :, j] = (base_velocity(a + e, beta, **kw)
                        - base_velocity(a - e, beta, **kw)) / (2.0 * h)
    return G


# ----------------------------------------------------------------- the packet
def packet_velocity(a, ell, k, alpha, delta, m0, v, t_is_zero=True):
    """w_lead of eq. (2.4) at t = 0 (where X = identity, so y = a/ell):

        w_lead(a) = (ell alpha / k) chi_1(a/ell) v f_delta(k m0 . a/ell)

    `a` has shape (..., 3); m0 (unit phase normal) and v (transverse, m0.v = 0)
    are length-3.  Support: |a| <= ell/2.
    """
    a = np.asarray(a, dtype=float)
    y = a / ell
    theta = k * (y @ np.asarray(m0, dtype=float))
    amp = (ell * alpha / k) * chi_1(np.linalg.norm(y, axis=-1)) \
        * f_delta(theta, delta)
    return amp[..., None] * np.asarray(v, dtype=float)
