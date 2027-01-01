"""
vortex_model.py
===============

Reduced analytical vortex models accompanying the report
"An Analytical Concentrating-Vortex Model Inspired by Finite-Time
Navier-Stokes Blow-Up Constructions".

Model 1: Lamb-Oseen viscous vortex (exact classical solution of the
         unforced 2D Navier-Stokes equations).

Model 2: Concentrating manufactured vortex (exact solution of the
         *forced* 3D Navier-Stokes equations by construction, exactly
         incompressible, with closed-form velocity, pressure, vorticity
         and kinetic energy).

All fields are closed-form and evaluable directly with NumPy.

Author: Z.ai -- generated for the user, 2026-09-16
License: MIT
"""

from __future__ import annotations

from dataclasses import dataclass, field

import numpy as np


# ---------------------------------------------------------------------------
# Model 2 parameters
# ---------------------------------------------------------------------------

@dataclass
class Params:
    """Parameter set for the concentrating vortex (Model 2).

    T    : target concentration time
    nu   : kinematic viscosity
    beta : radial core exponent,        ell(t) = l0 * s^beta
    delta: axial length exponent,       L(t)   = L0 * s^delta
    gamma: amplitude exponent (fixed to 1/2 for both swirl and
           streamfunction amplitudes in this model)
    eps  : engineering regularization, s = (T-t)/T + eps  > 0
    """
    T: float = 1.0
    nu: float = 1.0
    beta: float = 0.25
    delta: float = 0.50
    l0: float = 0.20
    L0: float = 1.00
    V0: float = 1.00
    A0: float = 1.00
    eps: float = 1.0e-6
    p_inf: float = 0.0


# ---------------------------------------------------------------------------
# Model 2: concentrating manufactured vortex
# ---------------------------------------------------------------------------

class ConcentratingVortex:
    """Closed-form concentrating vortex (Model 2).

    Remaining-time variable
        s(t) = (T - t)/T + eps                       (>= eps > 0)

    Scales
        ell(t) = l0 s^beta          (radial core radius)
        L(t)   = L0 s^delta         (axial half-length)
        V(t)   = V0 s^-1/2          (swirl amplitude)
        A(t)   = A0 s^-1/2          (streamfunction amplitude)

    Streamfunction (Stokes, axisymmetric):
        psi = A(t) r^2 z exp(-r^2/(2 ell^2) - z^2/(2 L^2))

    Velocity (exactly incompressible):
        u_r   = -(1/r) dpsi/dz = -A r (1 - z^2/L^2) E
        u_z   = +(1/r) dpsi/dr = +A z (2 - r^2/ell^2) E
        u_th  = V (r/ell) exp(-r^2/(2 ell^2)) exp(-z^2/(2 L^2))
        E     = exp(-r^2/(2 ell^2) - z^2/(2 L^2))

    Pressure (leading centrifugal balance dp/dr = u_th^2 / r at fixed z):
        p = p_inf - (V^2/2) exp(-r^2/ell^2) exp(-z^2/L^2)
    """

    def __init__(self, p: Params | None = None):
        self.p = p or Params()

    # -- scales -------------------------------------------------------------

    def s(self, t):
        """Regularized remaining-time variable s(t) = (T-t)/T + eps."""
        return (self.p.T - t) / self.p.T + self.p.eps

    def ell(self, t):
        """Radial core radius."""
        return self.p.l0 * self.s(t) ** self.p.beta

    def L(self, t):
        """Axial half-length."""
        return self.p.L0 * self.s(t) ** self.p.delta

    def V(self, t):
        """Swirl amplitude (peak swirl is V(t) * exp(-1/2))."""
        return self.p.V0 * self.s(t) ** (-0.5)

    def A(self, t):
        """Streamfunction amplitude."""
        return self.p.A0 * self.s(t) ** (-0.5)

    # -- cylindrical fields ---------------------------------------------------

    def u_cyl(self, r, z, t):
        """Cylindrical velocity components (u_r, u_theta, u_z)."""
        r = np.asarray(r, dtype=float)
        z = np.asarray(z, dtype=float)
        P = self.p
        ell, L, A, V = self.ell(t), self.L(t), self.A(t), self.V(t)
        E = np.exp(-r ** 2 / (2 * ell ** 2) - z ** 2 / (2 * L ** 2))
        u_r = -A * r * (1.0 - z ** 2 / L ** 2) * E
        u_th = V * (r / ell) * np.exp(-r ** 2 / (2 * ell ** 2)) \
               * np.exp(-z ** 2 / (2 * L ** 2))
        u_z = A * z * (2.0 - r ** 2 / ell ** 2) * E
        return u_r, u_th, u_z

    def pressure(self, r, z, t):
        """Closed-form pressure (centrifugal balance, ambient p_inf)."""
        r = np.asarray(r, dtype=float)
        z = np.asarray(z, dtype=float)
        V = self.V(t)
        ell = self.ell(t)
        L = self.L(t)
        return self.p.p_inf - 0.5 * V ** 2 \
            * np.exp(-r ** 2 / ell ** 2) * np.exp(-z ** 2 / L ** 2)

    def vorticity_cyl(self, r, z, t):
        """Cylindrical vorticity components (w_r, w_theta, w_z)."""
        P = self.p
        r = np.asarray(r, dtype=float)
        z = np.asarray(z, dtype=float)
        ell, L, A, V = self.ell(t), self.L(t), self.A(t), self.V(t)
        Ez = np.exp(-z ** 2 / (2 * L ** 2))
        Er = np.exp(-r ** 2 / (2 * ell ** 2))
        u_th = V * (r / ell) * Er * Ez
        E = Er * Ez
        w_r = (z / L ** 2) * u_th
        w_th = A * z * E * (3.0 * z / L ** 2 - z ** 3 / L ** 4
                            - r ** 3 / ell ** 4 + 4.0 * r / ell ** 2)
        w_z = (V / ell) * (2.0 - r ** 2 / ell ** 2) * Er * Ez
        return w_r, w_th, w_z

    # -- Cartesian fields (y = 0 plane or full 3D) ---------------------------

    def u_cart(self, x, y, z, t):
        """Cartesian velocity components (U, V, W); analytic everywhere."""
        P = self.p
        x = np.asarray(x, dtype=float)
        y = np.asarray(y, dtype=float)
        z = np.asarray(z, dtype=float)
        ell, L, A, V = self.ell(t), self.L(t), self.A(t), self.V(t)
        r2 = x ** 2 + y ** 2
        E = np.exp(-r2 / (2 * ell ** 2) - z ** 2 / (2 * L ** 2))
        Ez = np.exp(-z ** 2 / (2 * L ** 2))
        # meridional part: u_r e_r with u_r = -A r (1 - z^2/L^2) E
        U_mer = -A * x * (1.0 - z ** 2 / L ** 2) * E
        V_mer = -A * y * (1.0 - z ** 2 / L ** 2) * E
        # swirl part: u_th e_th with u_th/r -> V/ell smooth at axis
        U_sw = -(V / ell) * y * np.exp(-r2 / (2 * ell ** 2)) * Ez
        V_sw = +(V / ell) * x * np.exp(-r2 / (2 * ell ** 2)) * Ez
        W = A * z * (2.0 - r2 / ell ** 2) * E
        return U_mer + U_sw, V_mer + V_sw, W

    def pressure_cart(self, x, y, z, t):
        """Pressure as a function of Cartesian (x, y, z) and time."""
        ell = self.ell(t)
        L = self.L(t)
        V = self.V(t)
        r2 = x ** 2 + y ** 2
        return self.p.p_inf - 0.5 * V ** 2 \
            * np.exp(-r2 / ell ** 2) * np.exp(-np.asarray(z) ** 2 / L ** 2)

    # -- analytic integral quantities -----------------------------------------

    def energy_closed_form(self, t):
        """Closed-form kinetic energy (infinite domain).

        E(t) = pi^{3/2} [ V^2 ell^2 L / 2
                         + 3 A^2 ell^4 L / 8
                         + A^2 ell^2 L^3 / 2 ]
        """
        V, A = self.V(t), self.A(t)
        ell, L = self.ell(t), self.L(t)
        return np.pi ** 1.5 * (0.5 * V ** 2 * ell ** 2 * L
                               + 0.375 * A ** 2 * ell ** 4 * L
                               + 0.5 * A ** 2 * ell ** 2 * L ** 3)

    def energy_quadrature(self, t, r_max=None, z_max=None, nr=800, nz=800):
        """Numerically integrated kinetic energy (validation of the
        closed form).  Integrates 0.5*|u|^2 over (r, z) with the
        cylindrical measure 2*pi*r dr dz."""
        P = self.p
        if r_max is None:
            r_max = 6.0 * self.ell(t) * 2
        if z_max is None:
            z_max = 6.0 * self.L(t) * 2
        r = np.linspace(1e-8, r_max, nr)
        z = np.linspace(-z_max, z_max, nz)
        R, Z = np.meshgrid(r, z, indexing="ij")
        u_r, u_th, u_z = self.u_cyl(R, Z, t)
        integrand = 0.5 * (u_r ** 2 + u_th ** 2 + u_z ** 2) * R
        return 2.0 * np.pi * np.trapezoid(
            np.trapezoid(integrand, z, axis=1), r, axis=0)

    def enstrophy_quadrature(self, t, r_max=None, z_max=None, nr=800, nz=800):
        """Numerically integrated enstrophy 0.5*|omega|^2."""
        if r_max is None:
            r_max = 6.0 * self.ell(t) * 2
        if z_max is None:
            z_max = 6.0 * self.L(t) * 2
        r = np.linspace(1e-8, r_max, nr)
        z = np.linspace(-z_max, z_max, nz)
        R, Z = np.meshgrid(r, z, indexing="ij")
        w_r, w_th, w_z = self.vorticity_cyl(R, Z, t)
        integrand = 0.5 * (w_r ** 2 + w_th ** 2 + w_z ** 2) * R
        return 2.0 * np.pi * np.trapezoid(
            np.trapezoid(integrand, z, axis=1), r, axis=0)

    def omega_inf(self, t, r_max=None, z_max=None, nr=600, nz=600):
        """Numerical max-norm of vorticity ||omega||_inf (BKM quantity)."""
        if r_max is None:
            r_max = 4.0 * self.ell(t) * 2
        if z_max is None:
            z_max = 4.0 * self.L(t) * 2
        r = np.linspace(0.0, r_max, nr)
        z = np.linspace(-z_max, z_max, nz)
        R, Z = np.meshgrid(r, z, indexing="ij")
        w_r, w_th, w_z = self.vorticity_cyl(R, Z, t)
        return float(np.max(np.sqrt(w_r ** 2 + w_th ** 2 + w_z ** 2)))

    # -- derived scales --------------------------------------------------------

    def Re(self, t):
        """Swirl Reynolds number Re = V * ell / nu."""
        return self.V(t) * self.ell(t) / self.p.nu

    def peak_swirl(self, t):
        """Peak swirl speed u_th,max = V(t) * exp(-1/2) at r = ell(t)."""
        return self.V(t) * np.exp(-0.5)


# ---------------------------------------------------------------------------
# Model 1: Lamb-Oseen vortex (exact unforced 2D NS solution)
# ---------------------------------------------------------------------------

@dataclass
class LambOseenParams:
    Gamma: float = 1.0        # circulation
    nu: float = 1.0           # viscosity
    t0: float = 1.0           # virtual origin (avoid t -> 0 singularity)
    rc0: float = 1.0          # core radius at t = t0
    p_inf: float = 0.0


class LambOseen:
    """Classical Lamb-Oseen vortex.

    u_th(r, t) = Gamma/(2 pi r) [1 - exp(-r^2 / rc(t)^2)]
    rc(t)^2    = rc0^2 + 4 nu (t - t0)
    w_z(r, t)  = Gamma/(pi rc^2) exp(-r^2 / rc^2)

    Exact solution of the unforced 2D Navier-Stokes equations
    (Lamb 1932, sec. 334a).  Peak swirl at r ~ 1.1206 rc.
    """

    def __init__(self, p: LambOseenParams | None = None):
        self.p = p or LambOseenParams()

    def rc(self, t):
        return np.sqrt(self.p.rc0 ** 2 + 4.0 * self.p.nu * (t - self.p.t0))

    def u_theta(self, r, t):
        r = np.asarray(r, dtype=float)
        rc = self.rc(t)
        G = self.p.Gamma
        out = np.where(r > 1e-12,
                       G / (2 * np.pi * np.maximum(r, 1e-300))
                       * (1.0 - np.exp(-r ** 2 / rc ** 2)),
                       0.0)
        return out

    def u_theta_dt(self, r, t):
        """Analytic time derivative of the swirl."""
        r = np.asarray(r, dtype=float)
        rc = self.rc(t)
        G, nu = self.p.Gamma, self.p.nu
        safe_r = np.maximum(r, 1e-300)
        out = np.where(r > 1e-12,
                       -2.0 * nu * G * safe_r / (np.pi * rc ** 4)
                       * np.exp(-r ** 2 / rc ** 2),
                       0.0)
        return out

    def omega_z(self, r, t):
        rc = self.rc(t)
        G = self.p.Gamma
        return G / (np.pi * rc ** 2) * np.exp(-np.asarray(r) ** 2 / rc ** 2)

    def pressure(self, r, t):
        """Pressure from the radial balance dp/dr = u_th^2 / r
        (numeric quadrature from r to infinity, ambient p_inf)."""
        r = np.asarray(r, dtype=float)
        scalar = (r.ndim == 0)
        ri = np.atleast_1d(r).astype(float)
        p = np.empty_like(ri)
        r_inf = self.rc(t) * 30.0
        for i, rr in enumerate(ri):
            s = np.linspace(rr, r_inf, 4000)
            u = self.u_theta(s, t)
            integrand = np.where(s > 1e-12, u ** 2 / np.maximum(s, 1e-300), 0.0)
            p[i] = self.p.p_inf - np.trapezoid(integrand, s)
        return p[0] if scalar else p

    def u_cart_2d(self, x, y, t):
        """2D Cartesian velocity (U, V) of the Lamb-Oseen vortex."""
        x = np.asarray(x, dtype=float)
        y = np.asarray(y, dtype=float)
        G = self.p.Gamma
        r2 = x ** 2 + y ** 2
        rc2 = self.rc(t) ** 2
        fac = (1.0 - np.exp(-r2 / rc2)) / (2.0 * np.pi * np.maximum(r2, 1e-300))
        fac = np.where(r2 > 1e-24, fac * G, 0.0)
        return -y * fac, x * fac

    def enstrophy(self, t):
        """Enstrophy 0.5 * int w_z^2 dA  (finite, decays like 1/t)."""
        rc = self.rc(t)
        G = self.p.Gamma
        # int w_z^2 2 pi r dr = G^2/(pi rc^2) * (1/2) ... analytic:
        # int_0^inf exp(-2 r^2/rc^2) r dr = rc^2/4
        wz0 = G / (np.pi * rc ** 2)
        return 0.5 * 2 * np.pi * wz0 ** 2 * (rc ** 2 / 4.0)


# ---------------------------------------------------------------------------
# Self-test / quick summary
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    cv = ConcentratingVortex()
    print("Concentrating vortex: closed-form checks")
    print(f"{'t':>6} {'s':>10} {'ell':>8} {'L':>8} {'V':>9} "
          f"{'peak u_th':>10} {'E_cf':>10} {'E_quad':>10} {'rel.err':>10}")
    for t in [0.0, 0.5, 0.9, 0.99]:
        Ecf = cv.energy_closed_form(t)
        Eq = cv.energy_quadrature(t, nr=600, nz=600)
        print(f"{t:6.2f} {cv.s(t):10.2e} {cv.ell(t):8.4f} {cv.L(t):8.4f} "
              f"{cv.V(t):9.4f} {cv.peak_swirl(t):10.4f} "
              f"{Ecf:10.5f} {Eq:10.5f} {abs(Ecf - Eq) / Ecf:10.2e}")

    print("\nEnergy boundedness (closed form):")
    for t in [0.0, 0.9, 0.999]:
        print(f"  t={t:6.3f}  E = {cv.energy_closed_form(t):.5f}")

    print("\nEnstrophy growth (quadrature):")
    for t in [0.0, 0.9, 0.999]:
        print(f"  t={t:6.3f}  Z = {cv.enstrophy_quadrature(t):.4e}")

    lo = LambOseen()
    print("\nLamb-Oseen: peak swirl decays, core spreads")
    for t in [1.5, 3.0, 6.0]:
        rc = lo.rc(t)
        r = np.linspace(1e-6, 6 * rc, 20000)
        print(f"  t={t:5.1f}  rc={rc:.4f}  max u_th="
              f"{lo.u_theta(r, t).max():.4f}  Z={lo.enstrophy(t):.4e}")
