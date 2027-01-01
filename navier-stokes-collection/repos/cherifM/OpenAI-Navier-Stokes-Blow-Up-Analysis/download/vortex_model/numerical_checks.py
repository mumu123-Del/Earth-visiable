"""
numerical_checks.py
===================

Independent numerical cross-validation of the symbolic manufactured
force, plus time-history data export for the report figures.

N1  Pipeline consistency: analytic u_cart (vortex_model.py) vs
    symbolic lambdified U_sym (forcing_funcs.py) agree to machine eps.
N2  Manufactured-force verification: assemble NS(u, p) with 2nd-order
    central finite differences applied to the *analytic* fields and
    compare against the symbolic f.  Residual -> 0 at O(h^2).
N3  Discrete incompressibility: FD divergence -> 0 at O(h^2).
N4  Lamb-Oseen exactness: 2D NS residual with FD operators applied to
    the analytic Lamb-Oseen fields -> 0 at O(h^2).
N5  Histories: energy (closed form), enstrophy and ||omega||_inf
    (quadrature), Reynolds number; exported to history.npz.
"""

from __future__ import annotations

import os

import numpy as np

from vortex_model import ConcentratingVortex, LambOseen, Params

HERE = os.path.dirname(os.path.abspath(__file__))


def lap2(f, h):
    """2nd-order 2D Laplacian of scalar field f (interior)."""
    return (f[2:, 1:-1] - 2 * f[1:-1, 1:-1] + f[:-2, 1:-1]
            + f[1:-1, 2:] - 2 * f[1:-1, 1:-1] + f[1:-1, :-2]) / h ** 2


def ddx(f, h):
    """d/dx along axis 0 (grids built with indexing='ij')."""
    return (f[2:, 1:-1] - f[:-2, 1:-1]) / (2 * h)


def ddy(f, h):
    """d/dy along axis 1 (grids built with indexing='ij')."""
    return (f[1:-1, 2:] - f[1:-1, :-2]) / (2 * h)


_FUNS_CACHE = None


def check_manufactured_force(h=0.05, t=0.9, verbose=True):
    """N1+N2+N3 on the (x, z) plane at y = 0.  Returns residual norm."""
    global _FUNS_CACHE
    cv = ConcentratingVortex()
    s_val = cv.s(t)

    # symbolic manufactured force via the sympy pipeline (built once)
    if _FUNS_CACHE is None:
        from symbolic_forcing import build_lambdified
        _FUNS_CACHE = build_lambdified()
    funs = _FUNS_CACHE
    f_U, f_V, f_W = funs["f_U"], funs["f_V"], funs["f_W"]
    U_sym, V_sym, W_sym = funs["U_sym"], funs["V_sym"], funs["W_sym"]

    # N1: pipeline consistency
    pts = np.array([[0.31, -0.17, 0.44], [0.05, 0.02, -0.21],
                    [-0.4, 0.0, 0.9], [0.0, 0.0, 0.0]])
    diff_max = 0.0
    for px, py, pz in pts:
        a = cv.u_cart(px, py, pz, t)
        b = (float(U_sym(px, py, pz, s_val)),
             float(V_sym(px, py, pz, s_val)),
             float(W_sym(px, py, pz, s_val)))
        diff_max = max(diff_max, max(abs(ai - bi) for ai, bi in zip(a, b)))
    if verbose:
        print(f"N1  analytic vs symbolic velocity  max|diff| = {diff_max:.3e}")

    # grid on (x, z), y = 0
    x = np.arange(-0.8, 0.8 + h / 2, h)
    z = np.arange(-1.2, 1.2 + h / 2, h)
    X, Z = np.meshgrid(x, z, indexing="ij")
    Y = np.zeros_like(X)

    Ua, Va, Wa = cv.u_cart(X, Y, Z, t)          # analytic fields
    Pa = cv.pressure_cart(X, Y, Z, t)

    # symbolic manufactured force on interior nodes
    F = np.stack([f_U(X, Y, Z, s_val), f_V(X, Y, Z, s_val),
                  f_W(X, Y, Z, s_val)], axis=0)
    Fi = F[:, 1:-1, 1:-1]

    # FD assembly of NS(u, p) on a thin 3D box (y in {-h, 0, +h})
    dt = 1.0e-4
    Up, Vp, Wp = cv.u_cart(X, Y, Z, t + dt)
    Um, Vm, Wm = cv.u_cart(X, Y, Z, t - dt)
    Ut = (Up - Um) / (2 * dt)
    Vt = (Vp - Vm) / (2 * dt)
    Wt = (Wp - Wm) / (2 * dt)

    def ddz(f, h_):
        return (f[:, 1:-1, 2:] - f[:, 1:-1, :-2]) / (2 * h_)

    nu = cv.p.nu
    hy = h
    ys = np.array([-hy, 0.0, hy])
    nx, nz = X.shape
    Ubox = np.empty((nx, 3, nz)); Vbox = np.empty((nx, 3, nz))
    Wbox = np.empty((nx, 3, nz)); Pbox = np.empty((nx, 3, nz))
    for j, yv in enumerate(ys):
        a, b, c = cv.u_cart(X, np.full_like(X, yv), Z, t)
        Ubox[:, j, :] = a; Vbox[:, j, :] = b; Wbox[:, j, :] = c
        Pbox[:, j, :] = cv.pressure_cart(X, np.full_like(X, yv), Z, t)

    # Every box operator below consumes an (nx, 3, nz) array and returns
    # center-plane interior values of shape (nx-2, nz-2):  x- and z-
    # derivatives are taken on the middle y-plane (j = 1); the y-derivative
    # straddles the thin box (j = 0 vs j = 2), which is exactly the
    # central difference / (2*hy).
    def ddx3(f):
        return (f[2:, 1, 1:-1] - f[:-2, 1, 1:-1]) / (2 * h)

    def ddy3(f):
        return (f[1:-1, 2, 1:-1] - f[1:-1, 0, 1:-1]) / (2 * hy)

    def ddz3(f):
        return (f[1:-1, 1, 2:] - f[1:-1, 1, :-2]) / (2 * h)

    def lap3(f):
        return ((f[2:, 1, 1:-1] - 2 * f[1:-1, 1, 1:-1] + f[:-2, 1, 1:-1]) / h ** 2
                + (f[1:-1, 2, 1:-1] - 2 * f[1:-1, 1, 1:-1]
                   + f[1:-1, 0, 1:-1]) / hy ** 2
                + (f[1:-1, 1, 2:] - 2 * f[1:-1, 1, 1:-1]
                   + f[1:-1, 1, :-2]) / h ** 2)

    Uc = Ubox[1:-1, 1, 1:-1]; Vc_ = Vbox[1:-1, 1, 1:-1]
    Wc = Wbox[1:-1, 1, 1:-1]

    NS = np.stack([
        Ut[1:-1, 1:-1]
        + Uc * ddx3(Ubox) + Vc_ * ddy3(Ubox) + Wc * ddz3(Ubox)
        - nu * lap3(Ubox) + ddx3(Pbox),
        Vt[1:-1, 1:-1]
        + Uc * ddx3(Vbox) + Vc_ * ddy3(Vbox) + Wc * ddz3(Vbox)
        - nu * lap3(Vbox) + ddy3(Pbox),
        Wt[1:-1, 1:-1]
        + Uc * ddx3(Wbox) + Vc_ * ddy3(Wbox) + Wc * ddz3(Wbox)
        - nu * lap3(Wbox) + ddz3(Pbox),
    ], axis=0)

    resid = NS - Fi
    res_inf = float(np.max(np.abs(resid)))

    # N3: discrete divergence
    div = ddx3(Ubox) + ddy3(Vbox) + ddz3(Wbox)
    div_inf = float(np.max(np.abs(div)))

    # unforced residual (the manufactured force itself)
    f_inf = float(np.max(np.abs(Fi)))

    if verbose:
        print(f"N2  ||NS_FD(u,p) - f_sym||_inf = {res_inf:.3e}  (h={h})")
        print(f"N3  ||div_FD u||_inf           = {div_inf:.3e}")
        print(f"    unforced residual ||f||_inf = {f_inf:.3e}")
    return res_inf, div_inf, f_inf


def convergence_study():
    """N2/N3 rates over a refinement sequence."""
    print("\nConvergence study (t = 0.9, y = 0 plane):")
    print(f"{'h':>8} {'||NS_FD - f||':>14} {'rate':>6} "
          f"{'||div u||':>12} {'rate':>6}")
    hs = [0.1, 0.05, 0.025, 0.0125]
    prev_r = prev_d = None
    rows = []
    for h in hs:
        r, d, fmax = check_manufactured_force(h=h)
        rate_r = np.log2(prev_r / r) if prev_r else float("nan")
        rate_d = np.log2(prev_d / d) if prev_d else float("nan")
        print(f"{h:8.4f} {r:14.4e} {rate_r:6.2f} {d:12.4e} {rate_d:6.2f}")
        prev_r, prev_d = r, d
        rows.append((h, r, d, fmax))
    return rows


def check_lamb_oseen(h=0.05, t=3.0, verbose=True):
    """N4: 2D NS residual for the Lamb-Oseen vortex with FD operators."""
    lo = LambOseen()
    x = np.arange(-1.5 + h / 2, 1.5, h)   # offset grid avoids r = 0
    y = np.arange(-1.5 + h / 2, 1.5, h)
    X, Y = np.meshgrid(x, y, indexing="ij")

    Ua, Va = lo.u_cart_2d(X, Y, t)
    r = np.sqrt(X ** 2 + Y ** 2)
    # u = f(r, t) e_theta ;  du/dt = df/dt e_theta  with f = u_th(r, t)
    # so dU/dt = u_theta_dt * (-y / r),  dV/dt = u_theta_dt * (x / r)
    Ut_x = np.where(r > 1e-12, lo.u_theta_dt(r, t) * (-Y / np.maximum(r, 1e-300)), 0.0)
    Ut_y = np.where(r > 1e-12, lo.u_theta_dt(r, t) * (X / np.maximum(r, 1e-300)), 0.0)

    nu = lo.p.nu
    # pressure gradient: dp/dr = u_th^2 / r  ->  grad p = (u_th^2 / r)(x, y)/r
    u_th = lo.u_theta(r, t)
    # grad p = (dp/dr) e_r = (u_th^2 / r) (x, y) / r
    gpx = np.where(r > 1e-12, u_th ** 2 * X / np.maximum(r ** 2, 1e-300), 0.0)
    gpy = np.where(r > 1e-12, u_th ** 2 * Y / np.maximum(r ** 2, 1e-300), 0.0)

    # convective terms evaluated at interior nodes
    conv_x = Ua[1:-1, 1:-1] * ddx(Ua, h) + Va[1:-1, 1:-1] * ddy(Ua, h)
    conv_y = Ua[1:-1, 1:-1] * ddx(Va, h) + Va[1:-1, 1:-1] * ddy(Va, h)
    nsx = Ut_x[1:-1, 1:-1] + conv_x - nu * lap2(Ua, h) + gpx[1:-1, 1:-1]
    nsy = Ut_y[1:-1, 1:-1] + conv_y - nu * lap2(Va, h) + gpy[1:-1, 1:-1]
    res = max(float(np.max(np.abs(nsx))), float(np.max(np.abs(nsy))))
    if verbose:
        print(f"N4  Lamb-Oseen 2D NS residual (FD) = {res:.3e}  (h={h}, t={t})")
    return res


def histories():
    """N5: time histories for figures -> history.npz."""
    cv = ConcentratingVortex()
    t_fine = np.linspace(0.0, 0.999, 400)
    E = np.array([cv.energy_closed_form(tt) for tt in t_fine])
    ell = cv.ell(t_fine); L = cv.L(t_fine)
    Vpk = cv.peak_swirl(t_fine); Re = cv.Re(t_fine)

    t_quad = np.linspace(0.0, 0.999, 60)
    Z = np.array([cv.enstrophy_quadrature(tt, nr=400, nz=400) for tt in t_quad])
    w_inf = np.array([cv.omega_inf(tt, nr=300, nz=300) for tt in t_quad])

    # BKM integral of ||omega||_inf
    bkm = np.trapezoid(w_inf, t_quad)

    out = os.path.join(HERE, "history.npz")
    np.savez(out, t_fine=t_fine, E=E, ell=ell, L=L, Vpk=Vpk, Re=Re,
             t_quad=t_quad, Z=Z, w_inf=w_inf, bkm=bkm)
    print(f"\nN5  histories written to {out}")
    print(f"    E(t) in [{E.min():.4f}, {E.max():.4f}]  (bounded)")
    print(f"    Z(t) in [{Z.min():.3e}, {Z.max():.3e}]")
    print(f"    ||w||_inf in [{w_inf.min():.3e}, {w_inf.max():.3e}]")
    print(f"    BKM integral int ||w||_inf dt = {bkm:.4f} (finite, eps-regularized)")


if __name__ == "__main__":
    check_manufactured_force(h=0.05)
    rows = convergence_study()
    print()
    check_lamb_oseen(h=0.05)
    check_lamb_oseen(h=0.025)
    histories()
