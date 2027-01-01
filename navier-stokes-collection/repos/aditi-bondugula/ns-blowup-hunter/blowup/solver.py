"""Incompressible Navier-Stokes (nu > 0) or Euler (nu = 0), pseudo-spectral + RK4.

Rotational form:  du/dt = P(u x omega) - nu * k^2 * u
where P is the Leray projection (it absorbs pressure and |u|^2/2).
"""
import numpy as np


def cross(a, b, xp):
    return xp.stack([
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ])


class NavierStokes:
    def __init__(self, grid, nu=0.0):
        self.grid = grid
        self.nu = nu

    def prepare(self, u):
        """Physical velocity -> dealiased, divergence-free Fourier field."""
        g = self.grid
        return g.project(g.fft(u) * g.dealias)

    def rhs(self, uh):
        g, xp = self.grid, self.grid.xp
        u = g.ifft(uh)
        w = g.ifft(g.curl(uh))
        nonlinear = g.fft(cross(u, w, xp)) * g.dealias
        return g.project(nonlinear) - self.nu * g.k2 * uh

    def step(self, uh, dt):
        k1 = self.rhs(uh)
        k2 = self.rhs(uh + 0.5 * dt * k1)
        k3 = self.rhs(uh + 0.5 * dt * k2)
        k4 = self.rhs(uh + dt * k3)
        return uh + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)

    def stable_dt(self, u, cfl=0.5):
        """Advective CFL limit, plus a viscous limit when nu > 0."""
        g, xp = self.grid, self.grid.xp
        dx = 2 * np.pi / g.n
        umax = float(xp.abs(u).sum(axis=0).max())
        dt = cfl * dx / max(umax, 1e-12)
        if self.nu > 0:
            dt = min(dt, 2.0 / (self.nu * 3 * g.kmax**2))
        return dt
