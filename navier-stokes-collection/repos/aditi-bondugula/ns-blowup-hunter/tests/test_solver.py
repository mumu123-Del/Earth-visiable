import numpy as np

from blowup import Grid, NavierStokes
from blowup import diagnostics as d
from blowup.initial import taylor_green, taylor_green_2d


def test_taylor_green_initial_values():
    g = Grid(32)
    u = taylor_green(g)
    uh = g.fft(u)
    w = g.ifft(g.curl(uh))
    assert abs(d.energy(u) - 1 / 8) < 1e-12
    assert abs(d.enstrophy(w) - 3 / 8) < 1e-12


def test_spectrum_sums_to_energy():
    g = Grid(32)
    ns = NavierStokes(g)
    uh = ns.prepare(taylor_green(g))
    _, E = d.energy_spectrum(g, uh)
    assert abs(E.sum() - d.energy(g.ifft(uh))) < 1e-12


def test_exact_viscous_decay():
    """2D Taylor-Green is an exact NS solution: u(t) = u(0) * exp(-2 nu t)."""
    g, nu, dt, steps = Grid(16), 0.1, 0.01, 100
    ns = NavierStokes(g, nu)
    u0 = taylor_green_2d(g)
    uh = ns.prepare(u0)
    for _ in range(steps):
        uh = ns.step(uh, dt)
    exact = u0 * np.exp(-2 * nu * dt * steps)
    assert np.abs(g.ifft(uh) - exact).max() < 1e-8


def test_euler_conserves_energy_and_divergence():
    g = Grid(32)
    ns = NavierStokes(g, nu=0.0)
    uh = ns.prepare(taylor_green(g))
    e0 = d.energy(g.ifft(uh))
    for _ in range(50):
        uh = ns.step(uh, 0.01)
    assert abs(d.energy(g.ifft(uh)) - e0) / e0 < 1e-6
    assert np.abs(g.divergence(uh)).max() < 1e-10


def test_strip_width_recovers_known_delta():
    k = np.arange(40)
    E = np.zeros(40)
    E[1:] = k[1:] ** -3.0 * np.exp(-2 * 0.15 * k[1:])
    assert abs(d.strip_width(k, E) - 0.15) < 1e-10
