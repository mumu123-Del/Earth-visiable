"""Run a simulation and record blowup diagnostics.

Example:
    python run.py --n 64 --nu 0 --t-end 4 --out runs/tg_n64
"""
import argparse
import csv
import os
import time

import numpy as np

from blowup import Grid, NavierStokes, INITIAL_CONDITIONS, get_backend
from blowup import diagnostics as d


def parse_args():
    p = argparse.ArgumentParser(description="Navier-Stokes / Euler blowup hunter")
    p.add_argument("--n", type=int, default=64, help="grid points per side")
    p.add_argument("--nu", type=float, default=0.0, help="viscosity (0 = Euler)")
    p.add_argument("--ic", default="taylor-green", choices=INITIAL_CONDITIONS)
    p.add_argument("--t-end", type=float, default=4.0)
    p.add_argument("--cfl", type=float, default=0.5)
    p.add_argument("--diag-every", type=float, default=0.05, help="time between diagnostics")
    p.add_argument("--out", default="runs/latest")
    p.add_argument("--gpu", action="store_true", help="use CuPy instead of NumPy")
    p.add_argument("--stop-unresolved", action="store_true",
                   help="stop once delta * kmax < 2 (grid no longer trustworthy)")
    return p.parse_args()


def record(grid, uh, t, bkm, xp):
    u = grid.ifft(uh)
    w = grid.ifft(grid.curl(uh))
    k, E = d.energy_spectrum(grid, uh)
    delta = d.strip_width(k, E, kmax=grid.kmax)
    return {
        "t": t,
        "energy": d.energy(u, xp),
        "enstrophy": d.enstrophy(w, xp),
        "max_vorticity": d.max_vorticity(w, xp),
        "bkm_integral": bkm,
        "delta": delta,
        "resolved": bool(np.isfinite(delta) and delta * grid.kmax >= 2.0),
    }


def plot(rows, out, kmax):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    t = np.array([r["t"] for r in rows])
    fig, ax = plt.subplots(1, 3, figsize=(14, 4))
    ax[0].plot(t, [r["max_vorticity"] for r in rows])
    ax[0].set(title="max |ω|", xlabel="t")
    ax[1].plot(t, [r["enstrophy"] for r in rows])
    ax[1].set(title="enstrophy", xlabel="t")
    delta = np.array([r["delta"] for r in rows])
    ax[2].semilogy(t, delta, label="δ(t)")
    ax[2].axhline(2.0 / kmax, color="r", ls="--", label="resolution limit 2/kmax")
    ax[2].set(title="analyticity strip width", xlabel="t")
    ax[2].legend()
    fig.tight_layout()
    fig.savefig(os.path.join(out, "diagnostics.png"), dpi=120)


def main():
    a = parse_args()
    xp = get_backend(a.gpu)
    grid = Grid(a.n, xp)
    ns = NavierStokes(grid, a.nu)
    uh = ns.prepare(INITIAL_CONDITIONS[a.ic](grid))
    os.makedirs(a.out, exist_ok=True)

    t, bkm, next_diag = 0.0, 0.0, 0.0
    prev_wmax = None
    rows, start = [], time.time()
    while True:
        if t >= next_diag - 1e-12 or t >= a.t_end:
            row = record(grid, uh, t, bkm, xp)
            rows.append(row)
            print(f"t={t:6.3f}  max|w|={row['max_vorticity']:9.4f}  "
                  f"Z={row['enstrophy']:9.4f}  E={row['energy']:.8f}  "
                  f"delta={row['delta']:.4f}  {'ok' if row['resolved'] else 'UNRESOLVED'}")
            next_diag += a.diag_every
            if t >= a.t_end or (a.stop_unresolved and not row["resolved"] and t > 0):
                break

        u = grid.ifft(uh)
        dt = min(ns.stable_dt(u, a.cfl), a.t_end - t, next_diag - t)
        wmax = d.max_vorticity(grid.ifft(grid.curl(uh)), xp)
        uh = ns.step(uh, dt)
        # BKM integral by trapezoid rule on max|omega|
        wmax_new = d.max_vorticity(grid.ifft(grid.curl(uh)), xp)
        bkm += 0.5 * dt * (wmax + wmax_new)
        t += dt

    with open(os.path.join(a.out, "diagnostics.csv"), "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
    plot(rows, a.out, grid.kmax)
    print(f"done in {time.time() - start:.1f}s -> {a.out}/")


if __name__ == "__main__":
    main()
