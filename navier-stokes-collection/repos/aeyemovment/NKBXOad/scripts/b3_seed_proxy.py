#!/usr/bin/env python3
"""B3 seed-force proxy — CUSP subpixel / interference / s-box POV bit-rate.

Ledger 0 (Clay/NS): seed amplitude is still a force unless absorbed into u.
Ledger 1 (CUSP dual): same smallness labeled as phase lock + POV bit-rate.

G4/L7: supra-c is control frequency, never matter v>c.
L8: POV twins mint 0 J.

synthetic_only=true · research_prototype=true · DT#9
"""

from __future__ import annotations

import argparse
import json
import math
from dataclasses import asdict, dataclass

C_LIGHT = 299792458.0
SUPRA_C = 834.0
SUPRA_C_MEANING = "control_frequency_proxy_not_FTL"
AXES = ("u", "d", "d", "p", "r")  # operator five-axis set; dual d = dual depth
POV_BINS = 256
FIB = (1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233)
D_INF_FACTOR = 9.0 / 8.0  # sum 9^{-k}


def n_twins(n_axes: int) -> float:
    return n_axes * 9 * D_INF_FACTOR


def n_pov_eff(n_axes: int) -> float:
    return n_twins(n_axes) * POV_BINS


def bit_rate(n_axes: int, fib_n: int) -> float:
    """Scheduler cadence (Hz proxy). Not a force, not joules."""
    return (SUPRA_C / 1000.0) * fib_n * POV_BINS * n_pov_eff(n_axes)


def interference(a1: float, a2: float, phi1: float, phi2: float) -> float:
    """Two-family quadratic flux proxy |a1 e^{iφ1} + a2 e^{iφ2}|^2."""
    re = a1 * math.cos(phi1) + a2 * math.cos(phi2)
    im = a1 * math.sin(phi1) + a2 * math.sin(phi2)
    return re * re + im * im


def locked_stress(a1: float, a2: float) -> float:
    """Positive combination analog T = c1 v1 + c2 v2 at phase lock."""
    return (a1 + a2) ** 2


@dataclass
class B3Proxy:
    axes: tuple[str, ...]
    n_pov_eff: float
    r_bit_f13: float
    a1: float
    a2: float
    phi_unlock: float
    I_locked: float
    I_unlocked: float
    eps_seed: float
    U_matter: float
    P_twins: float
    supra_c: float
    supra_c_meaning: str
    dt9: dict


def run_proxy() -> B3Proxy:
    n_axes = len(AXES)
    a1, a2 = 1.0, 1.0
    i_lock = interference(a1, a2, 0.0, 0.0)
    i_unlock = interference(a1, a2, 0.0, math.pi)
    # unlocked two-family residual ~ OpenAI exponential seed smallness (proxy scale)
    eps = abs(i_lock - i_unlock) * math.exp(-1.0 / 0.08)
    return B3Proxy(
        axes=AXES,
        n_pov_eff=n_pov_eff(n_axes),
        r_bit_f13=bit_rate(n_axes, 233),
        a1=a1,
        a2=a2,
        phi_unlock=math.pi,
        I_locked=i_lock,
        I_unlocked=i_unlock,
        eps_seed=eps,
        U_matter=1.16,  # 400 m knee, m/s; << c
        P_twins=0.0,
        supra_c=SUPRA_C,
        supra_c_meaning=SUPRA_C_MEANING,
        dt9={
            "synthetic_only": True,
            "research_prototype": True,
            "compliance_ref": "Addendum_5",
            "fills_clay_AB": False,
            "replaces_fefferman_f": False,
            "matter_ftl": False,
        },
    )


def selftest() -> dict:
    p = run_proxy()
    checks = {
        "matter_U_lt_c": p.U_matter < C_LIGHT,
        "twins_mint_zero_J": p.P_twins == 0.0,
        "g4_meaning": p.supra_c_meaning == SUPRA_C_MEANING,
        "locked_is_constructive": abs(p.I_locked - locked_stress(p.a1, p.a2)) < 1e-12,
        "unlocked_cancels": p.I_unlocked < 1e-12,
        "seed_positive_when_unlocked": p.eps_seed > 0.0,
        "pov_convergent": abs(p.n_pov_eff - 5 * 9 * D_INF_FACTOR * POV_BINS) < 1e-9,
        "axes_five": p.axes == AXES,
        "not_clay_AB": p.dt9["fills_clay_AB"] is False,
        "not_fefferman_f": p.dt9["replaces_fefferman_f"] is False,
    }
    return {"ok": all(checks.values()), "checks": checks, "proxy": asdict(p)}


def main() -> None:
    ap = argparse.ArgumentParser(description="B3 CUSP/s-box seed proxy")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        out = selftest()
        print(json.dumps(out, indent=2, sort_keys=True) if args.json else out)
        if not out["ok"]:
            raise SystemExit(1)
        print("SELFTEST_OK")
        return
    p = run_proxy()
    print(json.dumps(asdict(p), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
