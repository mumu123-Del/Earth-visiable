# Navier_Stokes: finite time blowup for the Navier–Stokes equations in HOL Light

A complete formalization in [HOL Light](https://github.com/jrh13/hol-light) of the main results of

> OpenAI, *Finite time blowup for Navier–Stokes*, 166 pp., 2026-09-08.

The paper constructs, for every viscosity ν > 0, a smooth force with compact support in space and time. The
incompressible Navier–Stokes equations in R³, started from rest under this force, have a smooth solution of
bounded energy whose velocity becomes unbounded at time 1. From this follow the breakdown alternatives (C) (on R³)
and (D) (on the torus R³/Z³) of the Clay Millennium Prize problem, in the form stated by C. Fefferman.

<a href="https://hol-light.github.io/benchmark-results/"><img src="https://img.shields.io/badge/hol%20light%20benchmark-8A2BE2" alt="Proofs are continuously checked by HOL Light Benchmarks" /></a>

## Main theorems

Each theorem below is proved with no hypotheses, using only HOL Light's three standard axioms (`ETA_AX`,
`SELECT_AX`, `INFINITY_AX`). The development contains no unproved steps.

| theorem | statement | file |
|---|---|---|
| `NS_BREAKDOWN_R3 : \|- NS_BREAKDOWN_R3_STATEMENT` | Clay alternative (C): breakdown on R³ | `src/ns_grand_final.ml` |
| `NS_BREAKDOWN_PERIODIC : \|- NS_BREAKDOWN_PERIODIC_STATEMENT` | Clay alternative (D): breakdown on R³/Z³, with the periodic pressure required by the problem's errata | `src/ns_grand_final.ml` |
| `NS_THEOREM_1_1_FULL : \|- NS_THEOREM_1_1_FULL_STATEMENT` | the paper's Theorem 1.1, including its final sentence (no global smooth solution of bounded energy exists for the same force and zero datum) | `src/ns_thm11_full.ml` |
| `NS_THEOREM_3_1_HEAT : \|- NS_THEOREM_3_1_HEAT_STATEMENT` | the paper's Theorem 3.1 (the local field near the singular point), including the radial heat equation for its exterior profile | `src/ns_thm31_heat.ml` |

`NS_THEOREM_1_1` and `NS_THEOREM_3_1` (both in `src/ns_grand_final.ml`) are the same results without the last
clause of each.

## What has to be trusted

- **HOL Light's kernel and its three axioms.**
- **The statements.** Only these files need to be read to know what has been proved; everything else is proof:
  - `src/ns_statement.ml`: the Clay notions, about 100 lines of definitions;
  - `src/ns_spacetime.ml`, with the definitions of `smooth_map_on` and `partial_derivative` in `src/ns_smooth.ml`;
  - `src/ns_thm11_full_statement.ml`;
  - `src/ns_local_iface.ml` and `src/ns_thm31_heat_statement.ml`.

  HOL Light itself computed the definitional dependencies: the cone of (C) has 11 definitions and that of (D) 9,
  counting the statements themselves, all in `src/ns_statement.ml`. The rest is standard HOL Light: derivatives, continuity, integrals, sums and real
  arithmetic.
- **An audit of the statements** is in `audit/`. It contains:
  - a formalization of (C) and (D) written independently from Fefferman's text, and proved equivalent to ours;
  - 24 sanity theorems testing the definitions on examples, for instance that the Taylor–Green vortex solves the
    formal equations and that a sign-flipped version does not.

  `doc/REPORT.md` compares the statements with Fefferman's text and with the Lean formalization, clause by clause.

## Building

The development needs a built HOL Light; we tested with HOL Light commit `2828953` (2026-11-10) and OCaml
4.14.1.
The list of HOL Light versions that successfully build the proofs is being tracked at
[the HOL Light benchmark dashboard](https://hol-light.github.io/benchmark-results/index.html).

Start HOL Light in the root directory of this repository. HOL Light's load path is first the current
directory and then the HOL Light directory, so `src/...` is found here and `Multivariate/...` in HOL Light. Then:

```
loadt "make.ml";;      (* load the development *)
loadt "check.ml";;     (* load it and print the headline theorems, their hypotheses and the axioms *)
```

To run non-interactively from the shell (in the repository root):

```
echo 'loadt "check.ml";;' | LINE_EDITOR=env /path/to/hol-light/hol.sh
```

(`LINE_EDITOR=env` runs the toplevel without the `ledit` line editor that `hol.sh` uses by default.)

`make.ml` first loads HOL Light's `Multivariate/cauchy.ml`, `Multivariate/lpspaces.ml` and `100/green.ml`, then
the files of `src/` in dependency order. Each file in `src/` loads the files of `src/` it depends on with `needs`,
so once those three library files are loaded, any file can be loaded on its own.

Measured (CPU time) in a fresh session of the standard bytecode toplevel (one core), peak memory about 7.4 GiB:

| stage | time |
|---|---|
| HOL Light core | 0.8 min |
| Multivariate up to `cauchy.ml`, `lpspaces.ml`, `100/green.ml` | 26.1 min |
| the development (`src/`) | 64.5 min |
| **total** | **91.4 min** |

`doc/timing.tsv` gives the time for each file. The audit (`loadt "audit/check.ml";;`) adds a few minutes.

## Repository layout

| path | contents |
|---|---|
| `make.ml`, `check.ml` | load the development; load it and print the main results |
| `src/` | the development, about 351K lines: statements, smooth calculus, Theorem 4.6 with Appendices A–C (`ns_t46_*`), Proposition 5.5 (`ns_p55_*`), Sections 6–9 (`ns_pf_*`, `ns_sec69_*`), Lemma 10.5 (`nsr_*`), and Section 10 with the endgames (`ns_endgame_*`, `ns_grand_final.ml`, `ns_thm11_full*.ml`, `ns_thm31_heat*.ml`) |
| `audit/` | the statement audit; see `audit/README.md` |
| `holtrace/` | scripts that re-check everything with HOLTrace; see `holtrace/README.md` |
| `doc/REPORT.md` | comparison of the paper, the Lean formalization and this development: statements, architecture, results, checking |
| `doc/PAPER_NOTES.md` | the gaps, imprecisions and typos found in the paper, with how each formalization handles them; notes on the Clay text and on the Lean |
| `doc/results.tsv` | one row per numbered result of the paper, plus (C) and (D): paper location, Lean declarations and route, HOL theorems and files, status |
| `doc/timing.tsv` | load time of each file |

## Independent re-checking

HOL Light's core, Multivariate and the whole development were recorded as a [HOLTrace](https://holtrace.cr.yp.to/)
proof trace: 163,816,060 primitive inferences in a 4.58 GB file (as written, not pruned).

- HOLTrace's C checker, written independently of HOL Light, accepted it.
- It was then replayed in a fresh session of a HOL Light whose kernel files are unchanged, after the readable
  statement files had been loaded.
  - The kernel matched the trace's definitions of all the statement constants against those files.
  - It re-derived all six headline theorems with no hypotheses.

`holtrace/README.md` gives the details and a script that reproduces the check.

## Provenance

- The formalization follows the paper's proof architecture: Theorem 4.6, then Proposition 5.5, then Sections 6–9,
  then Theorem 3.1, then Section 10 and Theorem 1.1, then (C) and (D). It departs from the paper's routes in
  places; `doc/REPORT.md` explains where.
- The companion Lean 4 formalization (openai/NavierStokesAndEuler, commit `f9e8bc5`) served as a guide where the
  paper is terse.
- The smooth-calculus definitions (`continuously_differentiable`, `smooth_map_on`) come from a HOL Light prototype
  by the project's initiator.
- A few general lemmas were adapted from earlier HOL Light work.
- The formalization was produced in October 2026 with Claude (Anthropic) through Claude Code, as a multi-agent
  project directed by its initiator.
