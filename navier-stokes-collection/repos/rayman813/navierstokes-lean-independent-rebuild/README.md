# Independent rebuild of openai/NavierStokesAndEuler

**TL;DR.** On 2026-09-10 I rebuilt OpenAI's Lean 4 certificates for finite-time blowup of the forced 3D Navier-Stokes equations (Clay alternatives (C) and (D)) and of the unforced 3D Euler equations, on a machine OpenAI never touched, and ran the [Comparator](https://github.com/leanprover/comparator) statement check with the independent [nanoda](https://github.com/ammkrn/nanoda_lib) kernel enabled. Everything passed: 4 of 4 theorems, both kernels, in both a prebuilt pass and a fresh-clone pass where the solution was compiled inside the landrun sandbox.

This establishes that the certificates are what they claim to be at the kernel level. It does **not** establish that the formal statement faithfully encodes Fefferman's prose, anything about the unforced Navier-Stokes problem (alternatives (A)/(B)), or anything about priority or insight. See "Scope" below.

## What was verified

| Item | Value |
|---|---|
| Repository | https://github.com/openai/NavierStokesAndEuler |
| Commit | `f9e8bc5b38b6e212696e8a30e3e91517af887bbd` (main, pushed 2026-09-10 11:51 UTC) |
| Lean toolchain | `leanprover/lean4:v4.34.0-rc2` |
| Mathlib | `85e3a25e006c35636f0e53b0e9296caca2685bc0` (oleans from the official leanprover-community cache) |
| Comparator | `19e111e2141cf333c7daff0f64c5f24acc91dd2e` (built by `lake exe comparator`) |
| lean4export | `cacf989bd75f608700820f6afc595f32e7a99a4d` (rev pinned in the project manifest) |
| nanoda_lib | v0.4.17, built from GitHub main at run time |
| landrun | built from GitHub main at run time |
| Machine | AWS EC2 r6i.8xlarge (32 vCPU, 256 GB RAM), Ubuntu 24.04.4, kernel 7.0.0-1012-aws, Landlock LSM enabled |

## Results

### `lake build` (both libraries plus the challenge files)

Exit 0. 11,424 jobs. 0 errors. 4 warnings, all `declaration uses sorry` at the four intentional placeholder theorems in `ComparatorChallenges/`. Wall clock 16 min 52 s. Log: `logs/build.log`.

### `#print axioms`

```
NavierStokes.Comparator.navier_stokes_breakdown_R3        depends on axioms: [propext, Classical.choice, Quot.sound]
NavierStokes.Comparator.navier_stokes_breakdown_periodic  depends on axioms: [propext, Classical.choice, Quot.sound]
Euler.euler_breakdown_R3                                  depends on axioms: [propext, Classical.choice, Quot.sound]
Euler.exists_compact_smooth_euler_singularity             depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Comparator

Run as an unprivileged user under `systemd-run --user --property=RestrictAddressFamilies=~AF_UNIX`, as the Comparator README recommends. Both configs have `enable_nanoda: true` and `permitted_axioms = [propext, Quot.sound, Classical.choice]`.

| Pass | Config | Exit | Runtime | Verdict |
|---|---|---|---|---|
| A: prebuilt workspace | `ComparatorChallenges/NavierStokes.json` | 0 | 10 min 08 s | nanoda accepts, Lean kernel accepts, "Your solution is okay!" |
| A: prebuilt workspace | `ComparatorChallenges/Euler.json` | 0 | 16 min 58 s | same |
| B: fresh clone, solution compiled inside landrun | `ComparatorChallenges/NavierStokes.json` | 0 | 17 min 56 s | 623 modules compiled, same verdict |
| B: fresh clone, solution compiled inside landrun | `ComparatorChallenges/Euler.json` | 0 | 30 min 30 s | 1,830 modules compiled, same verdict |

Pass A compiled the solution before Comparator ran, in the same workspace, which the Comparator README lists as a caveat. Pass B removes it: Comparator itself compiled the solution inside the sandbox from a fresh `git clone` plus `lake exe cache get`. Logs: `logs/cmp_*.log`.

### Source audit (on `f9e8bc5`, proof libraries `Euler/` and `NavierStokes/`)

Zero occurrences of `axiom`, `sorry`, `native_decide`, `implemented_by`, `unsafe`, `partial def`, `@[extern`, `#eval`, `run_cmd`, `initialize`, `elab`, `macro`, `syntax`, `IO.`, `Lean.Elab`. The challenge files import only Mathlib and are a verbatim copy of the Formal Conjectures encoding of Clay (C)/(D). The solution-side copies of the definitions differ from the challenge files only in comments. Neither proof library imports the challenge module.

### Commit history note

`8937a8f` (2026-09-08) was the initial release. `f9e8bc5` (2026-09-10) adds 173 files / 25,143 lines to `NavierStokes/`: a "PaperResults" layer formalizing the paper's Theorem 1.1 and the Lemma 10.4 energy estimates in the paper's coordinates, with the two Comparator bridge lemmas rerouted through `NavierStokesR3.theorem_1_1` and `PeriodicPaper.periodic_corollary`. The challenge files, definitions, lakefile, and manifest are byte-identical between the two commits.

## Scope: what this does and does not show

Shows: the published proof terms are accepted by two independent kernels against exactly the statements in `reference/ComparatorChallenges/*.lean`, using only the three standard axioms, with no `sorry`, no custom axioms, and no native or unsafe code.

Does not show: that those statements faithfully capture Fefferman's Clay problem description (a human reading task; the statements are 472 lines, included here); anything about the unforced Navier-Stokes problem, which is what most analysts mean by "the Navier-Stokes problem"; anything about the Buckmaster-Alpöge priority question; or whether the argument contains insight anyone can extract.

## Reproduce

1. Launch an Ubuntu 24.04 x86_64 machine with at least 100 GB RAM (the build peaked well under that on 256 GB; 32 cores finished in 17 minutes) using `scripts/userdata.sh` as cloud-init user data. Remove the `-j28` flag if you copy the `lake build` line; this Lake version rejects it and defaults to all cores. `scripts/run_build.sh` is the corrected relaunch.
2. `scripts/install_prereqs.sh` builds landrun, nanoda_bin, and lean4export into `~/bin`.
3. `loginctl enable-linger $USER`, then `scripts/run_comparator.sh` runs both Comparator passes and writes `~/timeline.txt` and `~/cmp_*.log`.

## Files

- `RESULTS.md`: one-page summary.
- `logs/`: full build log, four Comparator logs, timeline, axiom report, environment fingerprint, install log, cache log tails, toolchain and commit records.
- `scripts/`: exactly what ran on the machine.
- `reference/`: the challenge files, manifest, toolchain file, and `formalization.yaml` from the verified commit (Apache-2.0, see `reference/NOTICE`).
- `SHA256SUMS`: checksums of every file above.

## Method and provenance

The run was orchestrated end to end with Claude Code (Anthropic). I directed it and approved each infrastructure action; the model wrote the scripts, drove the machine over AWS SSM, and inspected the results. Every command is in `scripts/` and every byte of output is in `logs/`, so nothing about the conclusion depends on trusting either of us. For transparency: Levent Alpöge, a co-author of the concurrent Buckmaster-Alpöge work, is employed by Anthropic. I have no connection to either group.

Author: Matthew Ray ([@rayman813](https://github.com/rayman813)). License for `scripts/`, `RESULTS.md`, and this README: MIT (see `LICENSE`); `reference/` and `logs/` contain or derive from Apache-2.0 material, see `reference/NOTICE`.
