# Independent rebuild of openai/NavierStokesAndEuler (2026-09-10)

Commit verified: f9e8bc5b38b6e212696e8a30e3e91517af887bbd (main, pushed 2026-09-10 11:51 UTC).
Toolchain: leanprover/lean4:v4.34.0-rc2. Mathlib 85e3a25e006c (official cache). Comparator 19e111e2141c. lean4export cacf989bd75f.
Machine: AWS r6i.8xlarge (32 vCPU, 256 GB), Ubuntu 24.04.4, kernel 7.0.0-1012-aws with Landlock LSM. Run over SSM as user ubuntu.

## lake build (full project, both libraries + challenge files)
Exit 0. 11,424 jobs. 0 errors. 4 warnings, all `declaration uses sorry` in the intentional ComparatorChallenges placeholders. Wall clock 17:57:21Z -> 18:14:13Z (16m52s).

## #print axioms (from build.log)
NavierStokes.Comparator.navier_stokes_breakdown_R3          [propext, Classical.choice, Quot.sound]
NavierStokes.Comparator.navier_stokes_breakdown_periodic    [propext, Classical.choice, Quot.sound]
Euler.euler_breakdown_R3                                    [propext, Classical.choice, Quot.sound]
Euler.exists_compact_smooth_euler_singularity               [propext, Classical.choice, Quot.sound]

## Comparator (leanprover/comparator) with enable_nanoda, run under
   systemd-run --user --property=RestrictAddressFamilies=~AF_UNIX (per Comparator README)
Pass A, prebuilt workspace (~/nse):
  NavierStokes.json  exit 0  10m08s  nanoda accepts, Lean kernel accepts, "Your solution is okay!"
  Euler.json         exit 0  16m58s  nanoda accepts, Lean kernel accepts, "Your solution is okay!"
Pass B, fresh clone (~/nse2), Solution compiled INSIDE the landrun sandbox by Comparator:
  NavierStokes.json  exit 0  17m56s  623 modules compiled, nanoda accepts, Lean kernel accepts, okay
  Euler.json         exit 0  30m30s  1830 modules compiled, nanoda accepts, Lean kernel accepts, okay

## Source audit (local, on f9e8bc5), proof libraries Euler/ + NavierStokes/
axiom 0, sorry 0, native_decide 0, implemented_by 0, unsafe 0, partial def 0, extern 0,
#eval 0, run_cmd 0, initialize 0, elab 0, macro 0, syntax 0, IO. 0, Lean.Elab 0.
Challenge statements: verbatim copy of google-deepmind/formal-conjectures Clay (C)/(D) encoding, import only Mathlib.
Solution-side definition copies differ from challenge files only in comments.
Neither proof library imports the challenge module.

## Commit history
8937a8f (2026-09-08 10:57Z) initial release. f9e8bc5 (2026-09-10 11:51Z): +173 files / +25,143 lines in NavierStokes/
(PaperResults layer: paper Theorem 1.1 + Lemma 10.4 energy estimates in paper coordinates; Comparator bridge
rerouted through NavierStokesR3.theorem_1_1 and PeriodicPaper.periodic_corollary). Challenge files, definitions,
lakefile, manifest unchanged. README/formalization.yaml: links added only.

## What this does NOT establish
Fidelity of the 472-line formal statement to Fefferman's prose (human reading), anything about unforced
Navier-Stokes (Clay A/B), priority vs Buckmaster-Alpoge, or mathematical insight.

## Caveats
- Mathlib oleans came from the official leanprover-community cache (trusted, per Comparator README).
- landrun, nanoda_lib (v0.4.17) built from GitHub main at run time; lean4export at manifest rev.
- Pass A compiled the Solution before Comparator ran (same workspace). Pass B removes that caveat.
