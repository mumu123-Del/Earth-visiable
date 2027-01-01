# Navier–Stokes formal audit

## Verdict

**PASS — all required formal-audit gates passed at the pinned baseline.**
Conclusions A, B, and C below are confirmed; the independent semantic bridge
covers both Fefferman alternatives (C) and (D), and the resumed repository-wide
build completed successfully.

This is a technical verdict about the pinned formal artifacts.  It is not a
claim of official acceptance by the Clay Mathematics Institute and says
nothing about award of the Millennium Prize.

## Reproducible baseline

- OpenAI repository commit actually checked:
  `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`
- Separately observed `origin/main`:
  `f9e8bc5b38b6e212696e8a30e3e91517af887bbd` (not used as the baseline)
- Toolchain: `leanprover/lean4:v4.34.0-rc2`
- Lean commit: `6a10ac8c22beadecabdbb0919c2b50214762f91d`
- Mathlib commit: `85e3a25e006c35636f0e53b0e9296caca2685bc0`
- Comparator commit: `19e111e2141cf333c7daff0f64c5f24acc91dd2e`
- Official Fefferman PDF SHA-256:
  `c1b5f27b1a64705cfaf1afceea513db5deedca8a18ca56ab32e7f86445a06d0c`

The original OpenAI proof files were not modified.  `git status --short` in the
pinned checkout was empty after creation of the audit files outside it.

## Repository-wide build

The fresh pinned checkout first received the official Lake cache.  An earlier
default build was interrupted with exit 130 to release resources for the
official Comparator run.  It was subsequently resumed with the same toolchain
using `taskset -c 0-2` and `nice -n 10`, so semantic-gap work could proceed
without saturating the machine.

**Result: PASS.**  Lake reported:

```text
Build completed successfully (11251 jobs).
```

The persisted exit code is `0`.  A diagnostic scan found no hard error or
failure.  It found four warnings, all expected `sorry` declarations in the
Comparator Challenge modules: two in the Navier–Stokes Challenge and two in
the Euler Challenge.  They are the intentional theorem holes against which
solutions are compared, not placeholders in `ComparatorSolution` or in the
new semantic-gap theorems.

The short `lake-build-resumed.log` records a preliminary command-line error for
an unsupported `lake build -j 2` flag; no build was started by that invocation.
The authoritative resumed build is `lake-build-global.log` and its corresponding
exit-code file.

## A. “La prova OpenAI è kernel-verified.”

**CONFIRMED for the two submitted theorems.**

The official Comparator execution rebuilt the submitted solution, nanoda
accepted it, the Lean default kernel accepted it, and the process ended with:

```text
Your solution is okay!
Finished with result: success
Main processes terminated with: code=exited/status=0
```

The target theorems are:

- `NavierStokes.Comparator.navier_stokes_breakdown_R3`
- `NavierStokes.Comparator.navier_stokes_breakdown_periodic`

Their axiom closure is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

nanoda provenance: checkout origin `https://github.com/robsimmons/nanoda_lib.git`
at commit
`68d5ca9db226849b41a6fff59d796ff19d0a8840`, `nanoda_bin 0.4.6-beta`, binary
SHA-256 `4882c99d05ecae39e2b57568c9e3b8edf42c102067a93f6c4178911eedd5e9de`.
The package metadata names `https://github.com/ammkrn/nanoda_lib` as its
repository; this naming difference is retained rather than normalized.

landrun provenance: `https://github.com/zouuup/landrun.git` commit
`5ed4a3db3a4ad930d577215c6b9abaa19df7f99f`, version `0.1.15`, binary SHA-256
`37853e85ddebf3f72435b9eb0b9dbd3463e170e206af6c16c29d435165b9af98`.

The original checkpoint's attribution of landrun to `leanprover/landrun` and
its lean-eval pin-provenance claim were corrected after the adversarial audit;
see `FINAL_RED_TEAM_AUDIT.md` for the exact binary metadata and limitations.

Comparator and nanoda were not rerun during the semantic-gap phase, as
explicitly requested; this conclusion uses their persisted completed log.

## B. “La prova OpenAI soddisfa esattamente lo statement Comparator.”

**CONFIRMED.**

`ComparatorChallenges/NavierStokes.json` selects exactly the two theorem names
above, compares the Challenge with `NavierStokes.ComparatorSolution`, permits
only `propext`, `Quot.sound`, and `Classical.choice`, and has
`"enable_nanoda": true`.  The official Comparator returned success and exit 0.

The internal source chain was also checked directly:

```text
R3CompactCandidate.selected_compact_candidate
  → ComparatorR3Theorem
  → ComparatorBridge.navier_stokes_breakdown_R3
  → ComparatorSolution.navier_stokes_breakdown_R3

ActualCandidateAssembly.selected_candidate
  → ComparatorTheorem
  → ComparatorBridge.navier_stokes_breakdown_periodic
  → ComparatorSolution.navier_stokes_breakdown_periodic
```

`ComparatorSolution.lean` imports the two proof theorem modules, not the
Challenge, and exposes the derived bridge theorems under the challenged names.

## C. “Lo statement Comparator implica lo statement Clay formalizzato indipendentemente.”

**CONFIRMED for both alternatives (C) and (D).**

### Independent specification

`semantic-gap-audit/ClaySpec.lean` was written from the official Fefferman PDF
and its appended pressure-periodicity erratum before
`ComparatorDefinitions.lean` was opened for comparison.  It imports only
`Mathlib` and formalizes dimension three, equations (1)–(3), conditions
(4)–(11), alternatives (C)/(D), and the erratum.

The initial frozen source hash is preserved in `CLAY_SPEC_FREEZE.md`.  A
post-freeze correction changed Lean's accidentally selected analytic
differentiability order to the intended `C∞` order.  This was a
source-faithfulness correction, not a change made to fit Comparator.  The
corrected, compiled source has SHA-256:

```text
bab3663c559a10f93e7a0b122622b320bac36c1f6dd5b0261ce59beaebf342ed
```

### Minimal semantic bridge

`semantic-gap-audit/Gap.lean` directly imports only:

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

It does not import `ComparatorBridge`, `ComparatorSolution`, candidate
assembly, uniqueness, blow-up, or any OpenAI proof-construction file.  The
statement-only `ComparatorDefinitions.lean` itself imports only Mathlib.

The following identifications are Lean proofs in the bridge rather than manual
comments:

- iterated Fréchet derivatives versus coordinate/multi-index derivatives;
- trace divergence versus the coordinate sum;
- the vector convection term versus its component formula;
- Mathlib's spatial Laplacian versus second coordinate partials;
- pressure gradient versus coordinate pressure derivatives;
- the within-time derivative on `[0,∞)`;
- derivative decay, including operator-norm evaluation and exponent changes;
- spatial periodicity and the pressure erratum; and
- vector-valued `MemLp`, pointwise norm `MemLp`, and the uniform energy bound.

The crucial solution map is Clay-to-Comparator.  Combined with the
Comparator-to-Clay admissible-data map, its contrapositive transfers
Comparator non-existence to Clay non-existence without weakening the Clay
solution predicate.

The pinned Lean compiler accepted:

```text
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD
```

For both theorems, `#print axioms` reports exactly:

```text
[propext, Classical.choice, Quot.sound]
```

There are no `sorry`, `admit`, `sorryAx`, custom axioms, or `unsafe`
declarations in `ClaySpec.lean`, `Gap.lean`, or the adapter.  The complete
clause comparison is in `semantic-gap-audit/CLAUSE_COMPARISON.md`.

### Trust boundaries

The independent specification exposes three interpretation choices:

1. `C∞` on `ℝ³ × [0,∞)` means Mathlib `ContDiffOn ℝ ∞` on that closed set.
2. A spatial multi-index is represented by a finite word of coordinate
   directions; for smooth functions the order has the conventional meaning.
3. Vector absolute values in the decay conditions mean the Euclidean norm.

No substantive discrepancy with the official statement or erratum was found.

## End-to-end alternatives (C) and (D)

`semantic-gap-audit/Adapter.lean` is deliberately separate and is the only new
audit file importing `NavierStokes.ComparatorSolution`.  The pinned Lean kernel
accepted:

```text
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

Each final theorem has axiom closure
`[propext, Classical.choice, Quot.sound]`.  Thus the formal chain is:

```text
official Fefferman PDF + erratum
  → independently transcribed ClaySpec

OpenAI proof at the pinned commit
  → Lean kernel + official Comparator + nanoda
  → exact Comparator alternatives (C) and (D)
  → independently kernel-checked Gap.lean
  → ClaySpec alternatives (C) and (D)
```

## TCB and review surface

- `ClaySpec.lean`: 228 lines; direct import `Mathlib`; SHA-256
  `bab3663c559a10f93e7a0b122622b320bac36c1f6dd5b0261ce59beaebf342ed`
- `Gap.lean`: 644 lines; direct imports `ClaySpec` and
  `NavierStokes.ComparatorDefinitions`; SHA-256
  `e335712abb56b5a6faa8a6a6db6c3386e4eaf69cff222938d3cc6da510dc71f5`
- `Adapter.lean`: 30 lines; separate end-to-end composition; SHA-256
  `844bac66e2f5f9c17adf2974f87abebff7125a4c4a590628aadfcd4bbdc63e58`

The semantic bridge has no dependency on OpenAI proof code.  The direct import
graph is recorded in `semantic-gap-audit/IMPORT_GRAPH.md`.  The remaining human
trust is the transcription of the official PDF and the three explicit
interpretation choices above; the non-literal mathematical equivalences are
kernel-checked.

## Principal evidence

- Comparator transcript and exit:
  `audit-artifacts/logs/comparator-systemd.log`,
  `audit-artifacts/logs/comparator-systemd.exit`
- Global build transcript and exit:
  `audit-artifacts/logs/lake-build-global.log`,
  `audit-artifacts/logs/lake-build-global.exit`,
  `audit-artifacts/logs/lake-build-global-summary.log`
- Independent compilation:
  `audit-artifacts/logs/clay-spec-build.log`,
  `audit-artifacts/logs/gap-build.log`,
  `audit-artifacts/logs/semantic-gap-adapter.log`
- Independent source scan:
  `audit-artifacts/logs/semantic-gap-source-scan.log`
- Baseline and dependencies:
  `audit-artifacts/logs/project-input-sha256.txt`,
  `audit-artifacts/logs/lake-manifest-copy.txt`
- Normative Clay source:
  `audit-artifacts/clay-navierstokes.pdf`
- Final audit-process check:
  `audit-artifacts/logs/final-process-check.log`
