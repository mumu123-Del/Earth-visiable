# Navier–Stokes formal audit — persistent checkpoint

> **Completed after this checkpoint.** The repository-wide build and the
> independent SemanticGap have now been completed. The final result, including
> both Clay alternatives (C) and (D), is recorded in
> `NAVIER_STOKES_AUDIT.md`. This checkpoint remains as the immutable record of
> the earlier Comparator handoff; its “C pending” status below is historical.

Checkpoint recorded after completion of the official Comparator run. This is
not the final audit report and **does not assert an overall PASS**: conclusion C
(the independent semantic implication from the Comparator statement to the
Clay statement) still has to be rebuilt and verified.

## Reproducibility baseline

- OpenAI repository: `openai/NavierStokesAndEuler`
- OpenAI commit actually checked: `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`
- Fresh Comparator checkout used for the final run: `audit-comparator/`
- Lean toolchain declaration: `leanprover/lean4:v4.34.0-rc2`
- Lean version: `4.34.0-rc2`
- Lean commit: `6a10ac8c22beadecabdbb0919c2b50214762f91d`
- Mathlib commit pinned by the manifest: `85e3a25e006c35636f0e53b0e9296caca2685bc0`
- Comparator commit pinned by the manifest: `19e111e2141cf333c7daff0f64c5f24acc91dd2e`

The verified baseline commit is not being conflated with the then-current
`origin/main`, observed separately as
`f9e8bc5b38b6e212696e8a30e3e91517af887bbd`.

## Independent-kernel and sandbox-tool provenance

### nanoda

- Source checkout origin: `https://github.com/robsimmons/nanoda_lib.git`
- Package-declared repository: `https://github.com/ammkrn/nanoda_lib`
- Source commit: `68d5ca9db226849b41a6fff59d796ff19d0a8840`
- Version: `nanoda_bin 0.4.6-beta`
- Pin provenance in the earlier checkpoint was not independently established;
  the final red-team audit instead identifies the exact checkout and binary.
- Built binary:
  `audit-artifacts/nanoda-src/target/release/nanoda_bin`
- Binary SHA-256:
  `4882c99d05ecae39e2b57568c9e3b8edf42c102067a93f6c4178911eedd5e9de`

### landrun

- Source repository: `https://github.com/zouuup/landrun.git`
- Source commit: `5ed4a3db3a4ad930d577215c6b9abaa19df7f99f`
- Version: `0.1.15`
- Embedded Go module version:
  `v0.1.16-0.20251001204025-5ed4a3db3a4a`
- Pin provenance in the earlier checkpoint was not independently established;
  the final red-team audit instead identifies the exact checkout and binary.
- Built binary: `audit-artifacts/landrun`
- Binary SHA-256:
  `37853e85ddebf3f72435b9eb0b9dbd3463e170e206af6c16c29d435165b9af98`

## Final Comparator result

The final lines of `audit-artifacts/logs/comparator-systemd.log` record:

```text
Build completed successfully (9342 jobs).
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
Finished with result: success
Main processes terminated with: code=exited/status=0
```

The separately persisted exit-code file
`audit-artifacts/logs/comparator-systemd.exit` contains `0`.

An explicit case-insensitive search for `error`, `failed`, and `FAIL` found no
failure diagnostic in the completed run. Matches containing the substring
`Error` occur only inside ordinary declaration/file names such as
`ErrorHarmonics`, `GlobalBaseError`, and `GaussianErrorNaturality`; they are not
Comparator errors.

The Comparator configuration selects exactly:

- `NavierStokes.Comparator.navier_stokes_breakdown_R3`
- `NavierStokes.Comparator.navier_stokes_breakdown_periodic`

and compares the challenge module against
`NavierStokes.ComparatorSolution`, with nanoda enabled. For both submitted
theorems the reported axiom closure is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

## Status of the three required conclusions

### A. “La prova OpenAI è kernel-verified.” — CONFIRMED for the submitted theorems

At the pinned OpenAI commit, the Comparator rebuilt the submitted solution and
both the Lean default kernel and nanoda accepted it. The two target theorems
have only the three permitted axioms listed above.

Scope note: an earlier standalone invocation of the repository-wide default
`lake build` was deliberately interrupted (exit 130) to release resources for
the isolated official Comparator run and has not been resumed. The completed
Comparator run itself built the submitted solution successfully (9342 jobs),
but completion of the standalone default build remains a separate gate for the
eventual full audit report.

### B. “La prova OpenAI soddisfa esattamente lo statement Comparator.” — CONFIRMED

The official Comparator checked the two exact theorem names selected by
`ComparatorChallenges/NavierStokes.json` against
`NavierStokes.ComparatorSolution`, enforced its permitted-axiom list, ran
nanoda, and ended with `Your solution is okay!` and process status 0.

This conclusion concerns identity with the formal Comparator challenge. It is
not evidence by itself that the Comparator statement faithfully formalizes the
Clay statement.

### C. “Lo statement Comparator implica lo statement Clay formalizzato indipendentemente.” — PENDING / MUST BE REDONE

No overall PASS may be issued until this is established independently. The
semantic-gap material supplied in the ZIP is not sufficient as the requested
independent audit artifact: it reuses Comparator notions inside the purported
Clay side and leaves several mathematical correspondences to comments or
manual review.

Work still required for conclusion C and for both Clay alternatives (C) and
(D):

1. Create an independent `ClaySpec.lean`, ideally importing Mathlib only, that
   transcribes the relevant Fefferman conditions (1)–(11), alternatives (C)
   and (D), and the pressure-periodicity erratum.
2. Rebuild a minimal `Gap.lean` importing only that specification, Mathlib, and
   the strictly necessary Comparator definitions—never the OpenAI proof,
   `ActualCandidateAssembly`, `ComparatorSolution`, `ComparatorBridge`, or the
   uniqueness/blow-up construction.
3. Prove in Lean, rather than merely describing, the non-literal mathematical
   correspondences: Fréchet versus coordinate/multi-index derivatives,
   divergence, convection, spatial Laplacian, pressure gradient, decay of
   derivatives, `MemLp`/energy, periodicity, and the pressure erratum. Any
   unavoidable reading convention must be isolated as an explicit TRUST
   BOUNDARY.
4. Prove without `sorry`, `admit`, or new axioms:
   `ComparatorOptionC → ClayOptionC` and
   `ComparatorOptionD → ClayOptionD`; compile them with the pinned toolchain,
   inspect `#print axioms`, and, if exportable, recheck them with nanoda.
5. Put the final compositions from the OpenAI theorems to the Clay theorems in
   a separate adapter, outside the independent specification and bridge.
6. Complete the independent clause-by-clause audit against the official Clay
   PDF and, before an overall verdict, complete the standalone default
   `lake build` gate noted under A.

## Relevant artifacts and logs

- Final Comparator transcript:
  `audit-artifacts/logs/comparator-systemd.log`
- Final Comparator exit code:
  `audit-artifacts/logs/comparator-systemd.exit`
- Earlier denied/sandboxed Comparator attempt (not the final result):
  `audit-artifacts/logs/comparator-systemd-attempt1.log`
- Comparator-checkout cache retrieval:
  `audit-artifacts/logs/comparator-checkout-cache-get.log`
- Comparator tool build:
  `audit-artifacts/logs/comparator-tools-build.log`
- Lean version and commit:
  `audit-artifacts/logs/lean-version.txt`
- Lake version:
  `audit-artifacts/logs/lake-version.txt`
- Toolchain binary hashes:
  `audit-artifacts/logs/toolchain-sha256.txt`
- Project inputs, manifest, and dependency provenance:
  `audit-artifacts/logs/project-input-sha256.txt`
  and `audit-artifacts/logs/lake-manifest-copy.txt`
- Successful OpenAI cache retrieval:
  `audit-artifacts/logs/lake-cache-get-attempt5.log`
- Interrupted standalone default build:
  `audit-artifacts/logs/lake-build.log` and
  `audit-artifacts/logs/lake-build.exit`
- Static placeholder/unsafe scans:
  `audit-artifacts/logs/static-suspicious-all.txt` and
  `audit-artifacts/logs/static-metaprogramming.txt`
- Internal-chain/import scans:
  `audit-artifacts/logs/internal-chain-static.txt`,
  `audit-artifacts/logs/internal-chain-imports.txt`, and
  `audit-artifacts/logs/navierstokes-imports-challenge.txt`
- nanoda build transcript:
  `audit-artifacts/logs/nanoda-build.log`
- Official Clay PDF and extracted text:
  `audit-artifacts/clay-navierstokes.pdf` and
  `audit-artifacts/clay-navierstokes.txt`
- Supplied semantic-gap material:
  `audit-artifacts/zip-content/statement-semantic-gap/`

## Overall verdict at this checkpoint

**NOT ISSUED.** A and B are confirmed within the scope stated above. C is
essential and pending, so the conditions for an overall `PASS` have not been
met. No claim is made here about official Clay Mathematics Institute
acceptance or the Millennium Prize.

## Process state when stopping

A final exact process-name check returned no active audit processes named
`lean`, `lake`, `comparator`, `nanoda_bin`, or `landrun`.
