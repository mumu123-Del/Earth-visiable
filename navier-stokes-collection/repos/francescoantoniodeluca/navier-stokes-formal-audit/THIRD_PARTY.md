# Third-party material and licensing boundaries

This repository is an independent audit of third-party mathematical and formal
work. The licenses applied to original audit material do not relicense
third-party works, third-party excerpts, generated transcripts, or evidentiary
artifacts derived from third-party software.

## OpenAI Navier–Stokes formalization

- Repository: [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- Audited commit: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- Upstream license verified at that commit: [Apache License 2.0](https://github.com/openai/NavierStokesAndEuler/blob/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538/LICENSE)

No `NOTICE` file was present in the audited upstream tree. This audit verifies,
references, imports from, and discusses the OpenAI formalization, but does not
claim authorship of it. The upstream license and copyright notices remain
authoritative for upstream material.

## Formal Conjectures provenance

At the audited OpenAI commit, at least
`NavierStokes/ComparatorDefinitions.lean` and
`ComparatorChallenges/NavierStokes.lean` carry this notice:

> Copyright 2026 The Formal Conjectures Authors.

Those files also state that they were modified from their original form in the
Formal Conjectures project and link to this source revision:

<https://github.com/google-deepmind/formal-conjectures/blob/8bf45ed70d48b2b2a501de9c00b26bfa38c573ee/FormalConjectures/Millenium/NavierStokes.lean>

The cited source and its notices remain authoritative for that material. This
repository does not describe all Formal Conjectures material as OpenAI-authored
code and does not remove or supersede its attribution.

## Lean, Mathlib, Comparator, and related tooling

The audit uses or discusses third-party tools and libraries including:

- [Lean](https://github.com/leanprover/lean4);
- [Mathlib](https://github.com/leanprover-community/mathlib4);
- [Comparator](https://github.com/leanprover/comparator);
- [lean4export](https://github.com/leanprover/lean4export);
- [nanoda](https://github.com/robsimmons/nanoda_lib); and
- [landrun](https://github.com/zouuup/landrun).

This repository claims no ownership of those projects. Each remains governed
by its own upstream copyright notices and license. The precise revisions and
provenance relevant to this audit are documented in the audit reports and
evidence logs; readers redistributing a tool or its code should consult that
tool's authoritative upstream repository.

## Clay Mathematics Institute / Fefferman statement

Charles L. Fefferman's official Clay Mathematics Institute statement,
[“Existence and Smoothness of the Navier–Stokes Equation”](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf),
is a normative third-party source. It is not relicensed under Apache-2.0 or CC
BY 4.0 by this audit.

The repository currently retains an evidentiary copy at
`audit-artifacts/clay-navierstokes.pdf`. Public availability of the official PDF
does not by itself establish a right of redistribution, and this audit did not
identify explicit redistribution terms for that copy. Its redistribution
status is therefore recorded conservatively as ambiguous; no audit license is
asserted over it.

## OpenAI-hosted image

The README links remotely to an OpenAI vortex visualization and identifies it
as an OpenAI visualization with a link to the
[upstream announcement](https://openai.com/index/navier-stokes-solution/).
The file is not stored in this repository. This audit claims no copyright
ownership over that image and does not include it under CC BY 4.0.

## External reviews

Reviews and external sources quoted, summarized, or linked in
`EXTERNAL_AUDITS.md` and elsewhere retain their respective rights. Links and
short descriptions do not place those works under this repository's licenses.

## Original audit material

Subject to any file-specific notice and excluding third-party excerpts or
embedded evidence, the following are normally original material created for
this audit:

- `semantic-gap-audit/ClaySpec.lean` — original audit code;
- `semantic-gap-audit/Gap.lean` and `semantic-gap-audit/Adapter.lean` — original
  audit code dependent on upstream APIs and formal statements;
- `README*.md`, the audit reports, `AUDIT_CHECKPOINT.md`, `UPSTREAM.md`,
  `EXTERNAL_AUDITS.md`, and original explanatory audit documentation; and
- the original explanatory files under `semantic-gap-audit/`, including
  `CLAUSE_COMPARISON.md`, `CLAY_SPEC_BASIS.md`, `CLAY_SPEC_FREEZE.md`,
  `IMPORT_GRAPH.md`, and `README.md`.

Original Lean/source code in that scope is licensed under Apache-2.0. Original
written audit material is licensed under CC BY 4.0. The complete scope map is
in [LICENSE.md](LICENSE.md). This classification is not a claim to rights the
audit author does not own; third-party portions always remain subject to their
original terms.
