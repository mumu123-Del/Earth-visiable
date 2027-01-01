# Upstream

## Proof audited

- Repository: `openai/NavierStokesAndEuler`
- URL: <https://github.com/openai/NavierStokesAndEuler>
- Exact audited commit: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- OpenAI announcement: <https://openai.com/index/navier-stokes-solution/>
- Upstream license verified at that commit: [Apache License 2.0](https://github.com/openai/NavierStokesAndEuler/blob/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538/LICENSE)

This repository is an independent audit of the OpenAI formal proof at the
exact commit above. Later upstream revisions are not silently substituted for
that audited snapshot.

No `NOTICE` file was present in the audited upstream tree. Some upstream
Comparator material carries attribution to The Formal Conjectures Authors and
provenance from the Formal Conjectures project. Those original notices remain
authoritative. See [THIRD_PARTY.md](THIRD_PARTY.md) for the verified source link
and the complete licensing boundary.

## Audit scope

The audit covers:

- a repository-wide build of the pinned checkout;
- the proof closure of the two submitted Navier–Stokes theorems;
- transitive axiom checks;
- the official Comparator configuration and execution;
- nanoda verification of the exported proof;
- verification by Lean's default kernel;
- an independent formal transcription of the relevant Clay/Fefferman
  statement;
- a kernel-checked Comparator-to-Clay semantic bridge;
- the end-to-end OpenAI-to-`ClaySpec` composition; and
- a second adversarial red-team review intended to falsify the initial PASS.

The technical scope, evidence, limitations, and documented trust boundaries
are detailed in [FINAL_RED_TEAM_AUDIT.md](FINAL_RED_TEAM_AUDIT.md) and
[NAVIER_STOKES_AUDIT.md](NAVIER_STOKES_AUDIT.md).

## Non-endorsement

OpenAI has not necessarily reviewed or endorsed this audit. This project is
independent, is not an official OpenAI repository, and does not represent the
Clay Mathematics Institute. Its PASS verdict is a technical audit conclusion;
it is not official Clay acceptance and does not state that the Millennium
Prize has been awarded.
