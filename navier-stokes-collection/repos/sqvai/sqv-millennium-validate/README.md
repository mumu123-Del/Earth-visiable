# SQV Millennium Validate

Independent, receipt-driven validation harness for frontier mathematical results. The first qualification target is OpenAI's September 2026 Navier–Stokes formalization.

## Trust rule

**Model output, numerical simulation, and quantum simulation are evidence—not proof.** Formal promotion requires explicit proof/checker gates and an independently authored semantic bridge to the official problem statement.

## What exists now

- dependency-free Rust audit CLI;
- V0 reproducible build gate;
- V1 Lean proof-source escape-hatch and root-axiom gate;
- V2 Comparator/nanoda independent-checker gate;
- UAIR-style JSON receipts with SHA-256-bound logs;
- V3 independent Clay-statement bridge workspace;
- research-node JSON schema for MathIR/ProofIR/ResearchGraph ingestion;
- analytic red-team plan.

## Bootstrap

Requirements for V0/V1:

- `git`
- Rust/Cargo
- `elan` / Lean / Lake

V2 additionally requires the tools documented by the upstream Comparator challenge:

- `landrun`
- `lean4export`
- `nanoda_bin`

```bash
make bootstrap
```

The bootstrap intentionally checks out `main` only long enough to obtain the current commit. **Before qualification, replace `UPSTREAM_REF=main` in `config/upstream.env` with that immutable SHA and rerun bootstrap.**

Run a local tool check first:

```bash
./scripts/preflight.sh
```

Then:

```bash
make v0
make v1
make v2
make status
```

or:

```bash
make machine-gates
```

## Gate semantics

- **V0**: pinned repository reproduces/builds.
- **V1**: root theorem axioms and proof-source escape hatches audited.
- **V2**: independent Comparator/nanoda verification.
- **V3**: independently authored Clay C/D statement is formally implied by upstream theorem.
- **V4**: paper-to-Lean alignment.
- **V5**: adversarial analytic audit.
- **V6**: certified numerical corroboration only.

See `docs/VALIDATION_MODEL.md`.

## Upstream currently targeted

`https://github.com/openai/NavierStokesAndEuler.git`

The public upstream currently documents Lean `v4.34.0-rc2`, Mathlib and Comparator at that release, with `ComparatorChallenges/NavierStokes.json` as the Navier–Stokes independent-check challenge.

## Why this repo is separate

The validator should remain independent from production Gamut/MathIR code. MathIR can ingest its receipts and theorem graph later, but production model code should not be in the trusted proof-checking base.
