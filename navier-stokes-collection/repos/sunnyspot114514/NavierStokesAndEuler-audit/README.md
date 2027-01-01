# Navier–Stokes / Euler Independent Audit Bundle

[🇺🇸 English](README.md) | [🇨🇳 中文说明](README_zh.md)

Technical note and reproduction materials for an independent audit of
[`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
at frozen commit:

```text
8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
```

## Result at a glance

- **OpenAI upstream:** official Navier–Stokes Comparator C/D and Euler challenges independently replayed with Comparator, Lean default kernel, and nanoda.
- **Semantic audit:** strong alignment found for the unforced Euler singularity theorem and Clay Navier–Stokes Alternatives C/D.
- **Upstream gap:** native `NavierStokesR3.ProblemStatement.breakdownStatement` is present as a target proposition but is not exported as a proved theorem on the frozen upstream commit.
- **Audit patch:** independently closes that all-viscosity packaging gap as `NavierStokesR3.BreakdownBridge.full_R3_breakdown`, with no weakened definitions, no `sorry`, and no new axioms.

**Start here:** [`AUDIT_REPORT.md`](./AUDIT_REPORT.md)

## Separation rule

1. **OpenAI upstream proved** — Comparator C/D + Euler replay.
2. **Our audit patch additionally proved** — `full_R3_breakdown`.

**Do not conflate the two.**

This repository is an independent technical audit and reproduction bundle. It is not a Clay Mathematics Institute endorsement and does not replace external mathematical peer review.
