# Validation model

## Gates

| Gate | Meaning | Promotion condition |
|---|---|---|
| V0 | Reproduction | pinned upstream checkout builds cleanly |
| V1 | Kernel/dependency audit | acceptable axioms; no unapproved proof escape hatch in proof closure |
| V2 | Independent checker | Comparator/nanoda accepts exported proof |
| V3 | Semantic bridge | independently authored Clay C/D spec is implied by upstream theorem |
| V4 | Paper ↔ Lean alignment | analytic claims map to formal declarations without material omissions |
| V5 | Adversarial analytic review | critical lemmas survive focused mathematical red-team |
| V6 | Numerical corroboration | explicit construction/scalings reproduce within certified error bounds |

`V6` can never promote a theorem to proven. Numerical/quantum experiments are evidence only.

## Final statuses

- `UNVERIFIED`
- `REPRODUCED`
- `FORMALLY_CHECKED`
- `SEMANTICALLY_BRIDGED`
- `ADVERSARIALLY_REVIEWED`
- `INDEPENDENTLY_VALIDATED`
- `REFUTED`
- `INCONCLUSIVE`

This repository never emits `CLAY_ACCEPTED`; that is an external institutional status.
