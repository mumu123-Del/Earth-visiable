# V3 — Independent Clay semantic bridge

This directory is intentionally empty of copied OpenAI theorem definitions.

Goal: encode the Clay/Fefferman alternatives C and D independently, then prove explicit implication theorems from the upstream Comparator statements to the independent SQV specification.

Required artifacts:

- `SQVClaySpec.lean` — independently authored from the official Clay statement.
- `OpenAIToClayBridge.lean` — imports the upstream challenge/solution and proves implication into `SQVClaySpec`.
- `statement-diff.md` — human-readable quantifier/regularity/domain comparison.
- `NS26-V3-CLAY-BRIDGE.json` — receipt.

Rule: a successful Lean proof of the upstream theorem is not sufficient for V3. The independently authored statement must be reviewed against the official source first.
