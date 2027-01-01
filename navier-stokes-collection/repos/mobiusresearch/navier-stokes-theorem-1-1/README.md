# Checking the full claim behind OpenAI’s Navier–Stokes proof

We took a closer look at what the software actually verifies in OpenAI’s Navier–Stokes proof and extended its formalization to check the complete whole-space statement of Theorem 1.1 as a single theorem—including its forcing, energy, support and viscosity conditions. Both Lean and nanoda accepted the extension, while deliberately weakened and incomplete proofs were rejected. The resulting verification package connects the paper’s claim to the checked mathematics, with sources, logs and reproduction instructions. It also clarifies the construction’s viscosity scaling and corrects our earlier interpretation of its scope. This builds on OpenAI’s existing forced Navier–Stokes construction: our contribution is a fuller formal verification and a clearer account of exactly what has been established.

## Read the result

- [Full statement comparison and verification report](verification/REPORT.md)
- [Lean proof extension](verification/sources/NavierStokes/Theorem11Verification.lean)
- [Recorded checker results](verification/assessment.json)
- [Reproduction instructions](verification/README.md)
- [Download the reviewed verification package](navier-stokes-theorem-1-1-verification-2026-09.zip)

This repository publishes the whole-space Theorem 1.1 supplement. References in the report to an earlier Navier–Stokes/Euler verification release describe prior work; that separate release is not included here. This repository is not affiliated with or endorsed by OpenAI.

## Verify the files

With Python 3.9 or later, from this repository:

```sh
python3 verification/verify.py --expected-manifest 089263569eca94a27a389e6ab301adb5a2f08346a97ceb8a1dbf8da0f299c390
```

This checks the retained package and recorded outcomes; it does not run a proof kernel. The instructions above explain how to repeat the actual proof checks. Obtain the manifest hash from a separately retained release record when authenticating a downloaded copy.

ZIP SHA-256: `b1fedaf951c509db3503ba6c281c50ba82dace6784f93601d35dfc19e3965c43`.

## Scope and attribution

The new proof assembles properties of OpenAI’s existing construction. The recorded run reused dependency artifacts, and both checkers shared a host and exporter. The report documents the correspondence with the paper’s prose; it does not claim an automated prose-equivalence proof or official recognition of a Millennium problem solution.

The upstream formalization is pinned at [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/tree/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538). See [the paper](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf), [LICENSE](LICENSE), and [NOTICE](NOTICE).
