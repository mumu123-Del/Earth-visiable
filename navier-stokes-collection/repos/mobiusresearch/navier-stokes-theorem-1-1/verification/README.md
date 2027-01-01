# Full Theorem 1.1 verification supplement

Read [REPORT.md](REPORT.md) for the statement correspondence, construction
changes, viscosity rescalings and verification limits. This package supplements
the earlier four-declaration Navier–Stokes/Euler verification release; it does
not replace its evidence.

## Check the downloaded artifacts

Use Python 3.9 or later:

```sh
python3 verify.py --expected-manifest HASH_FROM_RELEASE
python3 -m unittest test_verifier.py
```

Obtain the expected manifest hash from a separately retained release record.
These commands validate artifact integrity and the interpretation of recorded
checker outputs. They do not execute a proof kernel. A hash supplied only by
the same downloaded package is not independent authentication.

## Repeat the actual proof check

Use an unprivileged Linux account, Lean 4.34.0-rc2, the pinned upstream project,
and Comparator, lean4export, nanoda and landrun at the revisions in
`provenance.json`. Follow Comparator's sandbox and environment requirements.

1. Check out upstream commit
   `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538` in an isolated directory.
   Resolve its pinned dependencies and obtain a trusted Mathlib cache.
2. Copy the three supplied files under `sources/NavierStokes/` to the matching
   directory in that checkout. Copy the supplied reference module under
   `sources/ComparatorChallenges/` to its matching directory.
3. Create `verification-inputs/` in the checkout and copy the three JSON files
   from `controls/` into it.
4. Set `COMPARATOR_LANDRUN`, `COMPARATOR_LEAN4EXPORT` and `COMPARATOR_NANODA` to
   the absolute paths of the trusted tools. Ensure `lake` is in `PATH`.
5. From that checkout, execute the supplied `scripts/reproduce.sh`, first with
   `positive`, then `weaker`, then `unproved`. Preserve the full output and exit
   status for each run. The positive run must succeed; both controls must fail
   for the reasons specified in `freeze.json`.

The reference theorem and the deliberately unproved control contain `sorry`
placeholders. That is intentional. They are not supplied proofs. Comparator's
solution check permits only `propext`, `Quot.sound` and `Classical.choice`, so
the unproved control must be rejected. The actual proof is
`sources/NavierStokes/Theorem11Verification.lean` and does not import the
reference module or either control.

The recorded run reused upstream dependency artifacts and compiled the new
proof extension inside Comparator's sandbox. A clean rebuild of all trusted
dependencies is an additional reproducibility choice, not something claimed
for the retained run. The host-specific launch script and inventories are
retained in the internal audit; the public reproduction script uses environment
variables and includes no private machine addresses.
