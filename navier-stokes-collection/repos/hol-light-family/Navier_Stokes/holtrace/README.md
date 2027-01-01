# Re-checking the development with HOLTrace

[HOLTrace](https://holtrace.cr.yp.to/) (D. J. Bernstein) records a trace of every primitive inference of a HOL
Light session and checks traces independently. This directory re-checks the whole development, from HOL Light's
core through Multivariate to every file in `src/`, in two ways:

1. **HOLTrace's C checker** (`holtrace-verify`). It is written independently of HOL Light and verifies every
   inference in the trace.
2. **A replay through HOL Light's own kernel**, in a fresh session where the human-readable statement files have
   been loaded first.
   - The replay *matches* every constant of the trace that already exists in the session. For each one, the kernel
     checks that the trace's definition is alpha-equivalent to the session's.
   - So the restored headline theorems are theorems about exactly the constants defined in:
     - `src/ns_statement.ml`;
     - `src/ns_spacetime.ml`, and the calculus it uses from `src/ns_smooth.ml`;
     - `src/ns_thm11_full_statement.ml`;
     - `src/ns_local_iface.ml`;
     - `src/ns_thm31_heat_statement.ml`.

Tracing uses HOLTrace's `hashtt` variant, which makes tracing much faster by changing HOL Light's kernel to
precompute hashes. The replay uses a second copy of HOL Light with HOLTrace's plain install. That copy's kernel
files are those of your HOL Light; HOLTrace only adds its file `holtrace.ml`. So the replay does not depend on
the `hashtt` changes.

## Files

- `run_holtrace.sh HOL_LIGHT_DIR WORK_DIR` (run from the repository root) does everything:
  1. downloads and builds HOLTrace 20250714;
  2. installs it into two copies of your HOL Light, one with the `hashtt` speed-up for tracing and one plain for
     the replay (your HOL Light is not modified);
  3. traces the development;
  4. runs the C checker;
  5. replays the trace.
- `trace.ml` is the tracing session. It loads the prerequisites and `make.ml`, names every theorem bound in the
  session plus the headline theorems, and stops tracing.
- `replay.ml` is the replay session, described above. It then checks the headline theorems and compares names.
- `dynarray_shim.ml` supplies the five `Dynarray` operations HOLTrace uses. It is needed only for OCaml older than
  5.2, which lacks `Dynarray`; the script adds it automatically when needed.

## Requirements and resources

- A built HOL Light, with the `ocaml-hol` toplevel and camlp5. We used HOL Light commit `924faf0c` (2026-06-09)
  with OCaml 4.14.1.
- Also gcc, make, python3, rsync and curl.
- Measured on one core of our machine:

  | step | time | peak memory |
  |---|---|---|
  | tracing (core, Multivariate, development) | 13.5 h | 89 GiB |
  | C checker | 90 s | 32 GiB |
  | kernel replay | 6.1 h | 47 GiB |

  The trace file, as written by `holtrace-save` and not pruned, takes about 4.6 GB of disk.
- `HOLLIGHT_USE_MODULE` must not be set. The copies' sources, which include HOLTrace, have to be loaded instead of
  the precompiled library, so HOL Light is started with `ocaml-hol -init hol.ml`, not through `hol.sh`.
- Tracing cannot be combined with checkpointing, so the trace always starts from a fresh session.

## Results of our run

We ran `run_holtrace.sh` on a clone of this repository. The replay was also run in the `hashtt` copy, with the same
results; it took 6.9 h and 57 GiB there.

- **Trace:** 4,580,627,145 bytes as written by `holtrace-save` (we did not prune it); 33,855 theorems named. Every
  theorem bound in the session got its name, and no naming failed.
- **C checker:**

  ```
  verified 4580627145 bytes, 598006868 lines, 400657 types, 269940235 terms, 163816060 infs, 163816060 thms, 25 typedefs
  ```

- **Kernel replay.**
  - All 163,816,060 inferences were replayed.
  - 881 constants were matched (definitions checked against the session): the 41 constants defined in the
    statement files, and 840 of the library. 1,471 were created from the trace.
  - The 3 axioms and 25 type definitions of the trace matched the session's, so the axioms stayed HOL Light's
    three throughout.
  - Each headline theorem was restored with no hypotheses, concluding exactly its statement constant:

  ```
  RESTORED_CHECK NS_BREAKDOWN_PERIODIC hyps=0 concl_is_NS_BREAKDOWN_PERIODIC_STATEMENT=true
  RESTORED_CHECK NS_BREAKDOWN_R3 hyps=0 concl_is_NS_BREAKDOWN_R3_STATEMENT=true
  RESTORED_CHECK NS_THEOREM_1_1 hyps=0 concl_is_NS_THEOREM_1_1_STATEMENT=true
  RESTORED_CHECK NS_THEOREM_1_1_FULL hyps=0 concl_is_NS_THEOREM_1_1_FULL_STATEMENT=true
  RESTORED_CHECK NS_THEOREM_3_1 hyps=0 concl_is_NS_THEOREM_3_1_STATEMENT=true
  RESTORED_CHECK NS_THEOREM_3_1_HEAT hyps=0 concl_is_NS_THEOREM_3_1_HEAT_STATEMENT=true
  ```

- **Names.** The replay session's theorem list was compared with the restored names: 2,973 identical, 7 different,
  0 absent.
  - The 7 are `dist`, `DIST_SYM`, `DIST_REFL`, `DIST_EQ_0`, `DIST_TRIANGLE`, `DIST_TRIANGLE_LE` and
    `REAL_ABS_SIGN`. HOL Light binds each of these names twice: once in `realax.ml` or `real.ml`, and again in
    `Multivariate/vectors.ml` or `Library/permutations.ml`.
  - So the name means different theorems at different points of a session. This is also why `replay.ml` passes
    an empty list as the restore's list of previously known theorems and compares names separately.
- **Pruning.** `holtrace-prune` reduces a trace to what its named theorems need. On our trace it took 45 min and
  116 GiB (run with CPython; the script asks for `pypy3`). The pruned trace has 2,226,797,643 bytes and 71,250,373
  inferences, still with all 33,855 names, and `holtrace-verify` accepts it (46 s, 17 GiB). Pruned further to one
  headline theorem at a time (about 25 min and 56 GiB each), it gives these traces, each accepted by
  `holtrace-verify`:

  | theorem | inferences | size | named theorems kept: development + library |
  |---|---|---|---|
  | `NS_THEOREM_3_1` | 50,096,004 | 1.56 GB | 4,293 + 6,348 |
  | `NS_THEOREM_3_1_HEAT` | 50,096,902 | 1.56 GB | 4,293 + 6,348 |
  | `NS_THEOREM_1_1` | 50,925,862 | 1.58 GB | 4,416 + 6,357 |
  | `NS_BREAKDOWN_PERIODIC` | 50,994,980 | 1.59 GB | 4,459 + 6,357 |
  | `NS_BREAKDOWN_R3` | 51,691,916 | 1.61 GB | 4,744 + 6,444 |
  | `NS_THEOREM_1_1_FULL` | 51,716,042 | 1.61 GB | 4,760 + 6,444 |

  The construction behind Theorem 3.1 is almost all of each proof. (C) and the full Theorem 1.1, which use Lemma
  10.5, need 0.7 to 0.8 million more inferences than (D) and the first part of Theorem 1.1. Together the six
  traces keep 4,804 of the 12,817 named theorems of the development and 6,445 of the 21,038 of the library.
