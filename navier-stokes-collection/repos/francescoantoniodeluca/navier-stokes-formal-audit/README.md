[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>OpenAI visualization of the vortex mechanism discussed in its Navier–Stokes announcement. <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# A non-programmer's guide to verifying OpenAI's formal Navier–Stokes result

> **You do not need to know programming, Lean, or advanced fluid mechanics to understand what is being checked here.** This page starts from the beginning and then shows three verification paths: a 5-minute evidence check, a 30-minute machine re-check, and a full reproduction.

## Upstream proof audited

- Official repository: [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- Exact audited commit: [`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- Official OpenAI page: [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

This repository is an independent audit of the OpenAI formal proof at the exact commit above. It is not an official OpenAI repository. See the complete [upstream record](UPSTREAM.md).


## 🔎 Verify the result quickly

If you only want to inspect the strongest evidence first, start with these files:

| | File |
|---|---|
| **Final adversarial audit** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **Full technical audit** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Clause-by-clause Clay ↔ Comparator comparison** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **Independent Clay specification** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **Independent semantic bridge** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **End-to-end OpenAI → Clay composition** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Comparator + nanoda + Lean kernel transcript** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **Global repository build exit code** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |
| **Machine-readable audit metadata** | [`AUDIT_MANIFEST.json`](AUDIT_MANIFEST.json) |
| **Neutral registry of external reviews** | [`EXTERNAL_AUDITS.md`](EXTERNAL_AUDITS.md) |


## Start here: what is the Navier–Stokes problem?

The Navier–Stokes equations are mathematical equations used to describe the motion of fluids. In very rough terms, they try to predict how quantities such as velocity and pressure evolve when a fluid moves.

Writing the equations down is not the famous unsolved part. The hard question is whether, in three spatial dimensions, sufficiently well-behaved starting data always produce a solution that stays smooth for all future time, or whether a genuine singularity / breakdown can occur.

This is one of the Clay Mathematics Institute's **Millennium Prize Problems**. The official problem statement by Charles Fefferman describes several acceptable alternatives. OpenAI's formal development targets the two **breakdown alternatives**, traditionally called **(C)** and **(D)**:

- **(C)** concerns the whole space `ℝ³` and an energy-bounded class of solutions;
- **(D)** concerns the periodic three-dimensional torus `ℝ³/ℤ³`.

So “solving the problem” here does **not** mean computing one interesting fluid simulation. It means proving a general mathematical statement: that admissible smooth data can be chosen for which the required global smooth solution does not exist.

## What did OpenAI publish?

OpenAI published a large formal mathematical development in the Lean proof assistant. At the end of that development are two theorems intended to establish the Clay breakdown alternatives (C) and (D).

A normal mathematical paper asks human experts to read the proof and decide whether every argument is valid. A **formal proof** adds another layer: the proof is translated into a precise language in which every logical step must be accepted by a small proof checker.

That checker is Lean's **kernel**.

Think of the difference this way:

```text
ordinary paper
    human reads every argument

formal Lean proof
    human writes the mathematics
            ↓
    Lean turns it into a precise proof object
            ↓
    the kernel checks every logical dependency
```

If a required step is missing, the final theorem cannot be constructed — unless the development explicitly uses an assumption or a placeholder such as `sorry`. That is why this audit does more than simply run `lake build`: it also checks the final theorem's axioms and where the intentional `sorry` placeholders occur.

## What can a successful Lean check actually guarantee?

Suppose Lean accepts a theorem whose formal statement is `X`.

Then, subject to the small trusted kernel and the explicitly reported axioms, Lean gives a very strong guarantee that the supplied proof really proves **X**.

But there is a separate question:

> **Is X really the mathematical statement written in the Clay problem PDF?**

A proof assistant cannot answer that question by reading English mathematical prose. Humans must translate the original statement into formal definitions.

This is the most important distinction in this repository.

We therefore check **three different things**:

```text
A. Did OpenAI really construct a kernel-accepted proof?

B. Is the theorem proved by OpenAI exactly the theorem required by the Comparator challenge?

C. Does that Comparator theorem really imply an independently written formal version of the Clay statement?
```

Only after all three links are checked do we compose the final end-to-end theorem.

## The complete chain, in plain language

You can read the audit as a chain of custody for a mathematical claim:

```text
1. OpenAI's mathematical construction
              ↓
2. final Lean theorems
              ↓
3. official Comparator confirms the exact requested theorem
              ↓
4. Lean kernel + independent nanoda checker accept the proof
              ↓
5. independent Gap.lean proves Comparator statement → ClaySpec statement
              ↓
6. Adapter.lean composes everything into ClayOptionC and ClayOptionD
```

The important point is not merely that all these files “run”. The last file contains actual Lean theorems of type:

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

When `Adapter.lean` is accepted, Lean is checking the **composition of the entire formal causal chain**. If an earlier theorem has the wrong type, if the semantic bridge points in the wrong logical direction, or if a required premise is missing, the final term does not type-check.

## Why there is an independent `ClaySpec.lean`

There would be a circularity problem if we simply asked OpenAI's own code what the Clay statement means.

So this audit creates a separate 228-line file, `ClaySpec.lean`, from the official Fefferman/Clay statement. It imports only Mathlib and was conceptually frozen before the Comparator definitions were compared against it.

Then `Gap.lean` must formally prove that the Comparator formulation is strong enough to imply this independent Clay formulation.

This is where apparently small mathematical differences are checked: coordinate derivatives versus Fréchet derivatives, divergence as a coordinate sum versus trace of a Jacobian, the convection term, Laplacian, pressure gradient, decay conditions, periodicity, and the energy condition.

## What still cannot be delegated completely to a machine?

One human boundary remains unavoidable:

```text
official Fefferman PDF
          ↓
     ClaySpec.lean
```

The kernel can check everything **after** the formal statement has been written. It cannot decide whether a human mistranslated a sentence from the PDF.

For that reason the audit deliberately keeps this boundary small and documents the interpretation choices explicitly. A skeptical reviewer can focus on roughly 228 lines of `ClaySpec.lean` rather than trying to re-read the entire OpenAI proof development.

## What “PASS” means — and what it does not mean

In this repository, **PASS** means that at the pinned versions used by the audit:

- the OpenAI proof chain builds;
- the submitted theorems are accepted by the official Comparator;
- Lean's default kernel accepts them;
- nanoda independently accepts the exported proof;
- the independent Comparator→Clay bridge compiles;
- the final OpenAI→`ClayOptionC` / `ClayOptionD` theorems compile with only the reported allowed axioms.

It does **not** mean that the Clay Mathematics Institute has officially accepted the result, completed its own review process, or awarded the Millennium Prize.

If you are not a programmer, that distinction is the main thing to remember: **the machine-checked formal chain can be independently reproduced; the last connection from mathematical prose to formal specification still deserves human mathematical review.**

## What is being verified?

```text
OpenAI mathematical construction
            ↓
      Lean theorems
            ↓
     ComparatorSolution
            ↓
 official Comparator + Lean kernel + nanoda
            ↓
 exact Comparator statement
            ↓
 independent Gap.lean
            ↓
 independent ClaySpec.lean
            ↓
      Clay options (C) and (D)
```

The key idea is that the proof and the *meaning of the statement* are checked separately.

A Lean kernel can guarantee that a proof term proves its formal theorem. It cannot, by itself, guarantee that the theorem is the right transcription of a sentence in a PDF. That last semantic link is why this audit contains an independently written `ClaySpec.lean` and a small formal bridge, `Gap.lean`.


## A second audit tried to falsify the PASS

After the first audit, a second **adversarial red-team review** was run with the explicit goal of finding a reason the PASS might be wrong.

It did find documentation/tool-provenance issues. They were corrected. The critical verification was then repeated with explicitly identified tools, and **nanoda accepted the solution, the Lean kernel accepted it, Comparator returned success, and the red-team verdict remained `PASS`**.

This matters because the second review was not designed merely to reproduce the previous conclusion. Its detailed findings, remaining trust boundaries, and provenance notes are recorded in [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md).

## Choose your verification level

### 5 minutes — check the recorded evidence

This is a **quick evidence check**, not a fresh reproduction.

1. Open `NAVIER_STOKES_AUDIT.md`.
2. Check the successful Comparator transcript:

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

The expected important lines are:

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

The global repository build also completed with:

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 minutes — recompile the independent semantic chain

Clone the exact OpenAI commit next to this audit repository and compile the three small audit files:

```bash
git clone https://github.com/openai/NavierStokesAndEuler.git audit-openai
git -C audit-openai checkout 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
(cd audit-openai && lake exe cache get)

(cd audit-openai && lake env /bin/bash --noprofile --norc -c '
  set -e
  cd ../semantic-gap-audit
  export LEAN_PATH=.:${LEAN_PATH:-}
  lean -o ClaySpec.olean ClaySpec.lean
  lean -o Gap.olean Gap.lean
  lean -o Adapter.olean Adapter.lean
')
```

If these commands succeed, your own Lean kernel has rechecked the independent specification, the Comparator→Clay bridge, and the final OpenAI→Clay composition.

### Full verification — reproduce the whole chain

For maximum independence:

1. clone the pinned OpenAI commit;
2. obtain the pinned Mathlib cache;
3. run the full `lake build`;
4. run the official Comparator with `ComparatorChallenges/NavierStokes.json`;
5. verify the exported solution with nanoda and the Lean kernel;
6. compile `ClaySpec.lean`, `Gap.lean`, and `Adapter.lean`.

The exact recorded evidence and provenance are in `NAVIER_STOKES_AUDIT.md` and `audit-artifacts/logs/`.

## Why does Lean give a strong guarantee?

Lean does not accept a theorem because it “looks convincing”. A small trusted program called the **kernel** checks the proof object against the theorem's exact formal type.

But one important warning: Lean can compile a file containing `sorry`. Therefore **“`lake build` succeeded” is not enough by itself**.

This audit also checks:

- the final theorem axiom closure with `#print axioms`;
- that the only `sorry` occurrences are the intentional holes in the Comparator Challenge;
- that `ComparatorSolution` derives the requested theorems from the OpenAI construction rather than importing the Challenge proof holes;
- that the official Comparator accepts the submission;
- that nanoda independently accepts the exported proof.

For the final submitted and audit theorems, the reported axiom closure is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

## Why Comparator matters

The Comparator separates the **Challenge** from the **Solution**. Its pinned configuration selects exactly:

```text
NavierStokes.Comparator.navier_stokes_breakdown_R3
NavierStokes.Comparator.navier_stokes_breakdown_periodic
```

uses `NavierStokes.ComparatorSolution`, enables nanoda, and allows only the three axioms shown above.

That prevents a solution from silently changing the theorem it is supposed to prove.

## Why nanoda matters

The same exported proof is checked by two implementations:

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

This does not make bugs impossible, but it reduces dependence on a single checker implementation.

## The most important question: is the Comparator theorem really the Clay theorem?

This is the part that ordinary compilation cannot answer.

`semantic-gap-audit/ClaySpec.lean` was written from the official Fefferman/Clay statement and imports only Mathlib. It does not import OpenAI's proof.

Then `semantic-gap-audit/Gap.lean` imports only:

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

and proves the non-literal correspondences between the two formulations: coordinate derivatives vs. Fréchet derivatives, divergence, convection, Laplacian, pressure gradient, time derivative, decay, periodicity and energy.

The crucial logic for a **non-existence** statement is:

```text
Comparator-admissible data  →  Clay-admissible data
Clay solution               →  Comparator solution
```

Therefore, if the Comparator theorem says that no Comparator solution exists, a Clay solution cannot exist either.

The final bridge theorems are:

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## What still requires human judgment?

There is one unavoidable boundary:

```text
Fefferman's mathematical text  →  ClaySpec.lean
```

The audit deliberately keeps this surface small: `ClaySpec.lean` is 228 lines. Its main explicit interpretation choices are:

- `C∞` on `ℝ³ × [0,∞)` is represented by Mathlib `ContDiffOn ℝ ∞` on the closed half-space;
- a multi-index is represented by a finite word of coordinate directions;
- vector absolute values in the decay conditions are represented by the Euclidean norm.

See `semantic-gap-audit/CLAUSE_COMPARISON.md` for the clause-by-clause comparison.

## What the PASS means

The technical PASS means:

> At the pinned OpenAI commit, the theorems accepted by Lean, the official Comparator and nanoda imply options (C) and (D) of an independently written Lean specification of the relevant Fefferman/Clay statement, subject to the explicitly documented human interpretation boundaries.

It does **not** mean that the Clay Mathematics Institute has officially accepted the result or awarded the Millennium Prize.

## Files to read first

If you do not know Lean, start here:

1. `NAVIER_STOKES_AUDIT.md` — the evidence and verdict;
2. `semantic-gap-audit/CLAUSE_COMPARISON.md` — plain-language statement comparison;
3. `semantic-gap-audit/ClaySpec.lean` — the independent Clay transcription;
4. `semantic-gap-audit/Gap.lean` — the formal semantic bridge;
5. `audit-artifacts/logs/comparator-systemd.log` — the successful Comparator/kernel/nanoda run.

## Pinned baseline

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

The audit is intentionally tied to these exact revisions. Do not silently replace them with a later `main` branch.

---

## Beginner glossary

- **Theorem** — a mathematical statement together with a proof.
- **Lean** — a proof assistant: software for writing mathematics in a language precise enough for a machine to check.
- **Kernel** — the small trusted part of Lean that checks whether a proof object really has the claimed theorem type.
- **Compile / build** — here, asking Lean to elaborate and check the formal files. For final theorems we also inspect their axioms, because a file containing `sorry` can still build.
- **`sorry`** — an explicit placeholder for a missing proof. Useful while developing mathematics, but not acceptable as hidden evidence for a final audited theorem.
- **Axiom** — an assumption the proof is allowed to use without proving it inside the development.
- **Comparator** — an external system that checks that the submitted Solution proves the exact Challenge theorem and uses only permitted axioms.
- **nanoda** — a separate checker used to re-check the exported Lean proof independently of Lean's default kernel implementation.
- **Commit** — an exact snapshot of a Git repository. Pinning a commit prevents the audit from silently changing when the repository later changes.
- **SHA-256 hash** — a fingerprint of a file. If one byte changes, the fingerprint changes with overwhelming probability.
- **`ClaySpec.lean`** — the independent formal transcription of the relevant Clay/Fefferman statement used by this audit.
- **`Gap.lean`** — the formal proof that the Comparator formulation implies the independent Clay formulation.
- **`Adapter.lean`** — the final composition of OpenAI's proved theorems with the independent semantic bridge.

## License and citation

Original Lean/source code created specifically for this audit is licensed under
the [Apache License 2.0](LICENSES/Apache-2.0.txt).

Original written audit material, documentation, and translations are licensed
under [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
(CC BY 4.0).

Reuse, modification, redistribution, and commercial use are welcome under the
applicable license. Attribution is required.

If you use, discuss, adapt, or materially rely on this audit, its formalization,
or its verification results in academic or technical work, please cite this
repository using the metadata in [CITATION.cff](CITATION.cff). Citing this audit
does not replace appropriate citation or attribution of the upstream OpenAI
work or other third-party sources.

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

Third-party material retains its original copyright and licensing terms. See
[THIRD_PARTY.md](THIRD_PARTY.md) and [LICENSE.md](LICENSE.md).
