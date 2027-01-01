# Finite time blowup for Navier-Stokes in HOL Light: comparison of the paper, the Lean formalization and the HOL Light formalization

This report compares three objects.

- **The paper**: OpenAI, "Finite time blowup for Navier-Stokes", 166 pages, PDF of 2026-09-08. It is cited by
  section, theorem and equation numbers and by page ("p. 125"); the printed page numbers are the PDF page numbers.
- **The Lean formalization**: openai/NavierStokesAndEuler at commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
  Lean citations are file:line at that commit. `CC` abbreviates `ComparatorChallenges/NavierStokes.lean`; all other
  Lean paths are relative to `NavierStokes/`.
- **The HOL Light formalization**: this repository. The development is in `src/`, the statement audit in `audit/`,
  the HOLTrace scripts in `holtrace/`, and the documentation in `doc/`.

The problem statement is C. L. Fefferman, "Existence and smoothness of the Navier-Stokes equation" (Clay
Mathematics Institute; 6 pages, the last one being the errata). It is cited by equation number and page.

## 0. Summary

**Headline results.** Each theorem below is `|- C` for its statement constant `C`: it has no hypotheses, and it
is proved using only HOL Light's three standard axioms (ETA_AX, SELECT_AX, INFINITY_AX). The development contains
no unproved steps.

| result | HOL theorem | statement constant | file |
|---|---|---|---|
| Clay alternative (D): breakdown on R^3/Z^3, with the periodic pressure required by the errata | NS_BREAKDOWN_PERIODIC | NS_BREAKDOWN_PERIODIC_STATEMENT | src/ns_grand_final.ml |
| Clay alternative (C): breakdown on R^3 | NS_BREAKDOWN_R3 | NS_BREAKDOWN_R3_STATEMENT | src/ns_grand_final.ml |
| Theorem 1.1 of the paper, including its "Consequently" sentence | NS_THEOREM_1_1_FULL | NS_THEOREM_1_1_FULL_STATEMENT | src/ns_thm11_full.ml |
| the first part of Theorem 1.1 (the construction) | NS_THEOREM_1_1 | NS_THEOREM_1_1_STATEMENT | src/ns_grand_final.ml |
| Theorem 3.1 of the paper (the local field near the singular point), including the radial heat equation | NS_THEOREM_3_1_HEAT | NS_THEOREM_3_1_HEAT_STATEMENT | src/ns_thm31_heat.ml |
| Theorem 3.1 without the heat-equation clause | NS_THEOREM_3_1 | NS_THEOREM_3_1_STATEMENT | src/ns_grand_final.ml |

In addition, NS_HEAT_SWIRL_PDE (src/ns_thm31_heat.ml) derives the paper's radial heat equation, in its PDE form,
from the corresponding clause of Theorem 3.1.

**What was checked, and how.**
- *Proofs.* A fresh HOL Light session loads the development, prints each headline theorem with the number of its
  hypotheses (0) and checks that its conclusion is exactly its statement constant, then prints the axioms: only the
  three standard ones. A scan of every loaded file for unproved-theorem constructs found none.
- *Independent re-checking* (Section 6.3). HOLTrace recorded one HOL Light session (the core, the Multivariate
  library and the whole development) as a 4.58 GB trace (not pruned) of 163,816,060 inferences. The independent C
  checker holtrace-verify accepted it. A replay of the whole trace through HOL Light's unchanged kernel, in a fresh
  session where the readable statement files had been loaded first, re-derived all six headline theorems with no
  hypotheses, about constants whose definitions the kernel matched against those files.
- *Statements* (Sections 1 and 2). A clause-by-clause comparison with Fefferman's text and with the Lean
  comparator statements; the definitional dependency cone, computed in HOL; 24 sanity theorems that test the
  definitions on examples; an independent formalization of (C) and (D), written from Fefferman's text alone and
  proved equivalent to ours; an adversarial review and an external audit, neither of which found a critical or
  major issue.
- *The paper* (Section 5). No mathematical error was found. There are gaps and imprecisions, chiefly facts used
  later but not stated, and one wrong cross-reference. Each gap is handled in the HOL development.

**The one caveat on the human side.** No proof checker can decide whether a formal statement means what the
informal one says. The formulation of the statements is for readers to confirm. Section 2 lists everything needed
for that (the files to read, a few hundred lines of definitions, and the evidence), and Section 1 compares the
statements clause by clause.

## 1. The statements

### 1.1 How to read the comparison

(C) and (D) have the shape `!nu. &0 < nu ==> ?u0 f. DATA(u0,f) /\ ~(?u p. SOL(nu,u0,f,u,p))`. Version X implies
version Y when DATA_X implies DATA_Y and SOL_Y implies SOL_X: a smaller data class or a larger solution class makes
a breakdown statement stronger. In the tables, "=" means equivalent (by the standard arguments of 1.3 and 1.6), and
"HOL+" or "HOL-" means that the HOL clause makes the HOL statement stronger or weaker. For the existence statements
of Theorems 1.1 and 3.1, "+" means that more properties of the witnesses are asserted.

### 1.2 The three texts

**Fefferman.** Alternative (C), p. 2: "Take ν > 0 and n = 3. Then there exist a smooth, divergence-free vector
field u°(x) on R^3 and a smooth f(x,t) on R^3 × [0,∞), satisfying (4), (5), for which there exist no solutions
(p,u) of (1), (2), (3), (6), (7) on R^3 × [0,∞)." Alternative (D), p. 2, has the same form, with (8) and (9) on the
data and (1), (2), (3), (10), (11) on the solutions.

| eq. | content (pp. 1-2) |
|---|---|
| (1), (2) | the momentum equation and div u = 0, for x in R^n and t ≥ 0 |
| (3) | u(x,0) = u°(x), with u° a given C^∞ divergence-free field |
| (4) | abs(∂_x^α u°(x)) ≤ C_αK (1 + abs(x))^-K on R^n, for any α and K |
| (5) | abs(∂_x^α ∂_t^m f(x,t)) ≤ C_αmK (1 + abs(x) + t)^-K on R^n × [0,∞), for any α, m, K |
| (6) | p, u in C^∞(R^n × [0,∞)) |
| (7) | the integral of abs(u(x,t))^2 over R^n is < C for all t ≥ 0 (bounded energy) |
| (8) | u°(x + e_j) = u°(x) and f(x + e_j, t) = f(x,t) for 1 ≤ j ≤ n |
| (9) | abs(∂_x^α ∂_t^m f(x,t)) ≤ C_αmK (1 + abs(t))^-K on R^3 × [0,∞); in place of (4) and (5), u° need only be smooth |
| (10) | u(x,t) = u(x + e_j, t) on R^3 × [0,∞) |
| (11) | p, u in C^∞(R^n × [0,∞)) |

The errata (p. 6) make two changes:
1. "The further condition p(x + e_j, t) = p(x, t) should be made explicit in Eqn (8)."
2. A sign correction of the weak formulation, which the errata call "Eqn (10)". In the text that formula is (12)
   (p. 3).

So the errata number the equations two lower than the text, and their "Eqn (8)" is the text's (10), the
periodicity of the solution. Read as the text's (8), the condition would sit among conditions on the data only,
yet it constrains the unknown pressure. Either way it belongs to the solution class, and HOL, Lean and the paper
(Section 10.5, p. 125: "as required in the erratum") all put it there.

**Lean.** CC copies the statement file of DeepMind's formal-conjectures project (upstream commit 8bf45ed, cited at
CC:25-32), with imports and namespace adapted; the upstream file itself was not compared here. CC:273-284,
verbatim (in the submission the two proofs are supplied):

```lean
theorem navier_stokes_breakdown_R3 (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionDecay u₀ ∧ ForceConditionDecay f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ f v p) := by
  sorry

/-- (D) Breakdown of Navier–Stokes Solutions on ℝ³/ℤ³. -/
theorem navier_stokes_breakdown_periodic (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionPeriodic u₀ ∧ ForceConditionPeriodic f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p) := by
  sorry
```

The definitions are at CC:81-269. ComparatorSolution.lean:16-27 proves the same two statements over
ComparatorDefinitions.lean, which differs from CC only in its header comment and in omitting the two challenge
theorems. The comparator configuration, ComparatorChallenges/NavierStokes.json, names these two theorems, permits
only the axioms propext, Quot.sound and Classical.choice, and enables the independent nanoda checker. The
paper-level statements are separate: Theorem 1.1 is NavierStokesR3.ProblemStatement.breakdownStatement
(R3/ProblemStatement.lean:150-153), and Corollary 10.6 is PeriodicPaper.breakdownStatement
(PeriodicPaperTheorem.lean:148-151).

**HOL.** src/ns_statement.ml has no `needs` line: it consists of 13 definitions, about 100 lines, on top of the HOL
Light library, followed by 8 small lemmas. The two statements, verbatim:

```
let NS_BREAKDOWN_R3_STATEMENT = new_definition
 `NS_BREAKDOWN_R3_STATEMENT <=>
  !nu. &0 < nu
       ==> ?(u0:real^3->real^3) (f:real^3->real->real^3).
              ns_initial_field u0 /\ ns_initial_decay u0 /\
              ns_smooth_field f /\ ns_force_decay f /\
              ~(?(u:real^3->real->real^3) (p:real^3->real->real).
                   ns_smooth_field u /\ ns_smooth p /\
                   ns_equations nu f u p /\ (!x. u x (&0) = u0 x) /\
                   ns_bounded_energy u)`;;

let NS_BREAKDOWN_PERIODIC_STATEMENT = new_definition
 `NS_BREAKDOWN_PERIODIC_STATEMENT <=>
  !nu. &0 < nu
       ==> ?(u0:real^3->real^3) (f:real^3->real->real^3).
              ns_initial_field u0 /\
              (!x j. 1 <= j /\ j <= 3 ==> u0(x + basis j) = u0 x) /\
              ns_smooth_field f /\
              (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t ==> f (x + basis j) t = f x t) /\
              ns_force_decay_periodic f /\
              ~(?(u:real^3->real->real^3) (p:real^3->real->real).
                   ns_smooth_field u /\ ns_smooth p /\
                   ns_equations nu f u p /\ (!x. u x (&0) = u0 x) /\
                   (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t
                            ==> u (x + basis j) t = u x t /\
                                p (x + basis j) t = p x t))`;;
```

### 1.3 The calculus layer: smoothness, derivatives and t = 0

**HOL.** Fields are curried (`g x t` with `x:real^3`, `t:real`). Partial derivatives are classical one-variable
derivatives, index 0 being time (src/ns_statement.ml, verbatim):

```
let ns_has_partial = new_definition
 `ns_has_partial (k:num) (g:real^3->real->real) (x:real^3) (t:real) (d:real) <=>
    if k = 0 then ((\s. g x s) has_real_derivative d) (atreal t within {s | &0 <= s})
    else ((\s. g (x + s % basis k) t) has_real_derivative d) (atreal (&0))`;;

let ns_partial = new_definition
 `ns_partial (k:num) (g:real^3->real->real) (x:real^3) (t:real) =
    @d. ns_has_partial k g x t d`;;

let ns_iter_partial = define
 `(ns_iter_partial [] (g:real^3->real->real) = g) /\
  (ns_iter_partial (CONS (k:num) l) g = ns_partial k (ns_iter_partial l g))`;;

let ns_smooth = new_definition
 `ns_smooth (g:real^3->real->real) <=>
    !l. ALL (\k. k <= 3) l
        ==> (lift o (\z. ns_iter_partial l g (fstcart z) (drop(sndcart z))))
              continuous_on {z:real^(3,1)finite_sum | &0 <= drop(sndcart z)} /\
            (!k x t. k <= 3 /\ &0 <= t
                     ==> ?d. ns_has_partial k (ns_iter_partial l g) x t d)`;;
```

The time derivative is one-sided at t = 0 and two-sided for t > 0; space derivatives are taken at a fixed time.
For t ≥ 0 the limit is non-trivial (NS_TRIVIAL_LIMIT_HALFLINE), so `ns_partial` is the derivative whenever one
exists (NS_PARTIAL_UNIQUE). At t < 0 a time derivative is an unspecified choice value, but nothing at t ≥ 0 reads
it: time derivatives at t ≥ 0 use only times ≥ 0, and space derivatives use only the same time. So `ns_smooth g`
says that every iterated partial, in every order, exists on the closed half-space R^3 × [0,∞) and is jointly
continuous there; `ns_smooth_field` applies this to each component.

**Lean.** Smoothness is `ContDiffOn ℝ ∞` on `univ ×ˢ Ici 0` (CC:177, 232, 235). Time derivatives are
`derivWithin (·) (Ici 0)` (CC:222-224) and space derivatives are `fderiv`. In the `ContDiff` scope, `∞` means all
finite orders, whereas `⊤` would mean analytic in this Mathlib (ProblemStatement.lean:18-19); the statement files
use `∞`.

**Equivalence.** Both notions mean C^∞ up to the boundary t = 0.
- Fréchet implies classical: restrict to coordinate lines.
- Classical implies Fréchet: continuous partials give C^1 by the mean-value argument, which applies because every
  coordinate segment between two points of R^3 × [0,∞) stays inside it; then induct on the order.
- By Seeley extension, both are equivalent to being the restriction of a C^∞ function on R^4.

HOL proves the direction Fréchet implies classical, for maps smooth on an open superset of the half-space
(NS_BRIDGE_SMOOTH, NS_BRIDGE_SMOOTH_FIELD and NS_BRIDGE_EQUATIONS in src/ns_bridge.ml). That is the direction the
proofs use: the constructed force is Fréchet-smooth on all of space-time, and competing solutions are handled
entirely in the classical notions. The converse, which would show that the HOL data classes contain only Fréchet
data, is the standard theorem above and is not formalized; the actual witnesses do not need it, since u0 = 0 and
the force is `ns_curry` of a map smooth on all of space-time.

A weaker reading of (6), "smooth for t > 0 and continuous at t = 0", would enlarge the solution class and so make
(C) and (D) stronger. No version adopts it.

### 1.4 (C), clause by clause

| clause | Fefferman | Lean (CC) | HOL (src/ns_statement.ml) | dir |
|---|---|---|---|---|
| quantifiers | "Take ν > 0 ... there exist u°, f ... no solutions (p,u)" | `nu > 0` hypothesis, `∃ u₀ f`, `¬ ∃ v p` (273-276) | `!nu. &0 < nu ==> ?u0 f. ... ~(?u p. ...)` | = |
| u° smooth and divergence-free | (3); (C) | `ContDiff ℝ ∞ u₀`; trace of `fderiv` is 0 (81, 137-139) | `ns_initial_field`: the time-independent field is `ns_smooth_field`, and the sum of the partials of u0_i in direction i is 0 | = |
| (4) | for any α and K | `∀ m (K : ℝ), ∃ C, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖)^K` (155) | `ns_initial_decay`: for each component, word of space indices and `K:num`, a bound `C / (&1 + norm x) pow K` on the iterated partial at t = 0 | = |
| f smooth on R^3 × [0,∞) | (C) | `ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ici 0)` (177) | `ns_smooth_field f` | = |
| (5) | ∂_x^α ∂_t^m, weight (1 + abs(x) + t)^-K | `iteratedFDerivWithin` on the half-space, t ≥ 0 (190-191) | `ns_force_decay`: every word over {0,...,3}, in any order, for t ≥ 0 | HOL+ (= for smooth f) |
| (6) | p, u in C^∞(R^3 × [0,∞)) | `ContDiffOn ℝ ∞` for v and for p (232, 235) | `ns_smooth_field u /\ ns_smooth p` | = |
| (1), (2) for t ≥ 0 | | `derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) = nu • Δ (v · t) x - gradient (p · t) x + f x t`; divergence 0 (222-227) | `ns_equations`: one-sided ∂_0 u_i + Σ_j u_j ∂_j u_i = ν Σ_j ∂_j ∂_j u_i - ∂_i p + f_i, and Σ_i ∂_i u_i = 0, for t ≥ 0 | = |
| (3) | u(x,0) = u°(x) | `v x 0 = u₀ x` (229) | `!x. u x (&0) = u0 x` | = |
| (7) | uniform in t, strict | `MemLp` 2 at each t ≥ 0, and `∃ E, ∀ t ≥ 0, ∫ ‖v x t‖^2 < E` (250-253) | `ns_bounded_energy`: `?C. !t. &0 <= t ==>` integrable on R^3 and integral `< C` | = |
| pressure | smoothness only | smoothness only | smoothness only | = |

No version restricts the growth of the pressure in (C). That is the situation the paper's Lemma 10.5 is designed
for ("no spatial growth condition has been imposed on P", p. 121), and the HOL comparison lemma
NS_R3_COMPARISON_STATEMENT (src/ns_r3_iface.ml) likewise imposes nothing on the competitor's pressure.

All three read "Take ν > 0" universally, with the data allowed to depend on ν. An existential reading would be
equivalent anyway, by scaling: (10.22) on R^3 (p. 124), and the period-preserving map u ↦ ν u(x, ν t) on the torus.
All three proofs use the same witnesses: u0 = 0 and the force of Theorem 1.1 at viscosity ν (Lean:
R3/ComparatorBridge.lean:85; HOL: NS_R3_BREAKDOWN_FROM_CANDIDATES in src/ns_endgame_c.ml).

### 1.5 (D), clause by clause, and the periodic pressure

Smoothness, (1)-(3) and (11) are as in (C). No version has an energy condition or a spatial decay condition.
Periodicity is by the unit shifts e_j, j = 1, 2, 3; positive shifts for all x give the negative ones.

| periodic object | Fefferman | Lean (CC) | HOL (src/ns_statement.ml) |
|---|---|---|---|
| u°, all x | (8) | `IsOnePeriodic u₀` (121-122, 167) | `!x j. 1 <= j /\ j <= 3 ==> u0(x + basis j) = u0 x` |
| f, t ≥ 0 | (8) | `∀ t ≥ 0` (202) | the same for `f x t`, with `&0 <= t` |
| u, t ≥ 0 | (10) | `∀ t ≥ 0` (267) | in the solution class, with `&0 <= t` |
| p, t ≥ 0 | errata, p. 6 | `∀ t ≥ 0` (268-269, "following the errata") | in the solution class, with `&0 <= t` |

Condition (9) is CC:204-205 (`iteratedFDerivWithin`, weight (1 + t)^-K) and `ns_force_decay_periodic` in HOL (every
word of indices: HOL+, and = for smooth f). The witnesses are u0 = 0 and the periodized force
(PeriodicPaperComparator.lean:52; NS_PERIODIC_BREAKDOWN_FROM_CANDIDATES in src/ns_endgame_d.ml).

**The pressure condition.** The momentum equation forces ∇p to be periodic, since every other term is. Without the
erratum, therefore, p = q + a(t)·x + c(t) with q periodic, and (u, q) solves the periodic-pressure problem with the
force f - a(t). The literal text without the erratum would thus have to exclude solutions for every additional
spatially uniform force a(t); equivalently, after a Galilean change of frame, for forces translated along an
arbitrary smooth path B(t) with B(0) = B'(0) = 0 and B'' = a. The erratum removes this freedom. All three
versions use the erratum form, and the proofs need it: the uniqueness step of Corollary 10.6 ("periodic
integration removes both the transport and pressure terms", p. 126) and NS_PERIODIC_UNIQUENESS
(src/ns_periodic_uniq.ml) use the periodicity of both pressures. With p = q + a(t)·x, the pressure term contributes
a(t) times the integral of w over T^3, which need not vanish. The sanity theorem NS_SANITY_ERRATUM_BITES (Section
2.3) shows that the clause has force: u = t e_1, p = -x_1 satisfies every other (D) solution clause for zero data and
zero force. The erratum form is the official statement; the reading without it is a different, stronger claim,
which none of the three proves.

### 1.6 Energy, decay and junk values

**Energy.** On a non-integrable function, HOL's `integral` (the gauge integral, improper on the whole space)
returns a choice value, and Lean's Bochner integral returns 0. So both versions carry an explicit integrability
conjunct (Lean: CC:250 and the comment at R3/ProblemStatement.lean:69-70). For continuous integrands ≥ 0, gauge
integrability is absolute integrability, i.e. Lebesgue integrability, with the same value
(NONNEGATIVE_ABSOLUTELY_INTEGRABLE in HOL Light's Multivariate/integration.ml; the sanity theorem
NS_SANITY_ENERGY_MORE proves the equivalence for `ns_bounded_energy`). Hence HOL, Lean and (7) agree; in all three
the constant is uniform in t and the bound is strict.

**Decay.** HOL bounds each component of each iterated partial along a word of indices, with `K:num`. Lean bounds the
operator norm of the m-th Fréchet derivative, with real K. These are equivalent: the operator norm and the largest
of the finitely many partials of order m bound each other up to constants depending on m and the dimension, and
integer exponents suffice because 1 + abs(x) + t ≥ 1. HOL quantifies over all orders of mixed partials where
Fefferman writes ∂_x^α ∂_t^m; for smooth f this is the same by Schwarz, and as a data condition it can only make
the HOL statement stronger.

**Junk values.** HOL's choice values, and Lean's conventions `fderiv` = 0 and divergence = 0 at
non-differentiable points (CC:77-78), never matter: in each statement every derivative that is read is guaranteed
to exist by a smoothness clause on the same function.

### 1.7 Theorem 1.1

**Paper** (p. 1): "For every ν > 0 there exist a force f ∈ C_c^∞(R^3 × (0,∞); R^3), a compact set K ⊂ R^3, and
smooth velocity and pressure fields u, p on R^3 × [0,1) satisfying [(1.1): the Navier-Stokes equations,
∇·u = 0, u(·,0) = 0] such that supp u(·,t) ∪ supp p(·,t) ⊂ K for every 0 ≤ t < 1, sup_{0≤t<1} ‖u(t)‖_L2 < ∞,
limsup_{t↑1} ‖u(t)‖_L∞ = ∞. Consequently, there is no smooth solution (u,P) on R^3 × [0,∞) with the same force
and initial datum whose kinetic energy is uniformly bounded."

**HOL.** Space-time points are `pastecart x (lift t) : real^(3,1)finite_sum`, with time as coordinate 4; scalar
fields take values in `real^1`. The derivatives are Fréchet partials, `partial_derivative i f x =
frechet_derivative f (at x) (basis i)`, and `smooth_map_on M f <=> !n. continuously_differentiable n M f`, with
derivatives within M (src/ns_smooth.ml). From src/ns_spacetime.ml, verbatim:

```
let ns_residual = new_definition
 `ns_residual nu (u:real^(3,1)finite_sum->real^3)
                 (p:real^(3,1)finite_sum->real^1) z =
    partial_derivative 4 u z +
    vsum(1..3) (\j. u z$j % partial_derivative j u z) -
    nu % ns_laplacian u z + ns_grad p z`;;

let ns_blowup_candidate = new_definition
 `ns_blowup_candidate nu (u:real^(3,1)finite_sum->real^3)
                         (p:real^(3,1)finite_sum->real^1)
                         (f:real^(3,1)finite_sum->real^3) (K:real^3->bool) <=>
    compact K /\
    smooth_map_on {z | drop(sndcart z) < &1} u /\
    smooth_map_on {z | drop(sndcart z) < &1} p /\
    smooth_map_on (:real^(3,1)finite_sum) f /\
    (?t0. &0 < t0 /\
          !z. drop(sndcart z) < &1 /\ (drop(sndcart z) <= t0 \/ ~(fstcart z IN K))
              ==> u z = vec 0 /\ p z = vec 0) /\
    (!z. drop(sndcart z) <= &0 \/ &2 <= drop(sndcart z) \/ ~(fstcart z IN K)
         ==> f z = vec 0) /\
    (!z. drop(sndcart z) < &1 ==> ns_residual nu u p z = f z /\ ns_div u z = &0) /\
    ~bounded (IMAGE u {z | drop(sndcart z) < &1})`;;
```

From src/ns_thm11_full_statement.ml, verbatim. NS_THEOREM_1_1_STATEMENT (src/ns_spacetime.ml) is the same statement
without the last conjunct, the "Consequently" sentence.

```
let NS_THEOREM_1_1_FULL_STATEMENT = new_definition
 `NS_THEOREM_1_1_FULL_STATEMENT <=>
  !nu. &0 < nu
       ==> ?(u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
            (f:real^(3,1)finite_sum->real^3) (K:real^3->bool).
             ns_blowup_candidate nu u p f K /\
             (?C. !t. &0 <= t /\ t < &1
                      ==> (\x. lift(norm(u(pastecart x (lift t))) pow 2))
                            integrable_on (:real^3) /\
                          drop(integral (:real^3)
                                 (\x. lift(norm(u(pastecart x (lift t))) pow 2)))
                          <= C) /\
             ~(?(v:real^3->real->real^3) (q:real^3->real->real).
                  ns_smooth_field v /\ ns_smooth q /\
                  ns_equations nu (ns_curry f) v q /\ (!x. v x (&0) = vec 0) /\
                  ns_bounded_energy v)`;;
```

**Lean.** `breakdownStatement := ∀ ν > 0, ∃ u p f K, CandidateProperties ν u p f K ∧ ¬ Nonempty
(GlobalFiniteEnergySolution ν f)` (R3/ProblemStatement.lean:150-153), proved as NavierStokesR3.theorem_1_1
(R3/Theorem.lean:46). Unprefixed line numbers in the table refer to R3/ProblemStatement.lean.

| clause | paper (p. 1) | Lean | HOL | HOL vs paper |
|---|---|---|---|---|
| force | f in C_c^∞(R^3 × (0,∞)) | `ContDiff ℝ ∞ f`, `HasCompactSupport f`, `tsupport f` in positive times (66-67, 101-102) | smooth on R^4; f = 0 if t ≤ 0, t ≥ 2 or x outside K | + (note 2) |
| u, p smooth | on R^3 × [0,1) | `ContDiffOn` on `Ico 0 1 ×ˢ univ` (94-95; ProblemStatement.lean:42) | smooth on the open set {t < 1}, negative times included | + |
| at rest | u(·,0) = 0 | u(0,x) = 0 (103); rest for abs(t) ≤ 3/8 in the separate theorem_1_1_with_initial_rest (R3/Theorem.lean:26-31) | some t0 > 0 with u = p = 0 for t ≤ t0 | + (note 1) |
| supports | in K for 0 ≤ t < 1 | `tsupport` ⊆ K (96-100) | u = p = 0 outside K for t < 1; K compact | = (K closed) |
| equations | (1.1) on [0,1) | residual = f on (0,1), divergence 0 on [0,1) (104-107) | `ns_residual` = f and `ns_div` = 0 on {t < 1} | = |
| energy | sup over [0,1) of ‖u(t)‖_2 < ∞ | `UniformFiniteEnergy (Ico 0 1) u` (81-83, 108) | some C with integrability and integral ≤ C on [0,1) | = |
| blowup | limsup of ‖u(t)‖_∞ as t ↑ 1 is ∞ | `SpeedUnboundedAtOne` (109; ProblemStatement.lean:94-96) | `~bounded (IMAGE u {t < 1})` | = (note 3) |
| "Consequently" | no smooth global solution with the same force, zero datum and bounded energy | `¬ Nonempty (GlobalFiniteEnergySolution ν f)` (153); its equation is imposed for t > 0 only (125-135) | the (C) solution class with zero datum and force `ns_curry f` | = (note 4) |

Notes.
1. **Initial rest.** Corollary 10.6 needs it ("they are smooth across t = t0, since the original fields and force
   vanish on an interval after their initial time", p. 125). The fact is (10.2) of Proposition 10.1 (p. 117), not
   part of the printed Theorem 1.1. Lean carries it in a separate theorem that periodic_corollary uses; HOL builds
   it into `ns_blowup_candidate`, so the HOL Theorem 1.1 is slightly stronger than the printed one.
2. **Force support.** C_c^∞(R^3 × (0,∞)) follows from the HOL clauses, though not syntactically (proved as
   NS_SANITY_FORCE_SUPPORT): t0 < 1, since otherwise u = 0 on {t < 1}, contradicting unboundedness; on the open set
   {t < t0}, u = p = 0, so f equals the residual, which is 0; by continuity f = 0 for t ≤ t0. So supp f lies in
   K × [t0, 2], which is compact in R^3 × (0,∞). The bound K × [0,2] is the one the paper's proof gives (p. 124).
3. **Blowup.** u is continuous on {t < 1} and vanishes off K × [t0, 1), so it is bounded on {t ≤ T} for every
   T < 1. Hence unboundedness on {t < 1} means unboundedness near t = 1, i.e. the limsup statement
   (NS_SANITY_BLOWUP_MEANING proves the Lean form `SpeedUnboundedAtOne` from the HOL clause).
4. **Competitor class.** HOL's class is Clay's, with the equation at t ≥ 0 (one-sided at t = 0). The Lean class,
   with the equation for t > 0 only, is larger, but equal to it by continuity.
5. **Energy bound.** No HOL derivation of (C) or (D) uses the energy bound of Theorem 1.1:
   NS_R3_BREAKDOWN_FROM_CANDIDATES and NS_PERIODIC_BREAKDOWN_FROM_CANDIDATES assume only blowup candidates. The
   bound is in the statement for faithfulness to the paper.

### 1.8 Theorem 3.1

**Paper** (Section 3, pp. 15-16), at viscosity one, with τ = 1 - t, r^2 = x_1^2 + x_2^2, q the positive root of
q - z^2 q^(2h) = τ, and X = r^2/(2q): there are constants 0 < h < 1/100, q* > 0, 0 < Xa < Xext < ∞ and smooth fields
on Ω* = {τ > 0, q < q*} with (i) u = curl A + B e_θ (3.3), A and B e_θ smooth at the axis, u exactly
divergence-free; (ii) uniform bounds of all Cartesian space-time derivatives of A, B e_θ, p on compact spatial sets
with c ≤ q ≤ c' < q*, up to τ = 0; (iii) the flatness (3.4) of the residual R(u,p) as q ↓ 0 for X ≤ X1, and for
X ≥ Xext a zero residual with the exterior formulas (3.5), where Hext is smooth on [0,∞) with bounded derivatives
and K satisfies the radial swirl heat equation -∂_τ K = ∂_r^2 K + r^-1 ∂_r K - r^-2 K; (iv) the growth (3.6) of
u_θ along the ray r = (2 Xin τ)^(1/2).

**HOL.** NS_THEOREM_3_1_HEAT_STATEMENT (src/ns_thm31_heat_statement.ml) existentially quantifies h, qstar, Xa, Xext, Xin, e0,
a sequence Hd (Hd 0 is Hext, Hd n its n-th one-sided derivative) and fields A, Bth, p on space-time; the swirl part
B e_θ is the azimuthal field Bth. The notation is defined in src/ns_local_iface.ml; verbatim:

```
let ns_q = new_definition
 `ns_q h z tau = @q. &0 < q /\ q - z pow 2 * q rpow (&2 * h) = tau`;;

let ns_qq = new_definition
 `ns_qq h (z:real^(3,1)finite_sum) = ns_q h (fstcart z$3) (&1 - drop(sndcart z))`;;

let ns_local_domain = new_definition
 `ns_local_domain h qstar =
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < qstar}`;;

let ns_heat_swirl = new_definition
 `ns_heat_swirl h (Hext:real->real) r tau =
    r rpow (--(&1 + &2 * h)) * Hext(tau / r pow 2)`;;
```

Lean citations in the table are to LocalPaperTheorem.lean (the structure Properties, :53-84).

| clause | paper | Lean | HOL | dir |
|---|---|---|---|---|
| constants | 0 < h < 1/100, q* > 0, 0 < Xa < Xext | :55-57 | `&0 < h /\ h < &1 / &100 /\ &0 < qstar /\ &0 < Xin /\ Xin < Xa /\ Xa < Xext /\ &0 < e0` | = |
| domain and smoothness | smooth on Ω* | `ContDiffOn ℝ ∞` on all of {t < 1} (:58-61) | `smooth_map_on (ns_local_domain h qstar)` for A, Bth, p, with q from `ns_q` | = (Lean +) |
| (i) | u = curl A + B e_θ, exactly divergence-free | decomposition, angular direct field, divergence 0 (:62-66) | the velocity is `ns_curl A + Bth`; Bth has zero third component, is orthogonal to (x_1, x_2, 0), and `ns_div Bth = 0` (so B is axisymmetric) | = |
| (ii) | bounds for c ≤ q ≤ c' < q*, up to τ = 0 | `UniformJetsOnScaleStrips` for any c' (:70-72), plus smooth extensions (:67-69) | for compact K0, 0 < c ≤ c' < qstar and every word of indices in {1,...,4}, one bound M for the iterated partials of A, Bth, p | = (Lean +) |
| (iii), (3.4) | ∂_x^α ∂_t^b R(u,p) = O(q^N) for 0 ≤ X ≤ X1, q ↓ 0 | `residual_flatness` (:73-78) | for every word l, N and X1, some C and q1 > 0 with the bound C q^N where X ≤ X1 and q ≤ q1 | = |
| (iii), (3.5) | for X ≥ Xext: R = 0, A = 0, B = K, p = -∫_r^∞ K^2/ρ dρ | `exterior` (:79-83), with an explicit profile | the same, plus integrability of K^2/ρ on [r,∞), with K = `ns_heat_swirl h (Hd 0)` | = |
| Hext | smooth on [0,∞), each derivative bounded | C 2^(1/2+h) H_(1+h)(4y) for a constant C (LocalHeatFormula.lean:19-20) | Hd n has one-sided derivative Hd (n+1) on [0,∞), and each Hd n is bounded | = (Lean +) |
| heat equation | -∂_τ K = ∂_r^2 K + r^-1 ∂_r K - r^-2 K | Properties.exterior_heat_equation, r, τ > 0 (LocalPaperHeat.lean:40) | the ODE below, for y ≥ 0; NS_HEAT_SWIRL_PDE gives the PDE for r, τ > 0 | = |
| (iv), (3.6) | u_θ = τ^-(1/2+h) (e0 + O(τ^(2h))) on the ray | `AngularRayGrowth` (:42-46) | some C, τ1 > 0 with `abs(tau rpow (&1 / &2 + h) * u$2 - e0) <= C * tau rpow (&2 * h)` at (√(2 Xin τ), 0, 0, 1 - τ) for 0 < τ < τ1 | = |

On the ray (√(2 Xin τ), 0, 0) the azimuthal direction is e_2, so u_θ is the second component. The heat clause is
the similarity form of the PDE, verbatim:

```
(!x. &0 <= x ==> x pow 2 * Hd 2 x + (&1 / &4 + &2 * (&1 + h) * x) * Hd 1 x + h * (&1 + h) * Hd 0 x = &0)
```

With y = τ/r^2 and K = r^(-1-2h) Hext(y), the PDE residual -∂_τ K - (∂_r^2 K + r^-1 ∂_r K - r^-2 K) is
-4 r^(-3-2h) times the left side of the ODE at y. NS_HEAT_SWIRL_PDE states: under the derivative chain and the
ODE, for all r > 0 and τ > 0, the classical derivatives ∂_τ K, ∂_r K and ∂_r^2 K exist and satisfy the PDE.
NS_THEOREM_3_1_STATEMENT (src/ns_local_iface.ml) is the same statement without the ODE conjunct, and
NS_THEOREM_3_1_HEAT_IMP proves that the heat version implies it. Without the heat clause, Hext would be constrained
only by its bounded derivatives and by its values on [0, 1/(2 Xext)], the range of τ/r^2 in the exterior region,
since τ ≤ q there; the clause makes the exterior field the paper's heat solution. The witness is
Hext(y) = 2^(1/2+h) c H(4y), the same form as the Lean profile.

### 1.9 Summary of differences

| item | Fefferman / paper | Lean | HOL | assessment |
|---|---|---|---|---|
| calculus | classical C^∞(R^3 × [0,∞)) | Fréchet `ContDiffOn`, closed half-space | iterated one-variable partials, one-sided at t = 0, continuous on the closed half-space | equivalent (1.3); HOL proves Fréchet implies classical |
| equation at t = 0 | required (t ≥ 0) | comparator: `derivWithin`; Theorem 1.1 competitor: t > 0 only | one-sided, t ≥ 0 | equivalent by continuity |
| (5), (9) | ∂_x^α ∂_t^m | operator norm of the m-th derivative | all words, any order | HOL+ on data; = for smooth f |
| (4) | multi-index, any K | `iteratedFDeriv`, real K | words of space indices, `K:num` | = |
| (7) | Lebesgue | `MemLp` 2 and a Bochner bound | integrability and a gauge-integral bound | = |
| pressure in (C) | unrestricted | unrestricted | unrestricted | = |
| pressure in (D) | periodic (errata) | periodic | periodic | = the official text |
| Theorem 1.1 | with "Consequently" | with it | with it (NS_THEOREM_1_1_FULL); rest on [0, t0]; supp f in K × [0,2] | HOL+ on the construction; = on the last clause |
| Theorem 3.1 | (i)-(iv) with the heat equation | the same, with an explicit exterior profile, in the paper-results part of the Lean | (i)-(iv) with the heat equation (NS_THEOREM_3_1_HEAT) | = |

## 2. Auditing the statements

### 2.1 What a reader must check

Only the statement files need to be read; everything else is proof, checked by HOL Light's kernel.

| file | content |
|---|---|
| src/ns_statement.ml | the Clay notions and statements (C) and (D): 13 definitions, about 100 lines |
| src/ns_spacetime.ml, with continuously_differentiable, smooth_map_on, partial_derivative and iterated_partial from src/ns_smooth.ml | the blowup candidate and NS_THEOREM_1_1_STATEMENT |
| src/ns_thm11_full_statement.ml | NS_THEOREM_1_1_FULL_STATEMENT |
| src/ns_local_iface.ml and src/ns_thm31_heat_statement.ml | Theorem 3.1: NS_THEOREM_3_1_STATEMENT and NS_THEOREM_3_1_HEAT_STATEMENT |

### 2.2 The dependency cone

HOL computed, for each statement constant, the recursive closure of the non-library constants occurring in its
definition. The counts include the statement constant itself.

| statement | project definitions in its cone | where they are | library constants used |
|---|---|---|---|
| NS_BREAKDOWN_R3_STATEMENT (C) | 11 | src/ns_statement.ml | 47 |
| NS_BREAKDOWN_PERIODIC_STATEMENT (D) | 9 | src/ns_statement.ml | 43 |
| NS_THEOREM_1_1_STATEMENT | 9 | src/ns_spacetime.ml; smooth_map_on, continuously_differentiable, partial_derivative from src/ns_smooth.ml | 48 |
| NS_THEOREM_3_1_STATEMENT | 17 | src/ns_local_iface.ml; the space-time operators of src/ns_spacetime.ml; smooth_map_on, continuously_differentiable, partial_derivative and iterated_partial from src/ns_smooth.ml | 58 |

The cone of (C) consists of ns_has_partial, ns_partial, ns_iter_partial, ns_smooth, ns_smooth_field, ns_equations,
ns_initial_field, ns_initial_decay, ns_force_decay, ns_bounded_energy and the statement itself; (D) replaces the two
decay notions and the energy by ns_force_decay_periodic. By inspection of the definitions,
NS_THEOREM_1_1_FULL_STATEMENT adds to the cone of NS_THEOREM_1_1_STATEMENT only the (C) solution notions and
`ns_curry`, and NS_THEOREM_3_1_HEAT_STATEMENT adds no project constant to the cone of NS_THEOREM_3_1_STATEMENT (its
extra clause is real arithmetic on Hd). Everything else in the statements is the standard HOL Light library:
derivatives, continuity, integrals, sums and real arithmetic.

### 2.3 Sanity theorems

audit/ns_statement_sanity.ml proves 24 theorems that test the statement definitions on examples. All 24 have no
hypotheses and use only the three standard axioms.

| kind | theorems | what it rules out |
|---|---|---|
| non-empty solution classes | NS_SANITY_ZERO_SOLVES_R3, NS_SANITY_ZERO_SOLVES_PERIODIC, NS_SANITY_FULL_NOT_VACUOUS | a solution class that is empty for a definitional reason, which would make (C), (D) or the "Consequently" clause trivially true |
| non-trivial members | NS_SANITY_TAYLOR_GREEN (the Taylor-Green vortex is a smooth, periodic solution with zero force at every ν); NS_SANITY_FORCED_R3, NS_SANITY_FORCED_R3_CLASS (non-zero decaying data and force with a bounded-energy solution in the (C) class) | wrong signs or factors in any term of the equations; data and solution classes that cannot coexist for non-zero data |
| sign and equation tests | NS_SANITY_TG_WRONG_PRESSURE, NS_SANITY_TG_ANTIVISCOUS, NS_SANITY_EQUATIONS_TEETH | a wrong sign of the pressure gradient or of the viscous term; an equation predicate that accepts a non-solution |
| energy tests | NS_SANITY_ENERGY_TEETH (a constant field), NS_SANITY_ENERGY_MORE (t times a Gaussian; equivalence with the Lebesgue form) | a missing integrability conjunct, so that a choice value could satisfy the bound; a bound that is not uniform in t; a gauge-integral reading that differs from Lebesgue's |
| decay tests | NS_SANITY_DECAY_TEETH, NS_SANITY_DECAY_MORE (including a positive control) | "for some K" in place of "for all K"; decay required of the function but not of its derivatives; t missing from the weight of (5) or (9) |
| smoothness tests | NS_SANITY_SMOOTH_TEETH (abs(x_1) and √t fail, t passes), NS_SANITY_SMOOTH_MORE (t√t and √t e_1 fail), NS_SANITY_STEP_SMOOTH, NS_SANITY_NEGATIVE_TIMES_IRRELEVANT | missing existence clauses; no one-sided derivative required at t = 0; only finitely many orders; dependence on values at t < 0 |
| index conventions | NS_SANITY_INDICES, NS_SANITY_INDEX_BRIDGE | wrong roles of the indices (0 is time, 1-3 are space); index errors in the divergence; a mismatch between the classical convention (time 0) and the space-time one (time 4) |
| the erratum | NS_SANITY_ERRATUM_BITES | a pressure clause without force: u = t e_1, p = -x_1 meets every (D) solution clause except periodic pressure, so without it zero data and zero force would have a second, non-zero solution |
| meaning of Theorem 1.1 | NS_SANITY_BLOWUP_MEANING, NS_SANITY_FORCE_SUPPORT, NS_SANITY_FORCE_MUST_ACT | an unboundedness that is not blowup as t ↑ 1; a force outside C_c^∞(R^3 × (0,∞)); a candidate notion that can be met with zero force |
| normalization | NS_SANITY_PRESSURE_SHIFT | a hidden normalization of the pressure: adding c(t) preserves solutions |

### 2.4 An independent formalization of (C) and (D)

audit/clay_blind.ml (22 definitions, 294 lines, no `needs` line) was written by a separate AI agent that saw only
Fefferman's text and the HOL Light library, never this project's files. It defines CLAY_BLIND_C and CLAY_BLIND_D.
audit/ns_clay_equiv.ml, which loads only src/ns_statement.ml and audit/clay_blind.ml, proves

```
NS_CLAY_C_EQUIV_BLIND : |- NS_BREAKDOWN_R3_STATEMENT <=> CLAY_BLIND_C
NS_CLAY_D_EQUIV_BLIND : |- NS_BREAKDOWN_PERIODIC_STATEMENT <=> CLAY_BLIND_D
```

with the four implications also stated separately (NS_CLAY_C_IMPLIES_BLIND, NS_CLAY_C_FROM_BLIND,
NS_CLAY_D_IMPLIES_BLIND, NS_CLAY_D_FROM_BLIND). audit/ns_clay_blind_final.ml then gives CLAY_BLIND_C_PROVED :
|- CLAY_BLIND_C and CLAY_BLIND_D_PROVED : |- CLAY_BLIND_D from the headline theorems. The differences that the
equivalence proof bridges:

| difference | independent version | ours | bridge in audit/ns_clay_equiv.ml |
|---|---|---|---|
| partial derivatives | the same relation, arguments in another order | ns_has_partial | NS_CLAYEQ_HAS_PD, NS_CLAYEQ_PD, NS_CLAYEQ_ITLIST_PD |
| the half-space | `(:real^3) PCROSS {lift t \| &0 <= t}` | `{z \| &0 <= drop(sndcart z)}` | NS_CLAYEQ_HALFSPACE |
| u° smooth | C^∞ on R^3, two-sided partials | smoothness of the time-independent field | NS_CLAYEQ_STATIC_REP, NS_CLAYEQ_SMOOTH3_FWD, NS_CLAYEQ_SMOOTH3_BWD |
| (4), (5), (9) | Euclidean norm of the vector of derivatives | each component | NS_CLAYEQ_NORM3_LE and the decay lemmas |
| order in (5), (9) | ∂_x^α ∂_t^m literally: time derivatives applied first | every word of indices | NS_CLAYEQ_SCHWARZ_TIME (a one-sided mean-value argument at t = 0), NS_CLAYEQ_SORT_TIME_FIRST |
| (7) | `absolutely_integrable_on` (Lebesgue) | `integrable_on` (gauge) | NONNEGATIVE_ABSOLUTELY_INTEGRABLE |
| the equations | momentum and incompressibility as separate predicates | one predicate | NS_CLAYEQ_EQUATIONS |
| periodicity | other quantifier and equation order | | NS_CLAYEQ_PERIODIC_DATA, NS_CLAYEQ_PERIODIC_SOLUTION |

There is no genuine discrepancy. The closest one is that the two versions agree only modulo the symmetry of mixed
partials at t = 0, which holds because both demand classical smoothness up to the boundary. Time derivatives at
t < 0 are arbitrary in ours and never used by either (NS_CLAYEQ_PARTIAL_LOCAL). Agreement between our statements
and the Lean ones could not, by itself, exclude a mistake that both share; an equivalence with a version written
from Fefferman's text alone addresses exactly that.

### 2.5 Adversarial review and external audit

**Adversarial review.** A separate AI agent read only Fefferman's text, the paper's Theorem 1.1 (with the statements
of Lemma 10.5 and Corollary 10.6 for context) and the statement files, without the project's notes, and checked the
library definitions it relied on. Its verdict: no critical or major issue; (C), (D) and both forms of Theorem 1.1
are faithful. Every clause of (C) and (D), including the erratum, is present; no data clause is weaker than
intended and no solution clause is stronger; the solution classes are the standard ones and are not empty; and it
found no loophole from rough data, an empty class, a missing quantifier or a Hilbert-choice junk value. Its two
minor points:
- NS_THEOREM_1_1_STATEMENT is only the first part of Theorem 1.1; the full theorem is NS_THEOREM_1_1_FULL, which is
  how this report uses the names.
- The helper predicates (ns_equations, the decay predicates and the divergence clause of ns_initial_field) read
  derivatives through Hilbert choice. This is harmless in the statements, each of which pairs them with the
  matching smoothness predicate, but anyone reusing them must keep that pairing.

The review also noted that it could not inspect the parser and overloading state of the sessions in which the
development was built. The HOLTrace replay (6.3) settles this: the statement files, parsed in a fresh standard
session, define constants that the kernel matched against the trace.

**External audit.** An external statement audit, carried out by a different AI model, agreed with the
clause-by-clause reading of (C), (D) and Theorem 1.1 in both forms, and found no loophole in derivatives,
integrals, empty domains or quantifiers. It corroborated that a pressure linear in x acts as a uniform
acceleration, not as a harmless gauge (as NS_SANITY_ERRATUM_BITES shows), and that unboundedness gives the limsup
statement of the paper rather than a full limit. For Theorem 3.1 it pointed out that the exterior profile is pinned
down only through the radial heat equation, which is a clause of NS_THEOREM_3_1_HEAT_STATEMENT; this does not
affect Theorem 1.1, (C) or (D), whose statements do not mention the profile. On the Lean side it confirmed that the
Lean development constructs all of its stage inputs, and that it proves an unconditional Theorem 3.1, with the
heat equation, in its paper-results part (Section 3.3).

## 3. Architecture

### 3.1 The paper's chain

- Theorem 4.6 (p. 32): the leading profiles; Section 4 with Appendices A, B and C.
- Proposition 5.5 (p. 60): the realized base field; Section 5.
- Sections 6-9: labels and rectangles (6), pulses and covariance (7), mean momentum (8) and the correction cycle
  (9), ending in Proposition 9.9 (p. 114), which proves Theorem 3.1 (p. 15) at viscosity one.
- Section 10 (pp. 116-126):
  - Theorem 3.1 gives Theorem 1.1 via Proposition 10.1 (cutoffs), Lemma 10.2 (derivative limits at t = 1),
    Lemma 10.3 (force extension), Lemma 10.4 (energy) and the viscosity scaling (10.22)-(10.23);
  - Theorem 1.1 gives (D) via Corollary 10.6 (unit cube, periodization, periodic uniqueness);
  - Theorem 1.1 with Lemma 10.5 (comparison with unrestricted pressure, p. 121) gives (C) and the "Consequently"
    sentence.

### 3.2 The HOL chain

Each layer's statement is a HOL definition, the layers are connected by proved implications between these
definitions, and the top theorems follow from the bottom one, NS_BP46_THEOREM_4_6X, by modus ponens.

| layer | statement (definition) | headline theorem | files |
|---|---|---|---|
| Theorem 4.6 with Appendices A-C | NS_THEOREM_4_6X_STATEMENT (src/ns_iface46x.ml): Theorem 4.6 plus U(0,0) ≠ 0, the terminal collar (A.12), a uniform analytic collar and the explicit flat weight (6.23) (Section 5) | NS_BP46_THEOREM_4_6X : `|- NS_THEOREM_4_6X_STATEMENT` (src/ns_t46_asm.ml) | 40 ns_t46_* |
| Proposition 5.5 | NS_PROPOSITION_5_5_STATEMENT (src/ns_base_iface.ml) | NS_P55_BASE_FIELD: the realized base field with its exterior gauge, for the Theorem 4.6 data (src/ns_p55_asm.ml) | 8 ns_p55_* |
| Sections 6-9 | the setup ns69_fixed (Theorem 4.6 profiles, Proposition 5.5 base field, flat weight) and ns_base_ext_gauge; Definitions 6.4, 6.5 and 9.4 as ns_mcls, ns_scls, ns_wcls and ns_cstate (src/ns_sec69_base.ml) | NS_SEC69_THEOREM_3_1 : `|- (?c. ns69_fixed c /\ ns_base_ext_gauge c) ==> NS_THEOREM_3_1_STATEMENT` (src/ns_sec69_asm.ml) | 67 ns_pf_*, 2 ns_sec69_* |
| Theorem 3.1 | NS_THEOREM_3_1_STATEMENT (src/ns_local_iface.ml); NS_THEOREM_3_1_HEAT_STATEMENT (src/ns_thm31_heat_statement.ml) | NS_THEOREM_3_1_FROM_THEOREM_4_6X (src/ns_endgame_final.ml), through NS_FIXED_FROM_THEOREM_4_6X; NS_T31H_FROM_THEOREM_4_6X (src/ns_thm31_heat.ml) | |
| Lemma 10.5 | NS_R3_COMPARISON_STATEMENT (src/ns_r3_iface.ml) | NS_R3_COMPARISON (src/nsr_closure.ml) | 12 nsr_* |
| Section 10 | NS_THEOREM_1_1_STATEMENT and the Clay statements | NS_THEOREM_1_1_FROM_THEOREM_3_1 (src/ns_endgame_thm11.ml); NS_PERIODIC_BREAKDOWN_FROM_THEOREM_3_1 (src/ns_endgame_m3.ml); NS_R3_BREAKDOWN_FROM_THEOREM_3_1 : `|- NS_THEOREM_3_1_STATEMENT /\ NS_R3_COMPARISON_STATEMENT ==> NS_BREAKDOWN_R3_STATEMENT` (src/ns_endgame_c.ml); NS_THEOREM_1_1_FULL_FROM_PARTS (src/ns_thm11_full_impl.ml) | |
| top | | NS_BREAKDOWN_PERIODIC, NS_BREAKDOWN_R3, NS_THEOREM_1_1, NS_THEOREM_3_1 (src/ns_grand_final.ml); NS_THEOREM_1_1_FULL (src/ns_thm11_full.ml); NS_THEOREM_3_1_HEAT (src/ns_thm31_heat.ml) | |

The remaining files (statements, calculus, the Section 4 lemmas and Section 10) are listed with their sizes in
Section 7.

### 3.3 The Lean chain

- (C): NavierStokes.Comparator.navier_stokes_breakdown_R3 (ComparatorSolution.lean:16-21) comes from
  ComparatorBridge.navier_stokes_breakdown_R3 (ComparatorR3Theorem.lean:38), which takes the witnesses u0 = 0 and the
  Theorem 1.1 force (R3/ComparatorBridge.lean:85) from NavierStokesR3.theorem_1_1 (R3/Theorem.lean:46). That rests on
  theorem_1_1_with_initial_rest (R3/Theorem.lean:26), the viscosity scaling (R3/ViscosityScaling.lean:172), the
  breakdown argument CandidateProperties.no_global_solution_one (R3/CandidateBreakdown.lean:43) and Lemma 10.5
  (R3/WholeSpaceUniqueness.lean:30 and :104).
- The construction: ActualCandidate.selected_candidate_one_with_initial_rest (R3/ActualCandidate.lean:143) uses
  ActualCandidateAssembly.selected_witness (ActualCandidateAssembly.lean:1177), whose finite-stage estimates
  (:1090) come from the iterated correction cycle (CorrectionStep.lean:6952) on a fixed profile chosen in
  FinalSlowBase.lean:627 (Theorem 4.6 and Appendices A-C).
- (D): ComparatorBridge.navier_stokes_breakdown_periodic (ComparatorTheorem.lean:47) comes from
  PeriodicPaper.periodic_corollary (PeriodicPaperTheorem.lean:155, Corollary 10.6), which compresses the candidate
  into the unit cube (PeriodicPaperScalingSupport.lean:82), periodizes it, and uses classical periodic uniqueness
  (PeriodicUniqueness.lean:643).
- The Lean comparator path does not go through the printed Theorem 3.1. It sums finite-stage estimates and uses axial
  blowup at the origin (FinalSlowBase.axis_tendsto, FinalSlowBase.lean:372). The unconditional Theorem 3.1,
  LocalPaper.local_theorem (LocalPaperTheorem.lean:179), and its heat equation are in the closure of
  NavierStokes.PaperResults, outside the comparator closure.
- Lemma 10.5 avoids Calderón-Zygmund theory: Riesz transforms act only on Schwartz tests, with a Hölder
  L^(6/5) × L^6 bound for the local term, which changes the exponents of the pressure-flux envelope.

### 3.4 Route differences, HOL against the paper

- **Lemma 10.5**: a real-variable proof with no Fourier transform: an L^2 bound by integration by parts in place of
  Plancherel; Loomis-Whitney and the Sobolev inequality ‖f‖_6 ≤ 4 ‖∇f‖_2; regularized Newtonian kernels; a
  mean-value Liouville argument for the pressure identity at every time. The HOL lemma holds at every viscosity
  ν > 0 and every t in [0,T]; the paper states it at viscosity one and works almost everywhere in t, citing L^p
  bounds for Riesz transforms. The cutoff scheme χ_R = φ_R^8 is the paper's.
- **Theorem 4.6**: the paper proves it twice (Section 4.6, and Appendix C through Propositions C.2 and C.3); HOL
  follows the Appendix C route.
- **Proposition B.2**: an ε-power series replaces the contraction mapping of Lemma B.1; realness holds order by
  order.
- **Propositions B.3-B.6**: a reparametrization ψ(X) = X exp(-E a) of the natural profile, with blend, barrier and
  axial-power devices, in place of the reduced reference shear. The analytic collar comes from an inductive class of
  maps holomorphic in η, which avoids Cauchy estimates and Faà di Bruno.
- **Lemmas 5.1-5.2**: the inner hierarchy is built uncut and cut afterwards (as in the Lean), and two-sided
  smoothness at X = 0 comes from a time-extension lemma (src/ns_time_ext.ml) instead of parity or Whitney descent.
- **Lemma 6.2**: no density argument; the matrix J_g is factored into shears and scalings, after which Fubini and
  the one-dimensional periodic substitution apply, and the deck count is an explicit 14-point fibre.
- **Proposition 7.5**: elementary bounds (the arctangent integral, 1/(1 + y)) in place of Gaussian integrals for
  (7.28), and an explicit Cramer formula with one weighted-inverse rule in place of matrix-inverse calculus.
- **Section 9**: Proposition 9.3, a statement about arbitrary sequences of operations, is replaced by the explicit
  invariant of Definition 9.4 (ns_cstate) with one preservation lemma per operation, as in the Lean; the band charts
  carry a chart-local descent condition, stronger than the paper's common-torus bookkeeping.
- **Lemma 8.6**: the torus inverse loses 4 derivatives, as in the paper (the Lean loses 5).
- **Lemma 10.4**: HOL proves the uniform energy bound that Theorem 1.1 needs, not the dissipation bound (10.13).
- Many intermediate bounds are proved in stronger forms than needed.

## 4. Per-result overview

The full table is doc/results.tsv. It has one row for each numbered result of the paper (theorems, propositions,
lemmas, corollaries, definitions, one remark and two results stated in the text of Section 10.4: growth along the
ray and the viscosity scaling) plus one row each for (C) and (D): 84 rows. The HOL status counts:

| part of the paper | rows | proved | defined | not stated separately |
|---|---|---|---|---|
| Section 1 (Theorem 1.1) | 1 | 1 | | |
| Section 3 (Theorem 3.1, Definitions 3.2-3.3) | 3 | 1 | | 2 |
| Section 4 | 11 | 11 | | |
| Section 5 | 5 | 5 | | |
| Section 6 | 6 | 4 | 2 | |
| Section 7 | 8 | 8 | | |
| Section 8 | 8 | 8 | | |
| Section 9 | 9 | 7 | 1 | 1 |
| Section 10 | 8 | 8 | | |
| Appendix A | 10 | 9 | | 1 |
| Appendix B | 10 | 9 | | 1 |
| Appendix C | 3 | 3 | | |
| Clay (C) and (D) | 2 | 2 | | |
| **total** | **84** | **76** | **3** | **5** |

By kind: 3 theorems, 26 propositions, 38 lemmas, 7 corollaries, 5 definitions, 1 remark, 2 section-level results
and the 2 Clay statements. The three defined rows are Definitions 6.4, 6.5 and 9.4. Of the five rows not stated
separately, Definitions 3.2 and 3.3 are notational and built into the statements, and Proposition 9.3,
Corollary A.3 and Lemma B.1 are absorbed into other results (the invariant ns_cstate, the five-moment repairs, and
the power series of Proposition B.2).

In most rows the HOL theorem is the printed statement in HOL form. Where it differs, it is stronger (Theorem 1.1,
with the rest interval and the force support; Lemma 10.5, at every viscosity and every time), it makes explicit
hypotheses that the paper leaves implicit (parameter ranges, domains, uniformity in parameters, or a first band
large enough: Lemma 5.2, Lemma 6.1, Proposition 6.6, Lemma 8.6), or it is a weaker form that suffices for its use
(Lemma 10.4; Lemma A.2, without its uniqueness clause).

On the Lean side, 70 rows lie on the Lean comparator path, 10 follow a different route there (among them Theorems
3.1 and 4.6, Proposition 9.9 and Lemma 10.5), 2 are proved only in the Lean paper-results part (Proposition B.3 and
Lemma B.7), and 2 (Definitions 3.2 and 3.3) have no separate counterpart.

## 5. The paper

doc/PAPER_NOTES.md has the details: 35 notes on the paper and the Clay text (P1-P35) and 9 on the Lean
(L1-L9). The main conclusions:

**No mathematical error was found.** Three apparent errors, in the proof of Lemma 10.5 (pp. 122-123), were artifacts
of the text extraction, which writes superscripts before subscripts: on the PDF the cutoff scheme χ_R = φ_R^8,
B_R = ‖φ_R^4 w‖_6 is consistent. Other suspected typos, in (A.19) (p. 133), (A.54) (p. 142), (6.2) (p. 63), the
proof of Proposition 7.5 (p. 83) and the statement of Lemma 5.1 (p. 47), were likewise extraction artifacts; the
PDF is correct.

**Gaps.** A gap is a fact used later but not stated, or a step asserted without argument. There are 16 in the paper
and 1 in the Clay text. The HOL development closes each of them, by a stronger statement proved from the paper's
own construction, by a proof of the missing step, or by a route that avoids the step. None affects the main
results.

| note | location | gap |
|---|---|---|
| P1 | Theorem 4.6(iv), p. 33 | an abstract flat weight is stated; Sections 6-9 use the explicit weight (6.23) (p. 69) that the proof constructs |
| P2 | Theorem 4.6, pp. 32-33 | Section 5 also uses the terminal collar (A.12) and an analytic collar uniform in X, which are not stated |
| P3 | Lemma 4.8(iii), p. 35 | the cone on the transition into the constant-slope interval is asserted, not argued |
| P4 | Lemma 5.1, Step 3, pp. 47-49 | the descent of even smooth functions is only sketched; Lemmas 5.1 and 5.2 form one joint induction |
| P5 | Lemma 5.2, Steps 4-5, pp. 53-54 | a coefficient extraction, a domination argument and a supremum estimate are left out |
| P6 | after Lemma 5.4, p. 59 | the bound on the cylindrical coefficients by a negative power of q is asserted |
| P7 | Proposition 5.5, p. 60 | the base potential, its cutoff schedule and its exterior gauge A = 0, used for Theorem 3.1(iii) and in Section 10.1, are not stated |
| P8 | Proposition 9.9, Step 1, pp. 114-115 | bounds on the base for all q → 0 are used; Proposition 5.5 gives them on a fixed rectangle only |
| P9 | Lemma 6.2, Step 1, p. 67 | Haar compatibility is checked on Fourier characters only; the density step is not stated |
| P10 | Sections 8.6-8.7 and Proposition 9.6, Steps 2-3, pp. 98-110 | the compatibility of the band charts, and the gluing of fields defined band by band, are argued only in outline |
| P11 | Proposition 9.5, pp. 106-107 | the residual decomposition of Definition 9.4 is needed also for the residual of the base on the axis; it holds by axisymmetry, which is not said |
| P12 | Lemma A.2, p. 127 | smoothness at the edges η = ±1 of the closed interval is not discussed |
| P13 | Proposition A.4, pp. 133-135 | the bound on N_s hides an exact cancellation |
| P14 | Proposition A.4, p. 136 | the pressure bound on the pulse is asserted without derivation |
| P15 | Proposition A.4, (A.31), p. 136 | a lower bound is drawn from a positive source without a starting value, and S_η(∞) = 0 is not explained |
| P16 | Proposition A.10, p. 142 | the proof also needs smallness conditions from Propositions A.4 and A.7 that are not listed |
| P34 | Clay text, alternative (D) | without the periodic pressure of the errata, the pressure could grow linearly in x; the errata close this (Section 1.5) |

**Imprecisions** (P17-P32) do no harm. The one that bears on the statements is P17: Theorem 1.1 (p. 1) does not
state the initial rest period that the proof of Corollary 10.6 uses (p. 125). It comes from (10.2) of
Proposition 10.1 (p. 117), and the HOL Theorem 1.1 includes it (Section 1.7). Others include the displayed
smallness condition on h in Lemma 4.8, which is necessary but not sufficient (P22); the statement in the proof of
Proposition 9.5 that the squared partition functions sum to one, which holds only from the third band on (P29);
and results that are stated or proved twice (P20). The paper has no typos beyond the extraction artifacts above.

**Cross-reference errors.** In the proof of Proposition 9.6, Step 3 (p. 110), the last term is called "the flat
axial reconstruction remainder from Lemma 8.6". It comes from Lemma 8.2, (8.7)-(8.8) (p. 90): Δγ - γ_d = -A_1 γ_d,
which is flat because the Y-mean of γ_d is zero (P33). In the Clay errata, the equation numbers are two below those
of the text (P35; Section 1.2).

## 6. Trust and checking

### 6.1 The trust base

- HOL Light's kernel and its three standard axioms, ETA_AX, SELECT_AX and INFINITY_AX (HOL Light commit 924faf0c of
  2026-06-09, OCaml 4.14.1 with camlp5).
- The statement files of Section 2.1, read by a human.

The tactics, the libraries built here and all other files do not have to be trusted, since every theorem passes
through the kernel. The kernel replay of 6.3 also removes the development's own OCaml code from the trust base for
the six headline theorems: the replay session ran only the HOL Light library, HOLTrace and the statement files.

### 6.2 Validation

The README's check loads the development into a fresh HOL Light session. For each headline theorem it prints the
theorem, the number of its hypotheses and whether its conclusion is exactly its statement constant; then it prints
the list of axioms. Every hypothesis count is 0, every conclusion matches, and the axioms are exactly ETA_AX,
SELECT_AX and INFINITY_AX. In HOL Light, admitting a goal without proof goes through the creation of a new axiom, so
the printed list is itself a check that nothing was assumed. A scan of every loaded file for unproved-theorem
constructs is a second, syntactic check, and it found none. The audit files are checked the same way, by
audit/check.ml.

### 6.3 HOLTrace

HOLTrace (D. J. Bernstein; version 20250714) records every kernel inference of a HOL Light session in a trace file,
which can then be checked independently of the session that produced it.

1. **The trace.** One HOL Light session with HOLTrace installed in its hash-consing variant, which speeds up
   tracing by changing the kernel to precompute hashes, loaded the HOL Light core, the Multivariate library up to
   cauchy.ml, Multivariate/lpspaces.ml, 100/green.ml and the whole development (make.ml), with no errors and with the
   three standard axioms only (13.5 h, peak about 89 GiB). The trace, as written by holtrace-save and not pruned, has
   4,580,627,145 bytes (4.58 GB): 163,816,060 inferences, 400,657 types, 269,940,235 terms, 25 type definitions and
   33,855 named theorems, among them the six headline theorems. Pruned by holtrace-prune to what the named theorems
   need, it has 71,250,373 inferences (2.23 GB); each headline theorem alone needs between 50.1 and 51.7 million
   (holtrace/README.md).
2. **holtrace-verify**, HOLTrace's C checker, accepted the trace: "verified 4580627145 bytes, 598006868 lines, 400657
   types, 269940235 terms, 163816060 infs, 163816060 thms, 25 typedefs", in about 90 s and 32 GiB. It is an
   independent implementation of the inference rules; HOLTrace's documentation notes that it has had far less review
   than HOL Light's kernel and does not check whether a name refers to several theorems. It is a second opinion; the
   kernel replay is the main check.
3. **The kernel replay.** The replay ran in a second copy of HOL Light with HOLTrace's plain install, whose kernel
   files are those of HOL Light itself; HOLTrace only adds its file holtrace.ml. A fresh session first loaded the
   library and the readable statement files src/ns_statement.ml, src/ns_smooth.ml, src/ns_spacetime.ml,
   src/ns_local_iface.ml, src/ns_thm11_full_statement.ml and src/ns_thm31_heat_statement.ml.
   holtrace_restore_allownew then replayed all 163,816,060 inferences through HOL Light's kernel (6.1 h, peak about
   47 GiB). The same replay in the hash-consing copy gave identical results (6.9 h, 57 GiB).
   - Definitions: for each constant definition in the trace whose name already existed in the session, the kernel
     checked (by EQ_MP against the session's definition) that the two definitions are alpha-equivalent. 881 constants
     matched in this way: 840 library constants and the 41 project constants of the statement files, which include
     the six statement constants NS_BREAKDOWN_R3_STATEMENT, NS_BREAKDOWN_PERIODIC_STATEMENT,
     NS_THEOREM_1_1_STATEMENT, NS_THEOREM_1_1_FULL_STATEMENT, NS_THEOREM_3_1_STATEMENT and
     NS_THEOREM_3_1_HEAT_STATEMENT and every project constant they depend on. 1,471 constants were created. The 3 axioms and 25 type definitions of the trace all matched the
     session's; none was created, and the session ended with the three standard axioms.
   - Theorems: the restored NS_BREAKDOWN_PERIODIC, NS_BREAKDOWN_R3, NS_THEOREM_1_1, NS_THEOREM_1_1_FULL,
     NS_THEOREM_3_1 and NS_THEOREM_3_1_HEAT have no hypotheses, and each conclusion is the statement constant of the
     session, i.e. the constant defined by the readable file.
   - Names: of the 2,980 names in the session's theorem database, 2,973 refer to the same theorem in the trace and
     none is absent. The other 7, dist, REAL_ABS_SIGN, DIST_TRIANGLE_LE, DIST_TRIANGLE, DIST_SYM, DIST_REFL and
     DIST_EQ_0, are names that HOL Light's own library binds twice (in realax.ml or real.ml, and later in
     Multivariate/vectors.ml or Library/permutations.ml), so the final binding in the traced session differs from the
     database entry. None of the development's files rebinds them.

So the whole development, library included, was re-derived from the trace by HOL Light's unchanged kernel in a
fresh session, and the six headline theorems are theorems about constants whose definitions the kernel matched
against the human-readable statement files. The audit files load on top of the development and are covered by the
validation of 6.2, not by the trace.

### 6.4 The Lean side

The Lean trust base is Lean's kernel (v4.34.0-rc2), Mathlib and the axioms propext, Quot.sound and Classical.choice.
The comparator checks the solution's two statements against the reference statements, permits only those axioms and
enables the independent nanoda checker (ComparatorChallenges/NavierStokes.json). A keyword scan of NavierStokes/
found no `sorry`, `admit`, axiom declaration, `native_decide`, `implemented_by` or `unsafe`.

## 7. Sizes and timings

**HOL, by layer.** The development consists of the 173 files of src/, all loaded by make.ml. Theorems are counted
as `let NAME = prove` bindings. Load times are CPU times in one fresh HOL Light session (OCaml bytecode
toplevel); doc/timing.tsv gives them file by file.

| layer | files | lines | theorems | load time |
|---|---|---|---|---|
| Theorem 4.6 with Appendices A-C (ns_t46_*) | 40 | 112,789 | 3,159 | 27.7 min |
| Proposition 5.5 (ns_p55_*) | 8 | 36,753 | 1,266 | 4.1 min |
| Sections 6-9 (ns_pf_*, ns_sec69_*) | 70 | 155,052 | 5,043 | 27.4 min |
| Lemma 10.5 (nsr_*) | 12 | 19,232 | 703 | 1.2 min |
| statements, calculus, Section 4 lemmas, Section 10, top files | 43 | 27,665 | 1,169 | 4.1 min |
| **total** | **173** | **351,491** | **11,340** | **64.5 min** |

The slowest files are src/ns_t46_p410b.ml (5.5 min), src/ns_pf_phase_l71.ml (4.4 min), src/ns_t46_l49h.ml
(4.4 min), src/ns_t46_p410c.ml (4.1 min) and src/ns_t46_asm.ml (2.6 min).

**Fresh session, end to end.**

| step | time |
|---|---|
| HOL Light core (hol.ml) | 46 s |
| Multivariate up to cauchy.ml | 25.9 min |
| Multivariate/lpspaces.ml | 3 s |
| 100/green.ml | 8 s |
| prerequisites, total | 26.9 min |
| the development | 64.5 min |
| Multivariate/cross.ml, which the development loads | 3 s |
| total | 91.4 min |

Peak memory is about 7.4 GiB. The HOLTrace steps need much more: tracing took 13.5 h with a peak of about 89 GiB,
holtrace-verify about 90 s and 32 GiB, and the kernel replay 6.1 h with a peak of about 47 GiB.

**The audit files**: audit/ns_statement_sanity.ml 2,746 lines; audit/clay_blind.ml 294 lines (22 definitions);
audit/ns_clay_equiv.ml 1,048 lines (67 theorems); audit/ns_clay_blind_final.ml 25 lines.

**The paper** has 166 pages: Sections 1-10 on pp. 1-125, Appendices A, B and C on pp. 126, 144 and 157 onwards, and
the references on p. 165.

**Lean** (from the import lines; nothing was built):

| part | files | lines |
|---|---|---|
| NavierStokes/ | 816 | 429,279 |
| the import closure of NavierStokes.ComparatorSolution, i.e. (C) and (D) | 609 | 382,514 |
| in the closure of NavierStokes.PaperResults only | 143 | 22,004 |
| imported by neither | 64 | 24,761 |

Lemma 10.5 alone is 64 files of NavierStokes/R3/ (11,770 lines) plus 3 top-level files (1,212 lines), against about
2.5 pages of the paper. Overall, the HOL development has about 351K lines for 166 pages, and the Lean (C)+(D) closure
about 383K lines.

## 8. How to reproduce

The README explains how to load the development and the audit files and how to run the check of 6.2.
holtrace/README.md explains the HOLTrace re-check: producing the trace, running holtrace-verify, and replaying the
trace through the kernel.
