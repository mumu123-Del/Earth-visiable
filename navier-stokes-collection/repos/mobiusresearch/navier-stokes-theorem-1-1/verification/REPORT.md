# Verification of the full whole-space Navier–Stokes statement

This supplement connects Theorem 1.1 of OpenAI's *Finite Time Blowup for
Navier–Stokes* to a stronger formal verification target than the previously
checked nonexistence declarations. The new Lean proof derives
`NavierStokesR3.ProblemStatement.breakdownStatement` from the construction at
upstream commit `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`.

**Verification status:** Comparator matched the full reference statement and
accepted the solution through both nanoda and Lean’s default kernel, with only
`propext`, `Quot.sound` and `Classical.choice`. The run completed at
01:36:17 UTC on 10 September 2026. Both negative controls were rejected for the
expected reasons. Complete outputs and the derived assessment are included.

## What the new proof adds

The upstream repository already defines the full whole-space proposition in
`NavierStokes/R3/ProblemStatement.lean`. A definition of that proposition is not
a proof of it. The previously checked public declarations establish the
nonexistence alternatives; they do not expose all the properties of the
constructed solution in their conclusions.

The extension assembles those properties into one theorem:
`Theorem11Verification.theorem_1_1`. Its source is included in this package.
It uses the upstream singular construction and comparison theorem. It is
neither an independent construction nor a new mechanism for blowup.

| Theorem 1.1 requirement | Formal representation | Connection supplied here |
|---|---|---|
| Every positive viscosity | `breakdownStatement` quantifies over `ν > 0` | Spatial scaling with `a = sqrt ν` |
| Smooth velocity and pressure before time one | `CandidateProperties.velocity_smooth`, `pressure_smooth` | Retained from the constructed candidate and preserved by scaling |
| One compact spatial support for both fields at every presingular time | `support_compact`, `velocity_support`, `pressure_support` | The construction's support cylinder; its scaled image for other viscosities |
| Globally smooth force, compactly supported in strictly positive time and space | `force_smooth`, `CompactPositiveTimeSupport` | A smooth time cutoff applied to the globally smooth, spatially localized force |
| Zero initial velocity | `zero_initial_velocity` | Retained from time activation |
| Incompressibility and the forced equation | `divergence_free`, `navier_stokes` | Locality of derivatives and exact scaling identities |
| Uniformly bounded kinetic energy | `UniformFiniteEnergy` | The upstream PDE energy estimate, then the change-of-variables formula |
| Unbounded speed arbitrarily close to time one | `SpeedUnboundedAtOne` | Retained from the candidate and preserved by positive spatial scaling |
| No global smooth finite-energy solution for the same force and initial data | Negated `Nonempty (GlobalFiniteEnergySolution ν f)` | The upstream comparison theorem, compactness and the blowup contradiction; inverse scaling for general viscosity |

`UniformFiniteEnergy` explicitly requires square integrability at each time,
as well as a uniform bound on one half of the integral of squared speed. Thus
the formal integral's default value for a nonintegrable function cannot provide
a spurious energy bound. The blowup predicate quantifies over every positive
speed threshold and every positive time neighborhood of one. For continuous
spatial slices this is the corresponding unbounded-supremum statement. The
comparison with the paper's essential-supremum notation is a mathematical
interpretation of these definitions, not an automated comparison of prose.

The PDE is imposed at positive interior times in the formal definition. Zero
initial velocity is imposed separately. Smoothness up to initial time and the
initially vanishing force and fields supply the endpoint compatibility.

## The initial-time support issue

The weaker candidate interface only promises smoothness of the force on the
closed future half-space and an upper time cutoff. The underlying construction
retains the stronger fact that its force is globally smooth. Its activated
velocity and pressure vanish when `|t| ≤ 3/8`.

We multiply the spatially localized force by a smooth bump centered at `5/8`,
with inner radius `3/8` and outer radius `1/2`. The bump equals one on
`[1/4, 1]` and its support is contained in `[1/8, 9/8]`. Before `1/4`, the
velocity and pressure vanish locally, so their equation already forces the
original force to vanish. The modified force therefore agrees with the
original one throughout the interval on which the equation is required.
This proves compact support separated from time zero without assuming it.

The energy bound is then obtained from
`NavierStokesR3.CompactEnergy.uniform_finite_energy`. The global nonexistence
argument uses `candidate_global_agrees_before_one`: a hypothetical global
solution would agree with the candidate, but smoothness on a compact
space-time set gives a bound that contradicts the candidate's unbounded speed.

## The two viscosity rescalings

The paper uses, from a viscosity-one solution,

\[
u_\nu(x,t)=\sqrt\nu\,u(x/\sqrt\nu,t),\quad
p_\nu(x,t)=\nu p(x/\sqrt\nu,t),\quad
f_\nu(x,t)=\sqrt\nu\,f(x/\sqrt\nu,t).
\]

This keeps the singular time equal to one. The extension proves the spatial
derivative identities, preservation of support and smoothness, and preservation
of finite energy needed for this transformation. The squared spatial L² norm
is multiplied by `ν^(5/2)`.

The upstream adapter for the previously checked nonexistence declarations uses
the different, valid transformation

\[
\widetilde u_\nu(x,t)=\nu u(x,\nu t),\quad
\widetilde p_\nu(x,t)=\nu^2p(x,\nu t),\quad
\widetilde f_\nu(x,t)=\nu^2f(x,\nu t).
\]

Its singular time is `1/ν`. The transformations are compatible: apply the
usual fixed-viscosity parabolic scaling
`v(x,t) ↦ λ v(λx,λ²t)` to the latter with `λ = 1/sqrt ν`. Pressure and force
scale by `λ²` and `λ³`, respectively, giving the paper's formulas. The three
algebraic identities are also checked locally in
`supplementary/ScalingRelation.lean`; their output is retained separately. They
are not additional targets of the independent checker run.

Consequently, a claim that the singular time *must* tend to infinity as
viscosity tends to zero describes only the second parametrization. Neither
formula by itself produces an unforced positive-viscosity counterexample.
Changing viscosity to zero changes the differential equation to Euler.

The distinction between forced and unforced statements must also be stated
accurately: Fefferman's Clay problem description asks for a proof of **one** of
alternatives A–D and expressly permits forcing in C and D. An unforced result
is therefore not an additional mathematical requirement for establishing C or
D. Verification of formal statements and official recognition of a proposed
solution are separate matters.

## Verification boundary and controls

The reference module imports the upstream definition of the stronger
proposition, not the solution extension. Comparator must match this exact
statement, reject unpermitted axioms and obtain acceptance by both Lean's
default kernel and nanoda. The two controls retain the same declaration name:
one proves only the weaker candidate proposition, and one leaves the full
proposition unproved with a placeholder. Neither may be accepted.

The remote run uses a nonprivileged account and the documented systemd
address-family restriction. The new extension is compiled during that run.
Upstream dependency artifacts are reused from the earlier checked installation;
this is not a clean build of an operating system or an independently sourced
toolchain. The host, exporter, mathematical definitions and source-to-paper
interpretation remain parts of the verification boundary. Timestamps and
hashes record an order on the retained artifacts, not independent time
attestation. The local proof was developed before the remote input was frozen.

This supplement concerns the whole-space statement of Theorem 1.1. It does not
re-run the earlier periodic and Euler checks or add a formal proof of every
intermediate argument in the PDF. The original publication package is retained
unchanged, with its original scope and hashes.

## Sources

- [OpenAI, *Finite Time Blowup for Navier–Stokes*, Theorem 1.1 and §10](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  PDF SHA-256: `0e779481c4da40bd28d1e642e1d8ca57447d129610df28dfa5a11e9af8ae228f`.
- [Pinned formalization](https://github.com/openai/NavierStokesAndEuler/tree/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538).
- [Comparator's documented verification assumptions](https://github.com/leanprover/comparator/blob/19e111e2141cf333c7daff0f64c5f24acc91dd2e/README.md).
- [Fefferman's Clay problem statement, page 2](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
