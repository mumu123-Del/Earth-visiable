# Statement audit

A formal proof is only as good as its statement. The files here test whether the statements in `src/` mean what
they should. They build on the main development; load them with `loadt "audit/make.ml";;`, or with
`loadt "audit/check.ml";;` to also print the results. Both are run from the repository root.

## `clay_blind.ml`, `ns_clay_equiv.ml`, `ns_clay_blind_final.ml`: an independent formalization

`clay_blind.ml` formalizes the Clay alternatives (C) and (D) as `CLAY_BLIND_C` and `CLAY_BLIND_D`. It was written
from C. Fefferman's official problem description (with its errata) alone, without access to `src/`. It uses its
own definitions throughout: partial derivatives, smoothness on R^3 x [0,oo), the decay conditions, Lebesgue
integrability for the energy, and periodicity.

`ns_clay_equiv.ml` proves that the two formalizations are logically equivalent:

    NS_CLAY_C_EQUIV_BLIND : |- NS_BREAKDOWN_R3_STATEMENT <=> CLAY_BLIND_C
    NS_CLAY_D_EQUIV_BLIND : |- NS_BREAKDOWN_PERIODIC_STATEMENT <=> CLAY_BLIND_D

The differences that had to be bridged:
- the decay conditions: ours bound every component of every derivative of every order; the blind ones bound the
  norm, with time derivatives taken first;
- smoothness of the initial datum on R^3, against smoothness of a time-independent field;
- the energy: Lebesgue against gauge integrability;
- grouping and argument order.

The one step with mathematical content is the symmetry of mixed partial derivatives in time and space at the
boundary t = 0 (`NS_CLAYEQ_SCHWARZ_TIME`, proved by a one-sided mean value argument). It holds because both
formalizations demand classical smoothness up to t = 0.

`ns_clay_blind_final.ml` then proves the independent statements outright:

    CLAY_BLIND_C_PROVED : |- CLAY_BLIND_C
    CLAY_BLIND_D_PROVED : |- CLAY_BLIND_D

## `ns_statement_sanity.ml`: 24 sanity theorems

Each theorem tests the statement definitions on examples, and would catch a typical formalization error: a
vacuous or contradictory clause, a missing quantifier, a sign error, or a wrong index. All are proved without
hypotheses.

- **The solution classes are not empty, and not too small.**
  - `NS_SANITY_ZERO_SOLVES_R3` and `NS_SANITY_ZERO_SOLVES_PERIODIC`: the zero solution.
  - `NS_SANITY_FULL_NOT_VACUOUS`: the clause excluding global solutions in Theorem 1.1 is not vacuous.
  - `NS_SANITY_FORCED_R3` and `NS_SANITY_FORCED_R3_CLASS`: a smooth, rapidly decaying, divergence-free datum
    (the curl of a Gaussian) with a non-zero force, whose solution meets every condition of the (C) solution class.
- **The equations have the right signs and factors.**
  - `NS_SANITY_TAYLOR_GREEN`: the Taylor-Green vortex is an exact smooth periodic solution.
  - `NS_SANITY_TG_WRONG_PRESSURE` and `NS_SANITY_TG_ANTIVISCOUS`: with the pressure sign or the viscosity reversed,
    it is not.
  - `NS_SANITY_EQUATIONS_TEETH`: a non-solution is rejected.
  - `NS_SANITY_PRESSURE_SHIFT`: adding a function of time to the pressure preserves solutions, so the pressure has
    no hidden normalization.
- **Each condition rejects what it should.**
  - `NS_SANITY_ENERGY_TEETH` and `NS_SANITY_ENERGY_MORE`: constant fields and growing energies fail the energy
    bound. The energy clause is also equivalent to its Lebesgue version.
  - `NS_SANITY_DECAY_TEETH` and `NS_SANITY_DECAY_MORE`: non-decaying, polynomially decaying, and time-independent
    data fail the decay conditions.
  - `NS_SANITY_SMOOTH_TEETH` and `NS_SANITY_SMOOTH_MORE`: |x1|, sqrt t and t sqrt t are rejected (smoothness to all
    orders, one-sided at t = 0), and t is accepted.
- **The periodic pressure of the Clay errata matters.**
  - `NS_SANITY_ERRATUM_BITES`: u = t e1 with pressure -x1 solves the equations from zero data with periodic
    velocity, but the pressure is not periodic. Without the errata's clause, zero data would have a second,
    non-zero solution.
- **Theorem 1.1 means what it says.**
  - `NS_SANITY_BLOWUP_MEANING`: the unboundedness clause is blowup as t tends to 1.
  - `NS_SANITY_FORCE_SUPPORT`: the force has compact support in t > 0.
  - `NS_SANITY_FORCE_MUST_ACT`: with zero force there is no blowup candidate.
- **Conventions.**
  - `NS_SANITY_NEGATIVE_TIMES_IRRELEVANT` and `NS_SANITY_STEP_SMOOTH`: values at t < 0 are never used, and the time
    derivative at t = 0 is one-sided.
  - `NS_SANITY_INDICES`: index 0 is time and indices 1-3 are space.
  - `NS_SANITY_INDEX_BRIDGE`: the two time-index conventions in `src/` agree.
