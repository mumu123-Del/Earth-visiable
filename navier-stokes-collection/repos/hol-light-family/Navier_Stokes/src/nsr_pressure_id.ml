(* ========================================================================= *)
(* Unit nsr_pressure_id, for the comparison lemma on R^3 (paper Lemma        *)
(* 10.5): identification of the pressure pairing with the Riesz pairing at   *)
(* EVERY time t in [0,tmax], in the steps P2-P8 of the proof.                *)
(* Results: NSR_FUNDAMENTAL_LEMMA_1D, NSR_HARMONIC_FUNCTIONAL_ZERO,          *)
(* NSR_HARMONIC_STEP, NSR_RPAIR_CONTINUOUS, NSR_PRESSURE_IDENTIFICATION.    *)
(* Helper lemmas are prefixed NSR_PID_.                                     *)
(* Fragment f0: header and elementary facts about test functions.           *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;
needs "src/ns_smooth_elem.ml";;
needs "src/nsr_integrability.ml";;
needs "src/nsr_lp_tools.ml";;
needs "src/nsr_bridge.ml";;
needs "src/nsr_energy_w.ml";;
needs "src/nsr_kernels.ml";;
needs "src/nsr_riesz.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Support, continuity, boundedness of test functions and their partials.   *)
(* ------------------------------------------------------------------------- *)

let NSR_PID_TEST_CONT = prove
 (`!(f:real^3->real^N). nsr_test f ==> f continuous_on (:real^3)`,
  SIMP_TAC[nsr_test; SMOOTH_MAP_ON_CONTINUOUS_ON]);;

let NSR_PID_TEST_RADIUS = prove
 (`!(f:real^3->real^N). nsr_test f
       ==> ?r. &0 < r /\ !x. ~(f x = vec 0) ==> norm x <= r`,
  REWRITE_TAC[nsr_test; BOUNDED_POS; IN_ELIM_THM] THEN MESON_TAC[]);;

let NSR_PID_VANISH = prove
 (`!(f:real^3->real^N) r.
     (!x. ~(f x = vec 0) ==> norm x <= r)
     ==> !x j k. r < norm x
                 ==> f x = vec 0 /\ partial_derivative j f x = vec 0 /\
                     partial_derivative k (partial_derivative j f) x = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `r:real`] NSR_EW_VANISH_BALL) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[REAL_NOT_LE];
    MESON_TAC[]]);;

let NSR_PID_PARTIAL_RADIUS = prove
 (`!(f:real^3->real^N) r j.
     (!x. ~(f x = vec 0) ==> norm x <= r)
     ==> (!x. ~(partial_derivative j f x = vec 0) ==> norm x <= r) /\
         (!k x. ~(partial_derivative k (partial_derivative j f) x = vec 0)
                ==> norm x <= r)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NSR_PID_VANISH) THEN
  MESON_TAC[REAL_NOT_LE]);;

let NSR_PID_TEST_PARTIAL = prove
 (`!(f:real^3->real^N) j. nsr_test f ==> nsr_test (partial_derivative j f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_MESON_TAC[nsr_test; OPEN_UNIV];
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,r)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    MP_TAC(ISPECL [`f:real^3->real^N`; `r:real`; `j:num`]
                  NSR_PID_PARTIAL_RADIUS) THEN
    ASM_SIMP_TAC[]]);;

let NSR_PID_TEST_BOUNDED = prove
 (`!(f:real^3->real^N). nsr_test f ==> ?B. !x. norm(f x) <= B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `r:real`]
                NSR_LP_CONTINUOUS_SUPPORT_BOUND) THEN
  ASM_SIMP_TAC[NSR_PID_TEST_CONT] THEN MESON_TAC[]);;

(* A bound that exists for each index in 1..3 exists uniformly.             *)
let NSR_PID_FINITE3 = prove
 (`!(P:num->real->bool).
     (!i a b. P i a /\ a <= b ==> P i b) /\
     (!i. 1 <= i /\ i <= 3 ==> ?a. P i a)
     ==> ?b. !i. 1 <= i /\ i <= 3 ==> P i b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `3`) THEN
  REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_TAC `a3:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `a2:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `a1:real`) THEN
  EXISTS_TAC `max a1 (max a2 a3)` THEN
  SUBGOAL_THEN
   `(P:num->real->bool) 1 (max a1 (max a2 a3)) /\
    P 2 (max a1 (max a2 a3)) /\ P 3 (max a1 (max a2 a3))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [EXISTS_TAC `a1:real`; EXISTS_TAC `a2:real`; EXISTS_TAC `a3:real`] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NSR_PID_TEST_SUP1 = prove
 (`!(f:real^3->real^N). nsr_test f
     ==> ?B. !x j. 1 <= j /\ j <= 3
                   ==> norm(f x) <= B /\ norm(partial_derivative j f x) <= B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `B0:real` o MATCH_MP NSR_PID_TEST_BOUNDED) THEN
  MP_TAC(ISPEC `\j B. !x. norm(partial_derivative j (f:real^3->real^N) x) <= B`
               NSR_PID_FINITE3) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[REAL_LE_TRANS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_PID_TEST_BOUNDED THEN
      ASM_SIMP_TAC[NSR_PID_TEST_PARTIAL; ETA_AX]];
    DISCH_THEN(X_CHOOSE_TAC `B1:real`) THEN EXISTS_TAC `max B0 B1` THEN
    ASM_MESON_TAC[REAL_ARITH `!a x y:real. a <= x ==> a <= max x y`;
                  REAL_ARITH `!a x y:real. a <= y ==> a <= max x y`]]);;

let NSR_PID_TEST_SUP2 = prove
 (`!(f:real^3->real^N). nsr_test f
     ==> ?B. !x j k. 1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3
                     ==> norm(f x) <= B /\ norm(partial_derivative j f x) <= B /\
                         norm(partial_derivative k (partial_derivative j f) x) <= B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `B0:real` o MATCH_MP NSR_PID_TEST_BOUNDED) THEN
  MP_TAC(ISPEC
   `\j B. !x k. 1 <= k /\ k <= 3
                ==> norm(partial_derivative j (f:real^3->real^N) x) <= B /\
                    norm(partial_derivative k (partial_derivative j f) x) <= B`
   NSR_PID_FINITE3) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[REAL_LE_TRANS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_PID_TEST_SUP1 THEN
      ASM_SIMP_TAC[NSR_PID_TEST_PARTIAL; ETA_AX]];
    DISCH_THEN(X_CHOOSE_TAC `B1:real`) THEN EXISTS_TAC `max B0 B1` THEN
    ASM_MESON_TAC[REAL_ARITH `!a x y:real. a <= x ==> a <= max x y`;
                  REAL_ARITH `!a x y:real. a <= y ==> a <= max x y`]]);;

let NSR_PID_TEST_SUP3 = prove
 (`!(f:real^3->real^N). nsr_test f
     ==> ?B. !x j k l. 1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3 /\ 1 <= l /\ l <= 3
                       ==> norm(f x) <= B /\ norm(partial_derivative j f x) <= B /\
                           norm(partial_derivative k (partial_derivative j f) x) <= B /\
                           norm(partial_derivative l
                                 (partial_derivative k (partial_derivative j f)) x) <= B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `B0:real` o MATCH_MP NSR_PID_TEST_BOUNDED) THEN
  MP_TAC(ISPEC
   `\j B. !x k l. 1 <= k /\ k <= 3 /\ 1 <= l /\ l <= 3
                  ==> norm(partial_derivative j (f:real^3->real^N) x) <= B /\
                      norm(partial_derivative k (partial_derivative j f) x) <= B /\
                      norm(partial_derivative l
                            (partial_derivative k (partial_derivative j f)) x) <= B`
   NSR_PID_FINITE3) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[REAL_LE_TRANS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_PID_TEST_SUP2 THEN
      ASM_SIMP_TAC[NSR_PID_TEST_PARTIAL; ETA_AX]];
    DISCH_THEN(X_CHOOSE_TAC `B1:real`) THEN EXISTS_TAC `max B0 B1` THEN
    ASM_MESON_TAC[REAL_ARITH `!a x y:real. a <= x ==> a <= max x y`;
                  REAL_ARITH `!a x y:real. a <= y ==> a <= max x y`]]);;

(* A smooth map with partials bounded by B is (3 B)-Lipschitz.              *)
let NSR_PID_LIPSCHITZ = prove
 (`!(f:real^3->real^N) B.
     smooth_map_on (:real^3) f /\
     (!x j. 1 <= j /\ j <= 3 ==> norm(partial_derivative j f x) <= B)
     ==> !x y. norm(f x - f y) <= (&3 * B) * norm(x - y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`;
                 `\x. frechet_derivative (f:real^3->real^N) (at x)`;
                 `(:real^3)`; `&3 * B`] DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(:real^3)`; `f:real^3->real^N`]
                  SMOOTH_MAP_ON_HAS_DERIVATIVE) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^3` THEN
  SUBGOAL_THEN `linear(frechet_derivative (f:real^3->real^N) (at x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o MATCH_MP ONORM) THEN
  X_GEN_TAC `h:real^3` THEN
  MP_TAC(ISPECL [`frechet_derivative (f:real^3->real^N) (at x)`; `h:real^3`]
                LINEAR_APPLY_EXPAND) THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..3) (\k. norm(h:real^3) * B)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE; COMPONENT_LE_NORM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^3`; `k:num`]) THEN
    ASM_REWRITE_TAC[partial_derivative];
    REWRITE_TAC[SUM_CONST_NUMSEG; ARITH] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integrability of continuous functions vanishing off a ball.              *)
(* ------------------------------------------------------------------------- *)

let NSR_PID_CS_ABSINT = prove
 (`!(f:real^3->real^N) r.
     f continuous_on (:real^3) /\ (!x. ~(f x = vec 0) ==> norm x <= r)
     ==> f absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LSPACE_1] THEN
  MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,r)` THEN
  REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
  ASM_MESON_TAC[]);;

let NSR_PID_TEST_ABSINT = prove
 (`!(f:real^3->real^N). nsr_test f ==> f absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  MATCH_MP_TAC NSR_PID_CS_ABSINT THEN EXISTS_TAC `r:real` THEN
  ASM_SIMP_TAC[NSR_PID_TEST_CONT]);;

let NSR_PID_BALL_INTEGRAL = prove
 (`!(g:real^3->real) c r.
     (\x. lift(g x)) continuous_on (:real^3) /\ &0 <= r /\
     (!x. r < norm x ==> g x = &0) /\ (!x. &0 <= g x /\ g x <= c)
     ==> (\x. lift(g x)) integrable_on (:real^3) /\
         &0 <= drop(integral (:real^3) (\x. lift(g x))) /\
         drop(integral (:real^3) (\x. lift(g x))) <= c * (&2 * r) pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. lift((g:real^3->real) x)) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_PID_CS_ABSINT THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
    ASM_MESON_TAC[REAL_NOT_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3) (\x:real^3. if x IN cball(vec 0,r)
                                        then lift c else vec 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_LE THEN
    ASM_REWRITE_TAC[INTEGRABLE_RESTRICT_UNIV; INTEGRABLE_ON_CONST;
                    MEASURABLE_CBALL; IN_UNIV] THEN
    X_GEN_TAC `x:real^3` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CBALL_0]) THEN
    SUBGOAL_THEN `(g:real^3->real) x = &0` SUBST1_TAC THENL
     [ASM_MESON_TAC[REAL_NOT_LE]; REAL_ARITH_TAC];
    REWRITE_TAC[INTEGRAL_RESTRICT_UNIV] THEN
    SIMP_TAC[INTEGRAL_CONST_GEN; MEASURABLE_CBALL; DROP_CMUL; LIFT_DROP] THEN
    MP_TAC(ISPECL [`vec 0:real^3`; `r:real`] MEASURE_CBALL_BOUND) THEN
    ASM_REWRITE_TAC[DIMINDEX_3] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Linear combinations of tests; linearity of partials and of the Laplacian.*)
(* ------------------------------------------------------------------------- *)

let NSR_PID_LINCOMB_TEST = prove
 (`!(f:real^3->real^N) g a b.
     nsr_test f /\ nsr_test g ==> nsr_test (\x. a % f x + b % g x)`,
  REWRITE_TAC[nsr_test] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_REWRITE_TAC[OPEN_UNIV];
    MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `{x | ~((f:real^3->real^N) x = vec 0)} UNION
                {x | ~((g:real^3->real^N) x = vec 0)}` THEN
    ASM_REWRITE_TAC[BOUNDED_UNION] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN
    ASM_CASES_TAC `(f:real^3->real^N) x = vec 0` THEN
    ASM_CASES_TAC `(g:real^3->real^N) x = vec 0` THEN
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_LID]]);;

let NSR_PID_LINCOMB_PD = prove
 (`!(f:real^3->real^N) g a b j.
     smooth_map_on (:real^3) f /\ smooth_map_on (:real^3) g
     ==> partial_derivative j (\x. a % f x + b % g x) =
         (\x. a % partial_derivative j f x + b % partial_derivative j g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
  SUBGOAL_THEN `(f:real^3->real^N) differentiable (at x) /\
                (g:real^3->real^N) differentiable (at x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:num`; `\x. a % (f:real^3->real^N) x`;
                 `\x. b % (g:real^3->real^N) x`; `x:real^3`]
                PARTIAL_DERIVATIVE_ADD) THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL]);;

let NSR_PID_LAP_SUB = prove
 (`!(f:real^3->real^N) g x.
     smooth_map_on (:real^3) f /\ smooth_map_on (:real^3) g
     ==> nsr_lap (\x. f x - g x) x = nsr_lap f x - nsr_lap g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_lap; GSYM VSUM_SUB_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `partial_derivative j (\x. (f:real^3->real^N) x - g x) =
                (\x. partial_derivative j f x - partial_derivative j g x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]]);;

print_string "NSR_PRESSURE_ID_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: the fundamental lemma of the calculus of variations on      *)
(* [0,tmax] with C1 time tests vanishing at both ends (step P8).  The       *)
(* test is the C1 bump t |-> h(t1) max(0, d^2 - (t - t1)^2)^2; a vanishing  *)
(* integral of the nonnegative continuous product forces it to vanish       *)
(* almost everywhere, which an open interval cannot.                        *)
(* ========================================================================= *)

let NSR_PID_MAXSQ_DERIV = prove
 (`!x. ((\x. max (&0) x pow 2) has_real_derivative (&2 * max (&0) x))
       (atreal x)`,
  X_GEN_TAC `x:real` THEN
  ASM_CASES_TAC `&0 < x` THENL
   [SUBGOAL_THEN `&2 * max (&0) x = &2 * x` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\x:real. x pow 2`; `x:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `max (&0) y = y` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; REWRITE_TAC[]];
      REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `x < &0` THENL
   [SUBGOAL_THEN `&2 * max (&0) x = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\x:real. &0`; `--x`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `max (&0) y = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = &0` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * max (&0) (&0) = &0` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CUTOFF_DERIV_AT_0 THEN EXISTS_TAC `&1` THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `t:real` THEN STRIP_TAC THENL
   [SUBGOAL_THEN `max (&0) t = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `max (&0) t = t` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_POW; REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t`; REAL_LE_REFL]]);;

(* Closure tactic for real_continuous_on of explicit polynomial-max terms.   *)
let NSR_PID_RCONT_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_CONST;
    MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_ID;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW]);;

let NSR_PID_BUMP = prove
 (`!c d. &0 < d
     ==> (!t. ((\t. max (&0) (d pow 2 - (t - c) pow 2) pow 2) has_real_derivative
               (&2 * max (&0) (d pow 2 - (t - c) pow 2)) * --(&2 * (t - c)))
              (atreal t)) /\
         (!s. (\t. (&2 * max (&0) (d pow 2 - (t - c) pow 2)) * --(&2 * (t - c)))
              real_continuous_on s) /\
         (!t. &0 <= max (&0) (d pow 2 - (t - c) pow 2) pow 2) /\
         (!t. d <= abs(t - c) ==> max (&0) (d pow 2 - (t - c) pow 2) pow 2 = &0) /\
         (!t. abs(t - c) < d ==> &0 < max (&0) (d pow 2 - (t - c) pow 2) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN
    MP_TAC(ISPECL [`\t:real. d pow 2 - (t - c) pow 2`;
                   `\x:real. max (&0) x pow 2`;
                   `--(&2 * (t - c))`;
                   `&2 * max (&0) (d pow 2 - (t - c) pow 2)`; `t:real`]
                  REAL_DIFF_CHAIN_ATREAL) THEN
    REWRITE_TAC[o_DEF; NSR_PID_MAXSQ_DERIV] THEN ANTS_TAC THENL
     [REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC; REWRITE_TAC[]];
    GEN_TAC THEN NSR_PID_RCONT_TAC;
    GEN_TAC THEN REWRITE_TAC[REAL_LE_POW_2];
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `d pow 2 <= (t - c) pow 2` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `max (&0) (d pow 2 - (t - c) pow 2) = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t - c) pow 2 < d pow 2` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LT2 THEN
      REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC]);;

(* The interior case: h vanishes at every interior point.                   *)
let NSR_PID_FL_INTERIOR = prove
 (`!(h:real->real) tmax t1.
     (!a a'. (!t. t IN real_interval[&0,tmax]
                  ==> (a has_real_derivative a' t) (atreal t within real_interval[&0,tmax])) /\
             a' real_continuous_on real_interval[&0,tmax] /\ a(&0) = &0 /\ a tmax = &0
             ==> real_integral (real_interval[&0,tmax]) (\t. a t * h t) = &0) /\
     h real_continuous_on real_interval[&0,tmax] /\ &0 < t1 /\ t1 < tmax
     ==> h t1 = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "int") STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(h:real->real) t1 = &0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?d0. &0 < d0 /\
         !t. t IN real_interval[&0,tmax] /\ abs(t - t1) < d0
             ==> abs((h:real->real) t - h t1) < abs(h t1)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `t1:real` o REWRITE_RULE[real_continuous_on]) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `abs((h:real->real) t1)`) THEN
    ASM_REWRITE_TAC[GSYM REAL_ABS_NZ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?del. &0 < del /\ del <= d0 /\ del <= t1 /\ del <= tmax - t1`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min d0 (min t1 (tmax - t1))` THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t1:real`; `del:real`] NSR_PID_BUMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bd")
   (CONJUNCTS_THEN2 (LABEL_TAC "bc")
   (CONJUNCTS_THEN2 (LABEL_TAC "bp")
   (CONJUNCTS_THEN2 (LABEL_TAC "bz") (LABEL_TAC "bpos"))))) THEN
  (* the product of h with the bump has vanishing integral *)
  SUBGOAL_THEN
   `real_integral (real_interval[&0,tmax])
      (\t. ((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) *
           h t) = &0`
  ASSUME_TAC THENL
   [USE_THEN "int" (MP_TAC o SPECL
     [`\t. (h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2`;
      `\t. (h:real->real) t1 *
           ((&2 * max (&0) (del pow 2 - (t - t1) pow 2)) * --(&2 * (t - t1)))`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      USE_THEN "bd" (ACCEPT_TAC o SPEC `t:real`);
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      USE_THEN "bc" (ACCEPT_TAC o SPEC `real_interval[&0,tmax]`);
      USE_THEN "bz" (MP_TAC o SPEC `&0`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      USE_THEN "bz" (MP_TAC o SPEC `tmax:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the integrand is nonnegative, and positive near t1 *)
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,tmax] /\ abs(t - t1) < del
        ==> &0 < ((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) *
                 h t`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs((h:real->real) t - h t1) < abs(h t1)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (h:real->real) t1 * h t` ASSUME_TAC THENL
     [ASM_CASES_TAC `&0 < (h:real->real) t1` THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
        ONCE_REWRITE_TAC[GSYM REAL_NEG_MUL2] THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    USE_THEN "bpos" (MP_TAC o SPEC `t:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) * h t =
      max (&0) (del pow 2 - (t - t1) pow 2) pow 2 * (h t1 * h t)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,tmax]
        ==> &0 <= ((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) *
                  h t`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    ASM_CASES_TAC `abs(t - t1) < del` THENL
     [MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "bz" (MP_TAC o SPEC `t:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* continuity, hence integrability, of the integrand *)
  SUBGOAL_THEN
   `(\t. ((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) * h t)
    real_integrable_on real_interval[&0,tmax]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
    EXISTS_TAC `(&2 * max (&0) (del pow 2 - (t - t1) pow 2)) * --(&2 * (t - t1))` THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    USE_THEN "bd" (ACCEPT_TAC o SPEC `t:real`);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_negligible
      {t | t IN real_interval[&0,tmax] /\
           ~(((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) *
             h t = &0)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\t. ((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) * h t`;
      `real_interval[&0,tmax]`] HAS_REAL_INTEGRAL_NEGLIGIBLE_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(BETA_RULE th)]) THEN
    UNDISCH_TAC
     `(\t. ((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) * h t)
      real_integrable_on real_interval[&0,tmax]` THEN
    REWRITE_TAC[HAS_REAL_INTEGRAL_INTEGRAL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_interval(t1 - del,t1 + del) SUBSET
    {t | t IN real_interval[&0,tmax] /\
         ~(((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) *
           h t = &0)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `t IN real_interval[&0,tmax]` ASSUME_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_negligible(real_interval(t1 - del,t1 + del))` MP_TAC THENL
   [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC
     `{t | t IN real_interval[&0,tmax] /\
           ~(((h:real->real) t1 * max (&0) (del pow 2 - (t - t1) pow 2) pow 2) *
             h t = &0)}` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_REAL_INTERVAL; EXTENSION; NOT_IN_EMPTY;
              IN_REAL_INTERVAL; NOT_FORALL_THM] THEN
  EXISTS_TAC `t1:real` THEN ASM_REAL_ARITH_TAC);;

let NSR_FUNDAMENTAL_LEMMA_1D = prove
 (`!(h:real->real) tmax.
     &0 < tmax /\ h real_continuous_on real_interval[&0,tmax] /\
     (!a a'. (!t. t IN real_interval[&0,tmax]
                  ==> (a has_real_derivative a' t) (atreal t within real_interval[&0,tmax])) /\
             a' real_continuous_on real_interval[&0,tmax] /\ a(&0) = &0 /\ a tmax = &0
             ==> real_integral (real_interval[&0,tmax]) (\t. a t * h t) = &0)
     ==> !t. t IN real_interval[&0,tmax] ==> h t = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t1. &0 < t1 /\ t1 < tmax ==> (h:real->real) t1 = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_PID_FL_INTERIOR THEN
    EXISTS_TAC `tmax:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(h:real->real) t = &0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?d1. &0 < d1 /\
         !s. (&0 <= s /\ s <= tmax) /\ abs(s - t) < d1
             ==> abs((h:real->real) s - h t) < abs(h t)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(h:real->real) real_continuous_on real_interval[&0,tmax]` THEN
    REWRITE_TAC[real_continuous_on] THEN
    DISCH_THEN(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `abs((h:real->real) t)`) THEN
    ASM_REWRITE_TAC[GSYM REAL_ABS_NZ; IN_REAL_INTERVAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN
  SUBGOAL_THEN `?m. &0 < m /\ m < d1 /\ m <= tmax / &4` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min (d1 / &2) (tmax / &4)` THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?s. &0 < s /\ s < tmax /\ abs(s - t) < d1` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `t <= tmax / &2` THENL
     [EXISTS_TAC `t + m` THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `t - m` THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(h:real->real) s = &0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

print_string "NSR_PRESSURE_ID_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: a linear functional on test fields that kills Laplacians    *)
(* and obeys the growth bound vanishes (steps P5-P6).  Mollifiers           *)
(* rho_ep = -Lap theta_ep: their differences are Laplacians of compactly    *)
(* supported functions, so lam(Phi conv rho_ep) does not depend on ep; it   *)
(* tends to 0 as ep -> infinity (decay) and to lam(Phi) as ep -> 0.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Convolution with continuous kernels: integrability, kernel linearity.    *)
(* ------------------------------------------------------------------------- *)

let NSR_PID_CONV_INTEGRABLE = prove
 (`!(k:real^3->real) (Phi:real^3->real^N) r y.
     (\z. lift(k z)) continuous_on (:real^3) /\ Phi continuous_on (:real^3) /\
     (!x. ~(Phi x = vec 0) ==> norm x <= r)
     ==> (\x. k(y - x) % Phi x) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_PID_CS_ABSINT THEN
  EXISTS_TAC `r:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_SIMP_TAC[o_DEF; NSR_LP_CONTINUOUS_REFLECT];
    X_GEN_TAC `x:real^3` THEN
    ASM_CASES_TAC `(Phi:real^3->real^N) x = vec 0` THEN
    ASM_SIMP_TAC[VECTOR_MUL_RZERO]]);;

let NSR_PID_CONV_KSUB = prove
 (`!(k1:real^3->real) (k2:real^3->real) (Phi:real^3->real^N) r y.
     (\z. lift(k1 z)) continuous_on (:real^3) /\
     (\z. lift(k2 z)) continuous_on (:real^3) /\
     Phi continuous_on (:real^3) /\ (!x. ~(Phi x = vec 0) ==> norm x <= r)
     ==> nsr_conv (\z. k1 z - k2 z) Phi y = nsr_conv k1 Phi y - nsr_conv k2 Phi y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_conv; VECTOR_SUB_RDISTRIB] THEN
  MATCH_MP_TAC INTEGRAL_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MATCH_MP_TAC NSR_PID_CONV_INTEGRABLE THEN EXISTS_TAC `r:real` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The scaled mollifiers rho_ep (nsr_rho_s ep).                              *)
(* ------------------------------------------------------------------------- *)

(* The facts of NSR_THETA_SCALED with the Laplacian clause oriented as a  *)
(* rewrite from theta to rho, plus continuity of rho_ep.                     *)
let NSR_PID_THETA_S = prove
 (`!ep. &0 < ep
       ==> smooth_map_on (:real^3) (\x. lift(nsr_theta_s ep x)) /\
           (!x. ep <= norm x ==> nsr_theta_s ep x = nsr_N (&0) x) /\
           (!x. drop(nsr_lap (\y. lift(nsr_theta_s ep y)) x) = --(nsr_rho_s ep x)) /\
           nsr_test (\x. lift(nsr_rho_s ep x)) /\
           (!x. ep <= norm x ==> nsr_rho_s ep x = &0) /\
           drop(integral (:real^3) (\x. lift(nsr_rho_s ep x))) = &1 /\
           (\x. lift(nsr_rho_s ep x)) continuous_on (:real^3)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `ep:real` NSR_THETA_SCALED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC(GEN `x:real^3`
        (MATCH_MP (REAL_ARITH `!a b:real. a = --b ==> b = --a`)
                  (SPEC `x:real^3` th))))
     STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[NSR_PID_TEST_CONT]);;

let NSR_PID_MOLL_TEST = prove
 (`!ep (Phi:real^3->real^N) b.
     &0 < ep /\ nsr_test Phi /\ (!x. ~(Phi x = vec 0) ==> norm x <= b)
     ==> nsr_test (nsr_conv (nsr_rho_s ep) Phi) /\
         (!y. ~(nsr_conv (nsr_rho_s ep) Phi y = vec 0) ==> norm y <= ep + b) /\
         (!j y. 1 <= j /\ j <= 3
                ==> partial_derivative j (nsr_conv (nsr_rho_s ep) Phi) y =
                    nsr_conv (nsr_rho_s ep) (partial_derivative j Phi) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NSR_CONV_TEST THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_THETA_SCALED) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^3` THEN
  ASM_MESON_TAC[REAL_NOT_LE; REAL_LT_IMP_LE]);;

let NSR_PID_MOLL_PD2 = prove
 (`!ep (Phi:real^3->real^N) b j k y.
     &0 < ep /\ nsr_test Phi /\ (!x. ~(Phi x = vec 0) ==> norm x <= b) /\
     1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3
     ==> partial_derivative j (nsr_conv (nsr_rho_s ep) Phi) =
         nsr_conv (nsr_rho_s ep) (partial_derivative j Phi) /\
         partial_derivative k (partial_derivative j (nsr_conv (nsr_rho_s ep) Phi)) y =
         nsr_conv (nsr_rho_s ep) (partial_derivative k (partial_derivative j Phi)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative j (nsr_conv (nsr_rho_s ep) (Phi:real^3->real^N)) =
                nsr_conv (nsr_rho_s ep) (partial_derivative j Phi)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^3` THEN
    MP_TAC(ISPECL [`ep:real`; `Phi:real^3->real^N`; `b:real`] NSR_PID_MOLL_TEST) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ep:real`; `partial_derivative j (Phi:real^3->real^N)`; `b:real`]
                NSR_PID_MOLL_TEST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NSR_PID_TEST_PARTIAL] THEN
    MP_TAC(ISPECL [`Phi:real^3->real^N`; `b:real`; `j:num`]
                  NSR_PID_PARTIAL_RADIUS) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* rho_ep - rho_de is the Laplacian of a compactly supported function, so    *)
(* Phi conv rho_ep - Phi conv rho_de is the Laplacian of a test field.       *)
let NSR_PID_MOLL_DIFF = prove
 (`!ep de (Phi:real^3->real^N).
     &0 < ep /\ &0 < de /\ nsr_test Phi
     ==> ?Psi. nsr_test Psi /\
               (\x. &1 % nsr_conv (nsr_rho_s ep) Phi x +
                    --(&1) % nsr_conv (nsr_rho_s de) Phi x) = nsr_lap Psi`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  MP_TAC(SPEC `ep:real` NSR_PID_THETA_S) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `de:real` NSR_PID_THETA_S) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `nsr_test (\z. lift(nsr_theta_s de z - nsr_theta_s ep z)) /\
    !z:real^3. ~(nsr_theta_s de z - nsr_theta_s ep z = &0) ==> norm z <= max ep de`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
     [X_GEN_TAC `z:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ep <= norm(z:real^3) /\ de <= norm z` STRIP_ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_SUB_REFL]];
      DISCH_TAC THEN REWRITE_TAC[nsr_test; LIFT_SUB] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[OPEN_UNIV];
        MATCH_MP_TAC BOUNDED_SUBSET THEN
        EXISTS_TAC `cball(vec 0:real^3,max ep de)` THEN
        REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
        REWRITE_TAC[GSYM LIFT_SUB; GSYM LIFT_NUM; LIFT_EQ] THEN
        ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC `nsr_conv (\z. nsr_theta_s de z - nsr_theta_s ep z)
                       (Phi:real^3->real^N)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\z:real^3. nsr_theta_s de z - nsr_theta_s ep z`;
                   `Phi:real^3->real^N`; `max ep de`; `b:real`] NSR_CONV_TEST) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:real^3. nsr_theta_s de z - nsr_theta_s ep z`;
                 `Phi:real^3->real^N`] NSR_CONV_LAP_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `(\z. drop(nsr_lap (\z. lift(nsr_theta_s de z - nsr_theta_s ep z)) z)) =
    (\z:real^3. nsr_rho_s ep z - nsr_rho_s de z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_SUB] THEN X_GEN_TAC `z:real^3` THEN
    MP_TAC(ISPECL [`\z:real^3. lift(nsr_theta_s de z)`;
                   `\z:real^3. lift(nsr_theta_s ep z)`; `z:real^3`]
                  NSR_PID_LAP_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[DROP_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
  MP_TAC(ISPECL [`nsr_rho_s ep`; `nsr_rho_s de`; `Phi:real^3->real^N`;
                 `b:real`; `y:real^3`] NSR_PID_CONV_KSUB) THEN
  ASM_SIMP_TAC[NSR_PID_TEST_CONT; ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC);;

(* Sup and approximation bounds for mollifications.                          *)
let NSR_PID_RHO_S_BOUND = prove
 (`!ep Mr (z:real^3).
     &0 < ep /\ (!z:real^3. abs(nsr_rho z) <= Mr)
     ==> abs(nsr_rho_s ep z) <= inv(ep pow 3) * Mr`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_rho_s; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(inv(ep pow 3)) = inv(ep pow 3)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_INV THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
  ASM_REAL_ARITH_TAC);;

let NSR_PID_MOLL_SUP = prove
 (`!de (ff:real^3->real^N) Mr y.
     &0 < de /\ (!z:real^3. abs(nsr_rho z) <= Mr) /\
     ff absolutely_integrable_on (:real^3)
     ==> norm(nsr_conv (nsr_rho_s de) ff y) <=
         (inv(de pow 3) * Mr) * drop(integral (:real^3) (\x. lift(norm(ff x))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_CONV_SUP THEN
  ASM_SIMP_TAC[NSR_PID_RHO_S_BOUND] THEN
  MATCH_MP_TAC NSR_PID_TEST_CONT THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_THETA_SCALED) THEN
  ASM_REWRITE_TAC[]);;

let NSR_PID_L1_BOUND = prove
 (`!(ff:real^3->real^N) r B.
     ff continuous_on (:real^3) /\ &0 <= r /\ (!x. r < norm x ==> ff x = vec 0) /\
     (!x. norm(ff x) <= B)
     ==> drop(integral (:real^3) (\x. lift(norm(ff x)))) <= B * (&2 * r) pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^3. norm((ff:real^3->real^N) x)`; `B:real`; `r:real`]
                NSR_PID_BALL_INTEGRAL) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_LIFT_NORM_COMPOSE; NORM_POS_LE; NORM_0]);;

let NSR_PID_MOLL_APPROX = prove
 (`!ep (ff:real^3->real^N) L Mr y.
     &0 < ep /\ (!z:real^3. abs(nsr_rho z) <= Mr) /\ &0 <= L /\
     ff continuous_on (:real^3) /\ (!x x'. norm(ff x - ff x') <= L * norm(x - x'))
     ==> norm(nsr_conv (nsr_rho_s ep) ff y - ff y) <= L * (&8 * Mr * ep)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_PID_THETA_S) THEN
  SUBGOAL_THEN `(\z:real^3. lift(norm z * abs(nsr_rho_s ep z))) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    REWRITE_TAC[o_DEF; CONTINUOUS_ON_LIFT_NORM] THEN
    REWRITE_TAC[GSYM NORM_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `L * drop(integral (:real^3)
                    (\z:real^3. lift(norm z * abs(nsr_rho_s ep z))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSR_CONV_APPROX THEN ASM_SIMP_TAC[NSR_PID_TEST_ABSINT] THEN
    MATCH_MP_TAC NSR_PID_CS_ABSINT THEN EXISTS_TAC `ep:real` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      ASM_REWRITE_TAC[o_DEF; CONTINUOUS_ON_LIFT_NORM];
      X_GEN_TAC `z:real^3` THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
      SUBGOAL_THEN `nsr_rho_s ep (z:real^3) = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\z:real^3. norm z * abs(nsr_rho_s ep z)`;
                 `ep * inv(ep pow 3) * Mr`; `ep:real`] NSR_PID_BALL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
      SUBGOAL_THEN `nsr_rho_s ep (z:real^3) = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      X_GEN_TAC `z:real^3` THEN
      SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_ABS_POS] THEN
      ASM_CASES_TAC `norm(z:real^3) < ep` THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC[NORM_POS_LE; REAL_ABS_POS; REAL_LT_IMP_LE;
                     NSR_PID_RHO_S_BOUND];
        SUBGOAL_THEN `nsr_rho_s ep (z:real^3) = &0` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_ABS_0; REAL_MUL_RZERO] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
          ASM_REAL_ARITH_TAC;
          ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS]]]];
    ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(ep * inv(ep pow 3) * Mr) * (&2 * ep) pow 3` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  UNDISCH_TAC `&0 < ep` THEN CONV_TAC REAL_FIELD);;

print_string "NSR_PRESSURE_ID_F2A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the growth bound in terms of sup bounds of a test field and *)
(* its first and second partials, and the target                            *)
(* NSR_HARMONIC_FUNCTIONAL_ZERO.                                             *)
(* ========================================================================= *)

let NSR_PID_SQRT_CUBE = prove
 (`!y. &0 <= y ==> sqrt(y pow 3) <= &1 + y pow 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LSQRT THEN CONJ_TAC THENL
   [MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`y pow 2`; `(y - &1 / &2) pow 2 + &3 / &4`] REAL_LE_MUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(SPEC `y - &1 / &2` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC]]);;

(* The divergence of a smooth field as a smooth scalar field.                *)
let NSR_PID_DIV_SMOOTH = prove
 (`!(Psi:real^3->real^3).
     smooth_map_on (:real^3) Psi
     ==> (\y. lift(nsr_div Psi y)) =
         (\y. vsum(1..3) (\i. lift(partial_derivative i Psi y$i))) /\
         smooth_map_on (:real^3) (\y. lift(nsr_div Psi y)) /\
         (!k x. partial_derivative k (\y. lift(nsr_div Psi y)) x =
                vsum(1..3) (\i. lift(partial_derivative k (partial_derivative i Psi) x$i)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\y. lift(nsr_div (Psi:real^3->real^3) y)) =
                (\y. vsum(1..3) (\i. lift(partial_derivative i Psi y$i)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; nsr_div; LIFT_SUM; o_DEF]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. smooth_map_on (:real^3)
          (\y. lift(partial_derivative i (Psi:real^3->real^3) y$i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
    ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`(:real^3)`;
                   `\i y. lift(partial_derivative i (Psi:real^3->real^3) y$i)`;
                   `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; FINITE_NUMSEG; ETA_AX];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:num`;
                 `\i y. lift(partial_derivative i (Psi:real^3->real^3) y$i)`;
                 `1..3`; `x:real^3`] PARTIAL_DERIVATIVE_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_COMPONENT THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
  ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

let NSR_PID_DIV_PD_BOUND = prove
 (`!(Psi:real^3->real^3) B k x.
     smooth_map_on (:real^3) Psi /\
     (!i. 1 <= i /\ i <= 3
          ==> norm(partial_derivative k (partial_derivative i Psi) x) <= B)
     ==> norm(partial_derivative k (\y. lift(nsr_div Psi y)) x) <= &3 * B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(MATCH_MP NSR_PID_DIV_SMOOTH th))]) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum(1..3) (\i:num. B)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; NORM_LIFT] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(partial_derivative k (partial_derivative i (Psi:real^3->real^3)) x)` THEN
    REWRITE_TAC[COMPONENT_LE_NORM] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SUM_CONST_NUMSEG; ARITH] THEN REAL_ARITH_TAC]);;

(* The Laplacian of a test is a test.                                        *)
let NSR_PID_LAP_EQ = prove
 (`!(Psi:real^3->real^N).
     nsr_lap Psi = (\x. vsum(1..3) (\j. partial_derivative j (partial_derivative j Psi) x))`,
  REWRITE_TAC[FUN_EQ_THM; nsr_lap]);;

let NSR_PID_LAP_TEST = prove
 (`!(Psi:real^3->real^N). nsr_test Psi ==> nsr_test (nsr_lap Psi)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NSR_PID_LAP_EQ; nsr_test] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`(:real^3)`;
                   `\j. partial_derivative j (partial_derivative j (Psi:real^3->real^N))`;
                   `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
    REWRITE_TAC[OPEN_UNIV; FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN REWRITE_TAC[OPEN_UNIV]) THEN
    ASM_MESON_TAC[nsr_test];
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,r)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Psi:real^3->real^N`; `r:real`] NSR_PID_VANISH) THEN
    ASM_SIMP_TAC[]]);;

let NSR_PID_LAP_BOUND = prove
 (`!(Psi:real^3->real^N) R0 B.
     nsr_test Psi /\ &0 <= R0 /\ (!x. ~(Psi x = vec 0) ==> norm x <= R0) /\
     (!x j. 1 <= j /\ j <= 3
            ==> norm(partial_derivative j (partial_derivative j Psi) x) <= B)
     ==> nsr_lap Psi IN lspace (:real^3) (&2) /\
         lnorm (:real^3) (&2) (nsr_lap Psi) <= (&3 * B) * sqrt((&2 * R0) pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NSR_L2_BALL_SUP THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NSR_PID_TEST_CONT THEN MATCH_MP_TAC NSR_PID_LAP_TEST THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE; nsr_lap] THEN DISCH_TAC THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Psi:real^3->real^N`; `R0:real`] NSR_PID_VANISH) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[nsr_lap] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum(1..3) (\j:num. B)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG];
      REWRITE_TAC[SUM_CONST_NUMSEG; ARITH] THEN REAL_ARITH_TAC]]);;

let NSR_PID_L2GRAD_BOUND = prove
 (`!(Psi:real^3->real^3) R0 B.
     nsr_test Psi /\ &0 <= R0 /\ (!x. ~(Psi x = vec 0) ==> norm x <= R0) /\
     (!x j k. 1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3
              ==> norm(partial_derivative k (partial_derivative j Psi) x) <= B)
     ==> &0 <= nsr_l2grad (\y. lift(nsr_div Psi y)) /\
         nsr_l2grad (\y. lift(nsr_div Psi y)) <= (&6 * B) * sqrt((&2 * R0) pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Psi:real^3->real^3)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`vec 0:real^3`; `1`; `1`]) THEN
    REWRITE_TAC[ARITH] THEN MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2 o MATCH_MP NSR_PID_DIV_SMOOTH) THEN
  SUBGOAL_THEN
   `!k x. 1 <= k /\ k <= 3
          ==> norm(partial_derivative k (\y. lift(nsr_div (Psi:real^3->real^3) y)) x)
              <= &3 * B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_PID_DIV_PD_BOUND THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. nsr_gradsq (\y. lift(nsr_div (Psi:real^3->real^3) y)) x`;
                 `&27 * B pow 2`; `R0:real`] NSR_PID_BALL_INTEGRAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[nsr_gradsq; LIFT_SUM; o_DEF] THEN
      MP_TAC(ISPECL [`(:real^3)`;
                     `\j x. lift(norm(partial_derivative j
                              (\y. lift(nsr_div (Psi:real^3->real^3) y)) x) pow 2)`;
                     `1..3`] CONTINUOUS_ON_VSUM) THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_POW_2; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      SUBGOAL_THEN
       `partial_derivative j (\y. lift(nsr_div (Psi:real^3->real^3) y))
        continuous_on (:real^3)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
        ASM_REWRITE_TAC[OPEN_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[o_DEF] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN REWRITE_TAC[nsr_gradsq] THEN
      MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `vsum(1..3) (\i. lift(partial_derivative j
                       (partial_derivative i (Psi:real^3->real^3)) x$i)) = vec 0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`Psi:real^3->real^3`; `R0:real`] NSR_PID_VANISH) THEN
        ASM_SIMP_TAC[VEC_COMPONENT; LIFT_NUM];
        REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC];
      X_GEN_TAC `x:real^3` THEN REWRITE_TAC[nsr_gradsq] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `sum(1..3) (\j:num. (&3 * B) pow 2)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
          REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
          ASM_SIMP_TAC[NORM_POS_LE];
          REWRITE_TAC[SUM_CONST_NUMSEG; ARITH] THEN REAL_ARITH_TAC]]];
    STRIP_TAC] THEN
  REWRITE_TAC[nsr_l2grad] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sqrt((&6 * B) pow 2 * (&2 * R0) pow 3)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_MONO_LE THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&27 * B pow 2) * (&2 * R0) pow 3` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MP_TAC(SPEC `B:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[SQRT_MUL] THEN
    SUBGOAL_THEN `sqrt((&6 * B) pow 2) = &6 * B` SUBST1_TAC THENL
     [MATCH_MP_TAC POW_2_SQRT THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* The growth bound of the functional in terms of sup bounds.                *)
let NSR_PID_GROWTH = prove
 (`!(lam:(real^3->real^3)->real) C (Psi:real^3->real^3) R0 B.
     (!Psi b0 b1.
        nsr_test Psi /\
        (!x j. 1 <= j /\ j <= 3 ==> norm(partial_derivative j Psi x) <= b0) /\
        (!x k. 1 <= k /\ k <= 3
               ==> norm(partial_derivative k (\y. lift(nsr_div Psi y)) x) <= b1)
        ==> abs(lam Psi) <= C * (lnorm (:real^3) (&2) Psi + b0 + b1 +
                                 lnorm (:real^3) (&2) (nsr_lap Psi) +
                                 nsr_l2grad (\y. lift(nsr_div Psi y)))) /\
     nsr_test Psi /\ &0 <= R0 /\ (!x. ~(Psi x = vec 0) ==> norm x <= R0) /\
     (!x j k. 1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3
              ==> norm(Psi x) <= B /\ norm(partial_derivative j Psi x) <= B /\
                  norm(partial_derivative k (partial_derivative j Psi) x) <= B)
     ==> abs(lam Psi) <= abs C * B * (&14 + &40 * R0 pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "grow") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Psi:real^3->real^3)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. norm((Psi:real^3->real^3) x) <= B) /\
    (!x j. 1 <= j /\ j <= 3 ==> norm(partial_derivative j Psi x) <= B) /\
    (!x j k. 1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3
             ==> norm(partial_derivative k (partial_derivative j Psi) x) <= B) /\
    (!x j. 1 <= j /\ j <= 3
           ==> norm(partial_derivative j (partial_derivative j Psi) x) <= B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_REFL; ARITH_RULE `1 <= 3`]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Psi:real^3->real^3`; `B:real`; `R0:real`] NSR_L2_BALL_SUP) THEN
  ASM_SIMP_TAC[NSR_PID_TEST_CONT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Psi:real^3->real^3`; `R0:real`; `B:real`] NSR_PID_LAP_BOUND) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Psi:real^3->real^3`; `R0:real`; `B:real`] NSR_PID_L2GRAD_BOUND) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x k. 1 <= k /\ k <= 3
          ==> norm(partial_derivative k (\y. lift(nsr_div (Psi:real^3->real^3) y)) x)
              <= &3 * B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_PID_DIV_PD_BOUND THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "grow" (MP_TAC o SPECL [`Psi:real^3->real^3`; `B:real`; `&3 * B`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `sqrt((&2 * R0) pow 3) <= &1 + (&2 * R0) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_PID_SQRT_CUBE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `B * sqrt((&2 * R0) pow 3) <= B * (&1 + (&2 * R0) pow 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= lnorm (:real^3) (&2) (Psi:real^3->real^3) /\
    &0 <= lnorm (:real^3) (&2) (nsr_lap Psi)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LNORM_POS_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs C * (lnorm (:real^3) (&2) (Psi:real^3->real^3) + B + &3 * B +
                       lnorm (:real^3) (&2) (nsr_lap Psi) +
                       nsr_l2grad (\y. lift(nsr_div Psi y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `C * (lnorm (:real^3) (&2) (Psi:real^3->real^3) + B + &3 * B +
                     lnorm (:real^3) (&2) (nsr_lap Psi) +
                     nsr_l2grad (\y. lift(nsr_div Psi y)))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_REAL_ARITH_TAC]);;

print_string "NSR_PRESSURE_ID_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the mean value argument of P6 and the target                *)
(* NSR_HARMONIC_FUNCTIONAL_ZERO.                                             *)
(* ========================================================================= *)

let NSR_PID_DECAY_ARITH = prove
 (`!de r. &1 <= de /\ &0 <= r /\ r <= de
          ==> inv(de pow 3) * (&14 + &40 * (de + r) pow 2) <= &174 / de`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < de` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(de + r) pow 2 <= (&2 * de) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= de pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv(de pow 3) * (&174 * de pow 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < de` THEN
    CONV_TAC REAL_FIELD]);;

let NSR_PID_INV_LIMIT = prove
 (`!c K D0. &0 <= K /\ (!de. D0 <= de /\ &0 < de ==> c <= K / de) ==> c <= &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= K / c` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `abs D0 + &1 + K / c`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs D0 + &1 + K / c` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `c * (abs D0 + &1 + K / c) = c * (abs D0 + &1) + K`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c * (abs D0 + &1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NSR_PID_LIN_LIMIT = prove
 (`!c Q. (!ep. &0 < ep /\ ep <= &1 ==> c <= Q * ep) ==> c <= &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < c / (&2 * (abs Q + &1))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `min (&1) (c / (&2 * (abs Q + &1)))`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `Q * min (&1) (c / (&2 * (abs Q + &1))) <=
    abs Q * (c / (&2 * (abs Q + &1)))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs Q * min (&1) (c / (&2 * (abs Q + &1)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs Q * (c / (&2 * (abs Q + &1))) <= c / &2` MP_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM real_div] THEN
    SUBGOAL_THEN `&0 < &2 * (abs Q + &1)` ASSUME_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `c / &2 * &2 * (abs Q + &1) = c * abs Q + c` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* lam(Phi conv rho_ep) does not depend on ep.                               *)
let NSR_PID_STEP_EQ = prove
 (`!(lam:(real^3->real^3)->real) (Phi:real^3->real^3) ep de.
     (!Phi Psi a b. nsr_test Phi /\ nsr_test Psi
                    ==> lam (\x. a % Phi x + b % Psi x) = a * lam Phi + b * lam Psi) /\
     (!Psi. nsr_test Psi ==> lam (nsr_lap Psi) = &0) /\
     nsr_test Phi /\ &0 < ep /\ &0 < de
     ==> lam (nsr_conv (nsr_rho_s ep) Phi) = lam (nsr_conv (nsr_rho_s de) Phi)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin")
   (CONJUNCTS_THEN2 (LABEL_TAC "lap") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  SUBGOAL_THEN
   `nsr_test (nsr_conv (nsr_rho_s ep) (Phi:real^3->real^3)) /\
    nsr_test (nsr_conv (nsr_rho_s de) (Phi:real^3->real^3))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ep:real`; `Phi:real^3->real^3`; `b:real`] NSR_PID_MOLL_TEST);
      MP_TAC(ISPECL [`de:real`; `Phi:real^3->real^3`; `b:real`] NSR_PID_MOLL_TEST)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ep:real`; `de:real`; `Phi:real^3->real^3`] NSR_PID_MOLL_DIFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Psi:real^3->real^3` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "lin" (MP_TAC o SPECL
   [`nsr_conv (nsr_rho_s ep) (Phi:real^3->real^3)`;
    `nsr_conv (nsr_rho_s de) (Phi:real^3->real^3)`; `&1`; `--(&1)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "lap" (MP_TAC o SPEC `Psi:real^3->real^3`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The far mollifications are small (decay as de tends to infinity).         *)
let NSR_PID_STEP_FAR = prove
 (`!(lam:(real^3->real^3)->real) C (Phi:real^3->real^3) r B Mr de.
     (!Psi b0 b1.
        nsr_test Psi /\
        (!x j. 1 <= j /\ j <= 3 ==> norm(partial_derivative j Psi x) <= b0) /\
        (!x k. 1 <= k /\ k <= 3
               ==> norm(partial_derivative k (\y. lift(nsr_div Psi y)) x) <= b1)
        ==> abs(lam Psi) <= C * (lnorm (:real^3) (&2) Psi + b0 + b1 +
                                 lnorm (:real^3) (&2) (nsr_lap Psi) +
                                 nsr_l2grad (\y. lift(nsr_div Psi y)))) /\
     nsr_test Phi /\ &0 < r /\ (!x. ~(Phi x = vec 0) ==> norm x <= r) /\
     (!x j k. 1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3
              ==> norm(Phi x) <= B /\ norm(partial_derivative j Phi x) <= B /\
                  norm(partial_derivative k (partial_derivative j Phi) x) <= B) /\
     (!z:real^3. abs(nsr_rho z) <= Mr) /\ &0 < de
     ==> abs(lam (nsr_conv (nsr_rho_s de) Phi)) <=
         abs C * ((inv(de pow 3) * Mr) * (B * (&2 * r) pow 3)) *
         (&14 + &40 * (de + r) pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "grow") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 <= Mr /\ &0 <= B` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS];
      FIRST_ASSUM(MP_TAC o SPECL [`vec 0:real^3`; `1`; `1`]) THEN
      REWRITE_TAC[ARITH] THEN MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Phi:real^3->real^3)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:real^3->real^3) y.
       g continuous_on (:real^3) /\ (!x. r < norm x ==> g x = vec 0) /\
       (!x. norm(g x) <= B)
       ==> norm(nsr_conv (nsr_rho_s de) g y) <=
           (inv(de pow 3) * Mr) * (B * (&2 * r) pow 3)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(inv(de pow 3) * Mr) *
                drop(integral (:real^3) (\x. lift(norm((g:real^3->real^3) x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSR_PID_MOLL_SUP THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NSR_PID_CS_ABSINT THEN EXISTS_TAC `r:real` THEN
      ASM_MESON_TAC[REAL_NOT_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NSR_PID_L1_BOUND THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`de:real`; `Phi:real^3->real^3`; `r:real`] NSR_PID_MOLL_TEST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NSR_PID_GROWTH THEN REPEAT CONJ_TAC THENL
   [USE_THEN "grow" ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `j:num`; `k:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`de:real`; `Phi:real^3->real^3`; `r:real`; `j:num`; `k:num`;
                 `x:real^3`] NSR_PID_MOLL_PD2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th] THEN REWRITE_TAC[CONJUNCT1 th]) THEN
  MP_TAC(ISPECL [`Phi:real^3->real^3`; `r:real`] NSR_PID_VANISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(!x. norm((Phi:real^3->real^3) x) <= B) /\
    (!x. norm(partial_derivative j (Phi:real^3->real^3) x) <= B) /\
    (!x. norm(partial_derivative k (partial_derivative j (Phi:real^3->real^3)) x) <= B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_REFL; ARITH_RULE `1 <= 3`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Phi:real^3->real^3) continuous_on (:real^3) /\
    partial_derivative j (Phi:real^3->real^3) continuous_on (:real^3) /\
    partial_derivative k (partial_derivative j (Phi:real^3->real^3))
      continuous_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN REWRITE_TAC[OPEN_UNIV]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let NSR_PID_SUB_PD12 = prove
 (`!(f:real^3->real^N) g j k x.
     smooth_map_on (:real^3) f /\ smooth_map_on (:real^3) g
     ==> partial_derivative j (\x. f x - g x) x =
         partial_derivative j f x - partial_derivative j g x /\
         partial_derivative k (partial_derivative j (\x. f x - g x)) x =
         partial_derivative k (partial_derivative j f) x -
         partial_derivative k (partial_derivative j g) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative j (\x. (f:real^3->real^N) x - g x) =
                (\x. partial_derivative j f x - partial_derivative j g x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
  ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

(* The near mollifications approximate Phi.                                  *)
let NSR_PID_STEP_NEAR = prove
 (`!(lam:(real^3->real^3)->real) C (Phi:real^3->real^3) r B Mr ep.
     (!Phi Psi a b. nsr_test Phi /\ nsr_test Psi
                    ==> lam (\x. a % Phi x + b % Psi x) = a * lam Phi + b * lam Psi) /\
     (!Psi b0 b1.
        nsr_test Psi /\
        (!x j. 1 <= j /\ j <= 3 ==> norm(partial_derivative j Psi x) <= b0) /\
        (!x k. 1 <= k /\ k <= 3
               ==> norm(partial_derivative k (\y. lift(nsr_div Psi y)) x) <= b1)
        ==> abs(lam Psi) <= C * (lnorm (:real^3) (&2) Psi + b0 + b1 +
                                 lnorm (:real^3) (&2) (nsr_lap Psi) +
                                 nsr_l2grad (\y. lift(nsr_div Psi y)))) /\
     nsr_test Phi /\ &0 < r /\ (!x. ~(Phi x = vec 0) ==> norm x <= r) /\
     (!x j k l. 1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3 /\ 1 <= l /\ l <= 3
                ==> norm(Phi x) <= B /\ norm(partial_derivative j Phi x) <= B /\
                    norm(partial_derivative k (partial_derivative j Phi) x) <= B /\
                    norm(partial_derivative l
                          (partial_derivative k (partial_derivative j Phi)) x) <= B) /\
     (!z:real^3. abs(nsr_rho z) <= Mr) /\ &0 < ep /\ ep <= &1 /\
     lam (nsr_conv (nsr_rho_s ep) Phi) = &0
     ==> abs(lam Phi) <=
         abs C * ((&3 * B) * (&8 * Mr * ep)) * (&14 + &40 * (r + &1) pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin")
   (CONJUNCTS_THEN2 (LABEL_TAC "grow") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 <= Mr /\ &0 <= B` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS];
      FIRST_ASSUM(MP_TAC o SPECL [`vec 0:real^3`; `1`; `1`; `1`]) THEN
      REWRITE_TAC[ARITH] THEN MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Phi:real^3->real^3)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ep:real`; `Phi:real^3->real^3`; `r:real`] NSR_PID_MOLL_TEST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (nsr_conv (nsr_rho_s ep) (Phi:real^3->real^3))`
  ASSUME_TAC THENL [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:real^3->real^3) y.
       smooth_map_on (:real^3) g /\
       (!x l. 1 <= l /\ l <= 3 ==> norm(partial_derivative l g x) <= B)
       ==> norm(g y - nsr_conv (nsr_rho_s ep) g y) <= (&3 * B) * (&8 * Mr * ep)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
    MATCH_MP_TAC NSR_PID_MOLL_APPROX THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NSR_PID_LIPSCHITZ THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lam:(real^3->real^3)->real)
      (\x. &1 % (Phi:real^3->real^3) x + --(&1) % nsr_conv (nsr_rho_s ep) Phi x) =
    lam Phi`
  (SUBST1_TAC o SYM) THENL
   [REMOVE_THEN "lin" (MP_TAC o SPECL
     [`Phi:real^3->real^3`; `nsr_conv (nsr_rho_s ep) (Phi:real^3->real^3)`;
      `&1`; `--(&1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NSR_PID_GROWTH THEN REPEAT CONJ_TAC THENL
   [USE_THEN "grow" ACCEPT_TAC;
    MATCH_MP_TAC NSR_PID_LINCOMB_TEST THEN ASM_REWRITE_TAC[ETA_AX];
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(Phi:real^3->real^3) x = vec 0 /\
                  nsr_conv (nsr_rho_s ep) Phi x = vec 0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `!x. ~((Phi:real^3->real^3) x = vec 0) ==> norm x <= r`;
        UNDISCH_TAC `!y. ~(nsr_conv (nsr_rho_s ep) (Phi:real^3->real^3) y = vec 0)
                         ==> norm y <= ep + r`] THEN
      DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN
      MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_LID]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `j:num`; `k:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. &1 % (Phi:real^3->real^3) x + --(&1) % nsr_conv (nsr_rho_s ep) Phi x) =
    (\x. Phi x - nsr_conv (nsr_rho_s ep) Phi x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Phi:real^3->real^3`; `nsr_conv (nsr_rho_s ep) (Phi:real^3->real^3)`;
                 `j:num`; `k:num`; `x:real^3`] NSR_PID_SUB_PD12) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`ep:real`; `Phi:real^3->real^3`; `r:real`; `j:num`; `k:num`;
                 `x:real^3`] NSR_PID_MOLL_PD2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th] THEN REWRITE_TAC[CONJUNCT1 th]) THEN
  SUBGOAL_THEN
   `(!x l. 1 <= l /\ l <= 3
           ==> norm(partial_derivative l (Phi:real^3->real^3) x) <= B) /\
    (!x l. 1 <= l /\ l <= 3
           ==> norm(partial_derivative l (partial_derivative j Phi) x) <= B) /\
    (!x l. 1 <= l /\ l <= 3
           ==> norm(partial_derivative l
                 (partial_derivative k (partial_derivative j Phi)) x) <= B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_REFL; ARITH_RULE `1 <= 3`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^3) (partial_derivative j (Phi:real^3->real^3)) /\
    smooth_map_on (:real^3)
      (partial_derivative k (partial_derivative j (Phi:real^3->real^3)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN REWRITE_TAC[OPEN_UNIV]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NSR_HARMONIC_FUNCTIONAL_ZERO = prove
 (`!(lam:(real^3->real^3)->real) C.
     (!Phi Psi a b. nsr_test Phi /\ nsr_test Psi
                    ==> lam (\x. a % Phi x + b % Psi x) = a * lam Phi + b * lam Psi) /\
     (!Psi. nsr_test Psi ==> lam (nsr_lap Psi) = &0) /\
     (!Psi b0 b1.
        nsr_test Psi /\
        (!x j. 1 <= j /\ j <= 3 ==> norm(partial_derivative j Psi x) <= b0) /\
        (!x k. 1 <= k /\ k <= 3
               ==> norm(partial_derivative k (\y. lift(nsr_div Psi y)) x) <= b1)
        ==> abs(lam Psi) <= C * (lnorm (:real^3) (&2) Psi + b0 + b1 +
                                 lnorm (:real^3) (&2) (nsr_lap Psi) +
                                 nsr_l2grad (\y. lift(nsr_div Psi y))))
     ==> !Phi. nsr_test Phi ==> lam Phi = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin")
   (CONJUNCTS_THEN2 (LABEL_TAC "lap") (LABEL_TAC "grow"))) THEN
  X_GEN_TAC `Phi:real^3->real^3` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `B:real` o MATCH_MP NSR_PID_TEST_SUP3) THEN
  SUBGOAL_THEN `?Mr. !z:real^3. abs(nsr_rho z) <= Mr` STRIP_ASSUME_TAC THENL
   [MP_TAC NSR_THETA_FACTS THEN STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_TAC `M:real` o MATCH_MP NSR_PID_TEST_BOUNDED) THEN
    EXISTS_TAC `M:real` THEN ASM_MESON_TAC[NORM_LIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Mr /\ &0 <= B` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS];
      FIRST_ASSUM(MP_TAC o SPECL [`vec 0:real^3`; `1`; `1`; `1`]) THEN
      REWRITE_TAC[ARITH] THEN MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x j k. 1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3
            ==> norm((Phi:real^3->real^3) x) <= B /\
                norm(partial_derivative j Phi x) <= B /\
                norm(partial_derivative k (partial_derivative j Phi) x) <= B`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_REFL; ARITH_RULE `1 <= 3`]; ALL_TAC] THEN
  (* lam vanishes on every mollification of Phi *)
  SUBGOAL_THEN
   `!ep. &0 < ep
         ==> (lam:(real^3->real^3)->real) (nsr_conv (nsr_rho_s ep) (Phi:real^3->real^3)) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `ep:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= &0 ==> x = &0`) THEN
    MATCH_MP_TAC NSR_PID_INV_LIMIT THEN
    MAP_EVERY EXISTS_TAC [`&174 * abs C * Mr * (B * (&2 * r) pow 3)`; `max (&1) r`] THEN
    SUBGOAL_THEN `&0 <= abs C * Mr * (B * (&2 * r) pow 3)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `de:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(lam:(real^3->real^3)->real) (nsr_conv (nsr_rho_s ep) (Phi:real^3->real^3)) =
      lam (nsr_conv (nsr_rho_s de) Phi)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NSR_PID_STEP_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs C * ((inv(de pow 3) * Mr) * (B * (&2 * r) pow 3)) *
                (&14 + &40 * (de + r) pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSR_PID_STEP_FAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `inv(de pow 3) * (&14 + &40 * (de + r) pow 2) <= &174 / de`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NSR_PID_DECAY_ARITH THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(abs C * Mr * (B * (&2 * r) pow 3)) * (&174 / de)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `abs C * ((inv(de pow 3) * Mr) * (B * (&2 * r) pow 3)) *
        (&14 + &40 * (de + r) pow 2) =
        (abs C * Mr * (B * (&2 * r) pow 3)) *
        (inv(de pow 3) * (&14 + &40 * (de + r) pow 2))`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* hence lam vanishes on Phi *)
  MATCH_MP_TAC(REAL_ARITH `abs x <= &0 ==> x = &0`) THEN
  MATCH_MP_TAC NSR_PID_LIN_LIMIT THEN
  EXISTS_TAC `abs C * (&3 * B) * (&8 * Mr) * (&14 + &40 * (r + &1) pow 2)` THEN
  X_GEN_TAC `ep:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs C * ((&3 * B) * (&8 * Mr * ep)) * (&14 + &40 * (r + &1) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSR_PID_STEP_NEAR THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]);;

print_string "NSR_PRESSURE_ID_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: the harmonic step (step P2): the pressure pairing and the   *)
(* Riesz pairing agree on Laplacians of scalar tests, at every time.        *)
(* Test the weak momentum equation with grad phi: d/dt <w, grad phi> = 0    *)
(* by the weak divergence condition, <w, Lap grad phi> = <w, grad Lap phi>  *)
(* = 0, and R_ij(Lap phi) = -d_i d_j phi (NSR_RIESZ_GREEN).                 *)
(* ========================================================================= *)

let NSR_PID_SMOOTH_SYM = prove
 (`!(f:real^3->real^N) i j.
     smooth_map_on (:real^3) f /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> partial_derivative i (partial_derivative j f) =
         partial_derivative j (partial_derivative i f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `(:real^3)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; DIMINDEX_3] THEN
  ASM_MESON_TAC[smooth_map_on]);;

let NSR_PID_GRAD_TEST = prove
 (`!(phi:real^3->real^1).
     nsr_test phi
     ==> nsr_test (nsr_grad phi) /\
         (!i x. 1 <= i /\ i <= 3
                ==> lift(nsr_grad phi x$i) = partial_derivative i phi x)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `nsr_grad (phi:real^3->real^1) =
                (\x. lambda k. drop(partial_derivative k phi x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; nsr_grad]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; LIFT_DROP]] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LAMBDA THEN
    REWRITE_TAC[OPEN_UNIV; DIMINDEX_3] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_MESON_TAC[nsr_test; OPEN_UNIV];
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,r)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; VEC_COMPONENT; DIMINDEX_3] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`phi:real^3->real^1`; `r:real`] NSR_PID_VANISH) THEN
    ASM_SIMP_TAC[DROP_VEC]]);;

let NSR_PID_GRAD_PD = prove
 (`!(phi:real^3->real^1) i j k x.
     nsr_test phi /\ 1 <= i /\ i <= 3
     ==> partial_derivative j (nsr_grad phi) x$i =
         drop(partial_derivative j (partial_derivative i phi) x) /\
         partial_derivative k (partial_derivative j (nsr_grad phi)) x$i =
         drop(partial_derivative k (partial_derivative j (partial_derivative i phi)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_PID_GRAD_TEST) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (nsr_grad (phi:real^3->real^1))`
  ASSUME_TAC THENL [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. lift(nsr_grad (phi:real^3->real^1) y$i)) = partial_derivative i phi`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. partial_derivative j (nsr_grad (phi:real^3->real^1)) z$i =
        drop(partial_derivative j (partial_derivative i phi) z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`j:num`; `i:num`; `nsr_grad (phi:real^3->real^1)`; `z:real^3`]
                  PARTIAL_DERIVATIVE_COMPONENT) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `drop`) THEN
      REWRITE_TAC[LIFT_DROP] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num`; `i:num`;
                 `partial_derivative j (nsr_grad (phi:real^3->real^1))`; `x:real^3`]
                PARTIAL_DERIVATIVE_COMPONENT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. lift(partial_derivative j (nsr_grad (phi:real^3->real^1)) y$i)) =
    partial_derivative j (partial_derivative i phi)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `drop`) THEN REWRITE_TAC[LIFT_DROP] THEN
  MESON_TAC[]);;

let NSR_PID_DIV_GRAD = prove
 (`!(phi:real^3->real^1) x.
     nsr_test phi ==> nsr_div (nsr_grad phi) x = drop(nsr_lap phi x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nsr_div; nsr_lap; DROP_VSUM; o_DEF] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`phi:real^3->real^1`; `i:num`; `i:num`; `i:num`; `x:real^3`]
                NSR_PID_GRAD_PD) THEN
  ASM_SIMP_TAC[]);;

let NSR_PID_LAP_GRAD = prove
 (`!(phi:real^3->real^1) x.
     nsr_test phi ==> nsr_lap (nsr_grad phi) x = nsr_grad (nsr_lap phi) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (phi:real^3->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[nsr_grad] THEN ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3] THEN
  REWRITE_TAC[NSR_PID_LAP_EQ; VSUM_COMPONENT] THEN
  MP_TAC(ISPECL [`i:num`;
                 `\j. partial_derivative j (partial_derivative j (phi:real^3->real^1))`;
                 `1..3`; `x:real^3`] PARTIAL_DERIVATIVE_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DROP_VSUM; o_DEF] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`phi:real^3->real^1`; `i:num`; `j:num`; `j:num`; `x:real^3`]
                NSR_PID_GRAD_PD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`phi:real^3->real^1`; `j:num`; `i:num`] NSR_PID_SMOOTH_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`partial_derivative j (phi:real^3->real^1)`; `j:num`; `i:num`]
                NSR_PID_SMOOTH_SYM) THEN
  ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

(* A derivative within [0,tmax] of a function vanishing on [0,tmax] is 0.   *)
let NSR_PID_DERIV_ZERO = prove
 (`!(f:real->real) f' tmax t.
     (f has_real_derivative f') (atreal t within real_interval[&0,tmax])
     ==> &0 < tmax /\ &0 <= t /\ t <= tmax /\
         (!s. &0 <= s /\ s <= tmax ==> f s = &0)
         ==> f' = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\s:real. &0) has_real_derivative f') (atreal t within real_interval[&0,tmax])`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`f:real->real`; `&1`] THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_LT_01];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&0`; `atreal t within real_interval[&0,tmax]`]
                HAS_REAL_DERIVATIVE_CONST) THEN
  REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_WITHIN; IMAGE_LIFT_REAL_INTERVAL;
              LIFT_NUM] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[GSYM LIFT_EQ; LIFT_NUM] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL THEN
  MAP_EVERY EXISTS_TAC [`lift o (\s:real. &0) o drop`; `vec 0:real^1`;
                        `lift tmax`; `lift t`] THEN
  ASM_REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1; DROP_VEC] THEN
  ASM_REAL_ARITH_TAC);;

(* The pairing of an L1 function with a bounded test component.            *)
let NSR_PID_PAIR_ABSINT = prove
 (`!(G:real^3->real) (psi:real^3->real^1).
     (\x. lift(G x)) absolutely_integrable_on (:real^3) /\ nsr_test psi
     ==> (\x. lift(G x * drop(psi x))) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `B:real` o MATCH_MP NSR_PID_TEST_BOUNDED) THEN
  MP_TAC(ISPECL [`G:real^3->real`; `\x. drop((psi:real^3->real^1) x)`; `B:real`]
                NSR_L1_LINF_PAIRING) THEN
  ASM_SIMP_TAC[LIFT_DROP; ETA_AX; NSR_PID_TEST_CONT; ABS_DROP]);;

(* The Riesz pairing of a Laplacian.                                         *)
let NSR_PID_RPAIR_LAP = prove
 (`!(G:num->num->real^3->real) (phi:real^3->real^1).
     (!i j. (\x. lift(G i j x)) absolutely_integrable_on (:real^3)) /\ nsr_test phi
     ==> nsr_rpair G (nsr_lap phi) =
         --(sum(1..3) (\i. sum(1..3) (\j.
              drop(integral (:real^3)
                (\x. lift(G i j x *
                          drop(partial_derivative j (partial_derivative i phi) x)))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (phi:real^3->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  REWRITE_TAC[nsr_rpair; GSYM SUM_NEG] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x. lift((G:num->num->real^3->real) i j x *
              drop(nsr_riesz i j (nsr_lap phi) x))) =
    (\x. --(lift(G i j x * drop(partial_derivative j (partial_derivative i phi) x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
    ASM_SIMP_TAC[NSR_RIESZ_GREEN] THEN
    MP_TAC(ISPECL [`phi:real^3->real^1`; `i:num`; `j:num`] NSR_PID_SMOOTH_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DROP_NEG; GSYM LIFT_NEG; REAL_MUL_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift((G:num->num->real^3->real) i j x *
              drop(partial_derivative j (partial_derivative i phi) x)))
    integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_PID_PAIR_ABSINT THEN
    ASM_SIMP_TAC[NSR_PID_TEST_PARTIAL; ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_NEG; DROP_NEG]);;

(* The double sum of the stress pairing with the Hessian of phi.            *)
let NSR_PID_SUM_GRAD = prove
 (`!(G:num->num->real^3->real) (phi:real^3->real^1).
     nsr_test phi
     ==> sum(1..3) (\i. sum(1..3) (\j.
           drop(integral (:real^3)
             (\x. lift(G i j x * partial_derivative j (nsr_grad phi) x$i))))) =
         sum(1..3) (\i. sum(1..3) (\j.
           drop(integral (:real^3)
             (\x. lift(G i j x *
                       drop(partial_derivative j (partial_derivative i phi) x))))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPECL [`phi:real^3->real^1`; `i:num`; `j:num`; `j:num`; `x:real^3`]
                NSR_PID_GRAD_PD) THEN
  ASM_SIMP_TAC[]);;

let NSR_HARMONIC_STEP = prove
 (`!nu tmax (w:real^3->real->real^3) (pr:real^3->real->real)
      (g:num->num->real^3->real->real).
     &0 < tmax /\ nsr_weak_div tmax w /\ nsr_weak_ns nu tmax w pr g /\
     (!t i j. &0 <= t /\ t <= tmax
              ==> (\x. lift(g i j x t)) absolutely_integrable_on (:real^3)) /\
     (!t. &0 <= t /\ t <= tmax ==> (\x. lift(pr x t)) continuous_on (:real^3)) /\
     (!t. &0 <= t /\ t <= tmax ==> (\x. w x t) IN lspace (:real^3) (&2))
     ==> !t (phi:real^3->real^1).
           &0 <= t /\ t <= tmax /\ nsr_test phi
           ==> drop(integral (:real^3) (\x. lift(pr x t * drop(nsr_lap phi x)))) =
               nsr_rpair (\i j x. g i j x t) (nsr_lap phi)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wdiv")
   (CONJUNCTS_THEN2 (LABEL_TAC "wns") STRIP_ASSUME_TAC))) THEN
  MAP_EVERY X_GEN_TAC [`t:real`; `phi:real^3->real^1`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_PID_GRAD_TEST) THEN
  SUBGOAL_THEN
   `!s. &0 <= s /\ s <= tmax
        ==> drop(integral (:real^3)
                   (\x. lift((w:real^3->real->real^3) x s dot
                             nsr_grad (phi:real^3->real^1) x))) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "wdiv" (MATCH_MP_TAC o REWRITE_RULE[nsr_weak_div]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `drop(integral (:real^3)
      (\x. lift((w:real^3->real->real^3) x t dot
                nsr_grad (nsr_lap (phi:real^3->real^1)) x))) = &0`
  ASSUME_TAC THENL
   [USE_THEN "wdiv" (MATCH_MP_TAC o REWRITE_RULE[nsr_weak_div]) THEN
    ASM_SIMP_TAC[NSR_PID_LAP_TEST];
    ALL_TAC] THEN
  USE_THEN "wns" (MP_TAC o SPECL [`nsr_grad (phi:real^3->real^1)`; `t:real`] o
                  REWRITE_RULE[nsr_weak_ns]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NSR_PID_DERIV_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSR_PID_DIV_GRAD; NSR_PID_LAP_GRAD] THEN
  MP_TAC(BETA_RULE(ISPECL [`\i j (x:real^3). (g:num->num->real^3->real->real) i j x t`;
                           `phi:real^3->real^1`] NSR_PID_SUM_GRAD)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\i j (x:real^3). (g:num->num->real^3->real->real) i j x t`;
                 `phi:real^3->real^1`] NSR_PID_RPAIR_LAP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC);;

print_string "NSR_PRESSURE_ID_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: continuity in time of the Riesz pairing (step P7).          *)
(* Split R_ij psi = R_ij psi chi + R_ij psi (1 - chi) with a cutoff chi:    *)
(* the compactly supported part pairs continuously with the slab-continuous *)
(* stress (uniform continuity on a compact box), the tail is uniformly      *)
(* small by the decay of R_ij psi and the uniform L1 bound G1.             *)
(* ========================================================================= *)

(* Parametric integrals of jointly continuous functions on boxes; adapted   *)
(* from SLICE_CONTINUOUS and CONTINUOUS_PARAMETRIC_INTEGRAL of              *)
(* earlier HOL Light work (parameter as second argument).                   *)
let NSR_PID_SLICE_CONT = prove
 (`!(k:real^M->real^N->real^P) a b c d t.
     (\z. k (fstcart z) (sndcart z)) continuous_on interval[pastecart a c,pastecart b d] /\
     t IN interval[c,d]
     ==> (\x. k x t) continuous_on interval[a,b]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (k:real^M->real^N->real^P) x t) =
                (\z. k (fstcart z) (sndcart z)) o (\x. pastecart x t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[pastecart (a:real^M) (c:real^N),pastecart b d]` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM PCROSS_INTERVAL;
                    PASTECART_IN_PCROSS] THEN
    ASM_SIMP_TAC[]]);;

let NSR_PID_PARAM_CONT_BOX = prove
 (`!(k:real^M->real^N->real^P) a b c d.
     (\z. k (fstcart z) (sndcart z)) continuous_on interval[pastecart a c,pastecart b d]
     ==> (\t. integral (interval[a,b]) (\x. k x t)) continuous_on interval[c,d]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. (k:real^M->real^N->real^P) (fstcart z) (sndcart z)`;
                 `interval[pastecart (a:real^M) (c:real^N),pastecart b d]`]
    COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL; uniformly_continuous_on] THEN DISCH_TAC THEN
  REWRITE_TAC[continuous_on] THEN
  X_GEN_TAC `t0:real^N` THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < content(interval[a:real^M,b]) + &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:real^M`; `b:real^M`] CONTENT_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2 / (content(interval[a:real^M,b]) + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_HALF] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `del:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real^N` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (k:real^M->real^N->real^P) x t) integrable_on interval[a,b] /\
                (\x. k x t0) integrable_on interval[a,b]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NSR_PID_SLICE_CONT THEN
    MAP_EVERY EXISTS_TAC [`c:real^N`; `d:real^N`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[dist] THEN ASM_SIMP_TAC[GSYM INTEGRAL_SUB] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `(e:real) / &2 / (content(interval[a:real^M,b]) + &1) *
              content(interval[a:real^M,b])` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_BOUND THEN
    EXISTS_TAC `\x. (k:real^M->real^N->real^P) x t - k x t0` THEN
    ASM_SIMP_TAC[INTEGRABLE_SUB; GSYM HAS_INTEGRAL_INTEGRAL; REAL_LT_IMP_LE;
                 REAL_LT_DIV; REAL_HALF] THEN
    TRY(CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (x:real^M) (t:real^N)`;
                                  `pastecart (x:real^M) (t0:real^N)`]) THEN
    ASM_REWRITE_TAC[GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS; DIST_PASTECART_CANCEL;
                    FSTCART_PASTECART; SNDCART_PASTECART; dist] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[DIST_SYM; dist];
                    MESON_TAC[NORM_SUB; REAL_LT_IMP_LE]];
    ABBREV_TAC `C = content(interval[a:real^M,b])` THEN
    SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
     [EXPAND_TAC "C" THEN REWRITE_TAC[CONTENT_POS_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `e / &2 / (C + &1) * C = (e / &2 * C) / (C + &1)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(e:real) * C` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC]]);;

(* Continuity in time of the pairing of a slab-continuous function with a   *)
(* continuous function vanishing off a ball.                                *)
let NSR_PID_SLAB_PAIRING_CONT = prove
 (`!(h:real^3->real->real) (phi:real^3->real) tmax r.
     (\z. lift(h (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     (\x. lift(phi x)) continuous_on (:real^3) /\ (!x. r <= norm x ==> phi x = &0)
     ==> (\t. drop(integral (:real^3) (\x. lift(h x t * phi x))))
         real_continuous_on real_interval[&0,tmax]`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_EQ THEN
  EXISTS_TAC `\t. drop(integral (interval[--(abs r + &1) % vec 1:real^3,
                                          (abs r + &1) % vec 1])
                                (\x. lift((h:real^3->real->real) x t * phi x)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`\x. (h:real^3->real->real) x t * phi x`; `r:real`]
                  NSR_EW_UNIV_BOX) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `x:real^3` THEN MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`h:real^3->real->real`; `tmax:real`; `t:real`]
                        NSPU_STRIP_CONT_AT_TIME) THEN
          ASM_REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
          MP_TAC(ISPECL [`\x:real^3. lift((phi:real^3->real) x)`; `x:real^3`]
                        NSR_BRIDGE_RCONT_DROP) THEN
          ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]];
        ASM_SIMP_TAC[REAL_MUL_RZERO]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL; o_DEF; LIFT_DROP] THEN
  MP_TAC(ISPECL [`\(x:real^3) (s:real^1). lift((h:real^3->real->real) x (drop s) * phi x)`;
                 `--(abs r + &1) % vec 1:real^3`; `(abs r + &1) % vec 1:real^3`;
                 `lift(&0)`; `lift tmax`] NSR_PID_PARAM_CONT_BOX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                          drop(sndcart z) <= tmax}` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; GSYM PCROSS_INTERVAL; FORALL_PASTECART; PASTECART_IN_PCROSS;
                IN_ELIM_THM; SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP; DROP_VEC] THEN
    SIMP_TAC[];
    SUBGOAL_THEN `(\z:real^(3,1)finite_sum. lift((phi:real^3->real)(fstcart z))) =
                  (\x. lift(phi x)) o fstcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]);;

(* Splitting the pairing with a cutoff; the tail is bounded by eta G1.       *)
let NSR_PID_SPLIT = prove
 (`!(g:real^3->real) (kf:real^3->real) (chi:real^3->real) eta G1 B.
     (\x. lift(g x)) absolutely_integrable_on (:real^3) /\
     drop(integral (:real^3) (\x. lift(abs(g x)))) <= G1 /\
     (\x. lift(kf x * chi x)) continuous_on (:real^3) /\
     (\x. lift(kf x * (&1 - chi x))) continuous_on (:real^3) /\
     (!x. abs(kf x * chi x) <= B) /\ (!x. abs(kf x * (&1 - chi x)) <= eta) /\
     &0 <= eta
     ==> drop(integral (:real^3) (\x. lift(g x * kf x))) =
         drop(integral (:real^3) (\x. lift(g x * (kf x * chi x)))) +
         drop(integral (:real^3) (\x. lift(g x * (kf x * (&1 - chi x))))) /\
         abs(drop(integral (:real^3) (\x. lift(g x * (kf x * (&1 - chi x)))))) <=
         eta * G1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real`; `\x. (kf:real^3->real) x * chi x`; `B:real`]
                NSR_L1_LINF_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real`; `\x. (kf:real^3->real) x * (&1 - chi x)`; `eta:real`]
                NSR_L1_LINF_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM DROP_ADD] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`\x. lift((g:real^3->real) x * (kf x * chi x))`;
                   `\x. lift((g:real^3->real) x * (kf x * (&1 - chi x)))`;
                   `(:real^3)`] INTEGRAL_ADD) THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_ADD] THEN GEN_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `eta * drop(integral (:real^3) (\x. lift(abs((g:real^3->real) x))))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

let NSR_PID_ETA_ARITH = prove
 (`!e G1. &0 < e
          ==> &0 < e / (&4 * (abs G1 + &1)) /\
              e / (&4 * (abs G1 + &1)) * abs G1 <= e / &4`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `e / (&4 * (abs G1 + &1)) * abs G1 =
                (e / &4) * (abs G1 / (abs G1 + &1))` SUBST1_TAC THENL
   [MP_TAC(SPEC `G1:real` REAL_ABS_POS) THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs G1 + &1` ASSUME_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC);;

(* Continuity of the pairing with a continuous function that is small at    *)
(* infinity, for a slab-continuous stress with uniformly bounded L1 norm.   *)
let NSR_PID_TAIL_CONT = prove
 (`!tmax (G:real^3->real->real) G1 (kf:real^3->real).
     (\z. lift(G (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     (!t. &0 <= t /\ t <= tmax
          ==> (\x. lift(G x t)) absolutely_integrable_on (:real^3) /\
              drop(integral (:real^3) (\x. lift(abs(G x t)))) <= G1) /\
     (\x. lift(kf x)) continuous_on (:real^3) /\
     (!e. &0 < e ==> ?rho. !y. rho <= norm y ==> abs(kf y) <= e)
     ==> (\t. drop(integral (:real^3) (\x. lift(G x t * kf x))))
         real_continuous_on real_interval[&0,tmax]`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec")))) THEN
  REWRITE_TAC[real_continuous_on; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `t0:real` THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `G1:real` o MATCH_MP NSR_PID_ETA_ARITH) THEN
  REMOVE_THEN "dec" (MP_TAC o SPEC `e / (&4 * (abs G1 + &1))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `rho:real`)] THEN
  MP_TAC(SPEC `abs rho + &1` NSR_KERN_CUT_BASIC) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(\x. lift(nsr_cut (abs rho + &1) x)) continuous_on (:real^3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift((kf:real^3->real) x * nsr_cut (abs rho + &1) x)) continuous_on (:real^3) /\
    (\x. lift(kf x * (&1 - nsr_cut (abs rho + &1) x))) continuous_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_REWRITE_TAC[o_DEF; LIFT_SUB] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[CONTINUOUS_ON_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. abs((kf:real^3->real) x * (&1 - nsr_cut (abs rho + &1) x)) <=
        e / (&4 * (abs G1 + &1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `norm(x:real^3) <= abs rho + &1` THENL
     [ASM_SIMP_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_ABS_0; REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ASM_MESON_TAC[REAL_ARITH `!a. &0 <= a /\ a <= &1 ==> abs(&1 - a) <= &1`]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. (kf:real^3->real) x * nsr_cut (abs rho + &1) x`;
                 `&2 * (abs rho + &1)`] NSR_KERN_BOUNDED_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    SUBGOAL_THEN `nsr_cut (abs rho + &1) (x:real^3) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:real^3->real->real`;
                 `\x. (kf:real^3->real) x * nsr_cut (abs rho + &1) x`;
                 `tmax:real`; `&2 * (abs rho + &1)`] NSR_PID_SLAB_PAIRING_CONT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    SUBGOAL_THEN `nsr_cut (abs rho + &1) (x:real^3) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[real_continuous_on; IN_REAL_INTERVAL] THEN
  DISCH_THEN(MP_TAC o SPEC `t0:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x. (G:real^3->real->real) x t`; `kf:real^3->real`;
                 `nsr_cut (abs rho + &1)`; `e / (&4 * (abs G1 + &1))`;
                 `G1:real`; `B:real`] NSR_PID_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE]; REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`\x. (G:real^3->real->real) x t0`; `kf:real^3->real`;
                 `nsr_cut (abs rho + &1)`; `e / (&4 * (abs G1 + &1))`;
                 `G1:real`; `B:real`] NSR_PID_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE]; REWRITE_TAC[] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `e / (&4 * (abs G1 + &1)) * G1 <= e / (&4 * (abs G1 + &1)) * abs G1`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NSR_PID_DECAY_EVENTUALLY = prove
 (`!(kf:real^3->real) A r.
     (!y. r <= norm y /\ ~(y = vec 0) ==> abs(kf y) <= A / norm y pow 2)
     ==> !e. &0 < e ==> ?rho. !y. rho <= norm y ==> abs(kf y) <= e`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `abs r + &1 + abs A / e` THEN
  X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= abs A / e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= norm(y:real^3)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(y:real^3 = vec 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[NORM_0]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A / norm(y:real^3) pow 2` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(y:real^3) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `abs A <= e * norm(y:real^3)` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs A = e * (abs A / e)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `e * norm(y:real^3) <= e * norm y pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NSR_RPAIR_CONTINUOUS = prove
 (`!tmax (g:num->num->real^3->real->real) G1 (psi:real^3->real^1).
     (!i j. (\z. lift(g i j (fstcart z) (drop(sndcart z)))) continuous_on
              {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}) /\
     (!t i j. &0 <= t /\ t <= tmax
              ==> (\x. lift(g i j x t)) absolutely_integrable_on (:real^3) /\
                  drop(integral (:real^3) (\x. lift(abs(g i j x t)))) <= G1) /\
     nsr_test psi
     ==> (\t. nsr_rpair (\i j x. g i j x t) psi) real_continuous_on real_interval[&0,tmax]`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  REWRITE_TAC[nsr_rpair] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`tmax:real`; `(g:num->num->real^3->real->real) i j`; `G1:real`;
                 `\x. drop(nsr_riesz i j (psi:real^3->real^1) x)`]
                NSR_PID_TAIL_CONT) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LIFT_DROP; ETA_AX; NSR_RZ_RIESZ_CONTINUOUS] THEN
  MP_TAC(ISPECL [`\y. drop(nsr_riesz i j (psi:real^3->real^1) y)`;
                 `&4 * nsr_c * drop(integral (:real^3)
                    (\x. lift(norm(partial_derivative j (psi:real^3->real^1) x))))`;
                 `&2 * r`] NSR_PID_DECAY_EVENTUALLY) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABS_DROP] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&4 * nsr_c * drop(integral (:real^3)
                (\x. lift(norm(partial_derivative j (psi:real^3->real^1) x)))) /
              norm(y:real^3) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSR_RIESZ_DECAY THEN EXISTS_TAC `r:real` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

print_string "NSR_PRESSURE_ID_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: ingredients of the pressure identification: the functional  *)
(* Lambda_t(Phi) = int pr(t) div Phi - rpair(g(t), div Phi) is continuous in *)
(* t, linear in Phi and kills Laplacians; the time-tested functional obeys  *)
(* the growth bound (steps P3-P4).                                          *)
(* ========================================================================= *)

let NSR_PID_DIV_VANISH = prove
 (`!(Phi:real^3->real^3) r.
     (!x. ~(Phi x = vec 0) ==> norm x <= r)
     ==> !x. r < norm x ==> nsr_div Phi x = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_div] THEN
  MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Phi:real^3->real^3`; `r:real`] NSR_PID_VANISH) THEN
  ASM_SIMP_TAC[VEC_COMPONENT]);;

let NSR_PID_DIVTEST = prove
 (`!(Phi:real^3->real^3). nsr_test Phi ==> nsr_test (\x. lift(nsr_div Phi x))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Phi:real^3->real^3)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(MATCH_MP NSR_PID_DIV_SMOOTH th))]);
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,r)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE; GSYM LIFT_NUM; LIFT_EQ] THEN
    MP_TAC(ISPECL [`Phi:real^3->real^3`; `r:real`] NSR_PID_DIV_VANISH) THEN
    ASM_SIMP_TAC[]]);;

(* Continuity of t |-> Lambda_t(Phi) on [0,tmax].                            *)
let NSR_PID_LAM_CONT = prove
 (`!tmax (pr:real^3->real->real) (g:num->num->real^3->real->real) G1
      (Phi:real^3->real^3).
     (\z. lift(pr (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     (!i j. (\z. lift(g i j (fstcart z) (drop(sndcart z)))) continuous_on
              {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}) /\
     (!t i j. &0 <= t /\ t <= tmax
              ==> (\x. lift(g i j x t)) absolutely_integrable_on (:real^3) /\
                  drop(integral (:real^3) (\x. lift(abs(g i j x t)))) <= G1) /\
     nsr_test Phi
     ==> (\t. drop(integral (:real^3) (\x. lift(pr x t * nsr_div Phi x))) -
              nsr_rpair (\i j x. g i j x t) (\x. lift(nsr_div Phi x)))
         real_continuous_on real_interval[&0,tmax]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
                MATCH_MP NSR_PID_TEST_RADIUS) THEN
    MATCH_MP_TAC NSR_PID_SLAB_PAIRING_CONT THEN EXISTS_TAC `r + &1` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NSR_PID_TEST_CONT THEN ASM_SIMP_TAC[NSR_PID_DIVTEST];
      MP_TAC(ISPECL [`Phi:real^3->real^3`; `r:real`] NSR_PID_DIV_VANISH) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:real^3` THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NSR_RPAIR_CONTINUOUS THEN EXISTS_TAC `G1:real` THEN
    ASM_SIMP_TAC[NSR_PID_DIVTEST]]);;

(* Linearity of div, of the pressure pairing and of the Riesz pairing.       *)
let NSR_PID_DIV_LIN = prove
 (`!(Phi:real^3->real^3) Psi a b x.
     smooth_map_on (:real^3) Phi /\ smooth_map_on (:real^3) Psi
     ==> nsr_div (\x. a % Phi x + b % Psi x) x = a * nsr_div Phi x + b * nsr_div Psi x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_div] THEN
  ASM_SIMP_TAC[NSR_PID_LINCOMB_PD] THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[SUM_ADD_NUMSEG; SUM_LMUL]);;

let NSR_PID_PRESS_ABSINT = prove
 (`!(p:real^3->real) (Phi:real^3->real^3).
     (\x. lift(p x)) continuous_on (:real^3) /\ nsr_test Phi
     ==> (\x. lift(p x * nsr_div Phi x)) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_PID_TEST_RADIUS) THEN
  MATCH_MP_TAC NSR_PID_CS_ABSINT THEN EXISTS_TAC `r:real` THEN CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NSR_PID_TEST_CONT THEN
    ASM_SIMP_TAC[NSR_PID_DIVTEST];
    MP_TAC(ISPECL [`Phi:real^3->real^3`; `r:real`] NSR_PID_DIV_VANISH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `x:real^3` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE; GSYM LIFT_NUM; LIFT_EQ] THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO]]);;

let NSR_PID_PRESS_LIN = prove
 (`!(p:real^3->real) (Phi:real^3->real^3) Psi a b.
     (\x. lift(p x)) continuous_on (:real^3) /\ nsr_test Phi /\ nsr_test Psi
     ==> drop(integral (:real^3) (\x. lift(p x * nsr_div (\x. a % Phi x + b % Psi x) x))) =
         a * drop(integral (:real^3) (\x. lift(p x * nsr_div Phi x))) +
         b * drop(integral (:real^3) (\x. lift(p x * nsr_div Psi x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Phi:real^3->real^3) /\
                smooth_map_on (:real^3) (Psi:real^3->real^3)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift((p:real^3->real) x * nsr_div (\x. a % Phi x + b % Psi x) x)) =
    (\x. a % lift(p x * nsr_div (Phi:real^3->real^3) x) +
         b % lift(p x * nsr_div (Psi:real^3->real^3) x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
    ASM_SIMP_TAC[NSR_PID_DIV_LIN] THEN
    REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift((p:real^3->real) x * nsr_div (Phi:real^3->real^3) x)) integrable_on (:real^3) /\
    (\x. lift((p:real^3->real) x * nsr_div (Psi:real^3->real^3) x)) integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_PID_PRESS_ABSINT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_CMUL; INTEGRABLE_CMUL; DROP_ADD; DROP_CMUL]);;

let NSR_PID_RIESZ_BOUND = prove
 (`!i j (phi:real^3->real^1).
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi
     ==> nsr_riesz i j phi continuous_on (:real^3) /\
         ?B. !y. abs(drop(nsr_riesz i j phi y)) <= B`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NSR_RZ_RIESZ_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC NSR_RIESZ_SUP THEN DISCH_THEN(X_CHOOSE_THEN `CR:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `partial_derivative j (phi:real^3->real^1)` NSR_PID_TEST_BOUNDED) THEN
  ASM_SIMP_TAC[NSR_PID_TEST_PARTIAL] THEN
  DISCH_THEN(X_CHOOSE_TAC `B0:real`) THEN
  EXISTS_TAC `CR * (B0 + lnorm (:real^3) (&2) (partial_derivative j (phi:real^3->real^1)))` THEN
  X_GEN_TAC `y:real^3` THEN REWRITE_TAC[ABS_DROP; nsr_riesz] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL]);;

let NSR_PID_RIESZ_PAIR_ABSINT = prove
 (`!(G:real^3->real) i j (phi:real^3->real^1).
     (\x. lift(G x)) absolutely_integrable_on (:real^3) /\
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi
     ==> (\x. lift(G x * drop(nsr_riesz i j phi x))) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`i:num`; `j:num`; `phi:real^3->real^1`] NSR_PID_RIESZ_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `B:real`)) THEN
  MP_TAC(ISPECL [`G:real^3->real`; `\x. drop(nsr_riesz i j (phi:real^3->real^1) x)`;
                 `B:real`] NSR_L1_LINF_PAIRING) THEN
  ASM_SIMP_TAC[LIFT_DROP; ETA_AX]);;

let NSR_PID_RPAIR_LIN = prove
 (`!(G:num->num->real^3->real) (phi:real^3->real^1) psi a b.
     (!i j. (\x. lift(G i j x)) absolutely_integrable_on (:real^3)) /\
     nsr_test phi /\ nsr_test psi
     ==> nsr_rpair G (\x. a % phi x + b % psi x) =
         a * nsr_rpair G phi + b * nsr_rpair G psi`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nsr_rpair; GSYM SUM_LMUL; GSYM SUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x. lift((G:num->num->real^3->real) i j x *
              drop(nsr_riesz i j (\x. a % phi x + b % psi x) x))) =
    (\x. a % lift(G i j x * drop(nsr_riesz i j (phi:real^3->real^1) x)) +
         b % lift(G i j x * drop(nsr_riesz i j (psi:real^3->real^1) x)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[NSR_RZ_RIESZ_LINEAR] THEN
    REWRITE_TAC[FUN_EQ_THM; DROP_ADD; DROP_CMUL] THEN GEN_TAC THEN
    REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift((G:num->num->real^3->real) i j x *
              drop(nsr_riesz i j (phi:real^3->real^1) x))) integrable_on (:real^3) /\
    (\x. lift((G:num->num->real^3->real) i j x *
              drop(nsr_riesz i j (psi:real^3->real^1) x))) integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_PID_RIESZ_PAIR_ABSINT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_CMUL; INTEGRABLE_CMUL; DROP_ADD; DROP_CMUL]);;

(* div Lap = Lap div on test fields.                                         *)
let NSR_PID_DIV_LAP = prove
 (`!(Psi:real^3->real^3) x.
     nsr_test Psi
     ==> nsr_div (nsr_lap Psi) x = drop(nsr_lap (\y. lift(nsr_div Psi y)) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Psi:real^3->real^3)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT2 o MATCH_MP NSR_PID_DIV_SMOOTH) THEN
  SUBGOAL_THEN
   `drop(nsr_lap (\y. lift(nsr_div (Psi:real^3->real^3) y)) x) =
    sum(1..3) (\j. sum(1..3) (\i.
      partial_derivative j (partial_derivative j (partial_derivative i Psi)) x$i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[NSR_EW_DROP_LAP] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `partial_derivative j (\y. lift(nsr_div (Psi:real^3->real^3) y)) =
      (\y. vsum(1..3) (\i. lift(partial_derivative j (partial_derivative i Psi) y$i)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`j:num`;
                   `\i y. lift(partial_derivative j
                                (partial_derivative i (Psi:real^3->real^3)) y$i)`;
                   `1..3`; `x:real^3`] PARTIAL_DERIVATIVE_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN REWRITE_TAC[OPEN_UNIV; ETA_AX] THEN
      REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN REWRITE_TAC[OPEN_UNIV]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[DROP_VSUM; o_DEF] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`j:num`; `i:num`;
                   `partial_derivative j (partial_derivative i (Psi:real^3->real^3))`;
                   `x:real^3`] PARTIAL_DERIVATIVE_COMPONENT) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN REWRITE_TAC[OPEN_UNIV]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP]];
    ALL_TAC] THEN
  REWRITE_TAC[nsr_div; NSR_PID_LAP_EQ] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> partial_derivative i
              (\x. vsum(1..3) (\j. partial_derivative j
                                     (partial_derivative j (Psi:real^3->real^3)) x)) x$i =
            sum(1..3) (\j. partial_derivative j
                             (partial_derivative j (partial_derivative i Psi)) x$i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`i:num`;
                   `\j. partial_derivative j (partial_derivative j (Psi:real^3->real^3))`;
                   `1..3`; `x:real^3`] PARTIAL_DERIVATIVE_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN REWRITE_TAC[OPEN_UNIV]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VSUM_COMPONENT] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`Psi:real^3->real^3`; `j:num`; `i:num`] NSR_PID_SMOOTH_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`partial_derivative j (Psi:real^3->real^3)`; `i:num`; `j:num`]
                  NSR_PID_SMOOTH_SYM) THEN
    ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `sum(1..3) (\i. sum(1..3) (\j.
     partial_derivative j (partial_derivative j
       (partial_derivative i (Psi:real^3->real^3))) x$i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[];
    GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN REWRITE_TAC[]]);;

(* Lambda_t kills Laplacians of test fields, by the harmonic step.           *)
let NSR_PID_LAM_LAP = prove
 (`!nu tmax (w:real^3->real->real^3) (pr:real^3->real->real)
      (g:num->num->real^3->real->real) t (Psi:real^3->real^3).
     &0 < tmax /\ nsr_weak_div tmax w /\ nsr_weak_ns nu tmax w pr g /\
     (!t i j. &0 <= t /\ t <= tmax
              ==> (\x. lift(g i j x t)) absolutely_integrable_on (:real^3)) /\
     (!t. &0 <= t /\ t <= tmax ==> (\x. lift(pr x t)) continuous_on (:real^3)) /\
     (!t. &0 <= t /\ t <= tmax ==> (\x. w x t) IN lspace (:real^3) (&2)) /\
     &0 <= t /\ t <= tmax /\ nsr_test Psi
     ==> drop(integral (:real^3) (\x. lift(pr x t * nsr_div (nsr_lap Psi) x))) =
         nsr_rpair (\i j x. g i j x t) (\x. lift(nsr_div (nsr_lap Psi) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NSR_PID_DIV_LAP] THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  MP_TAC(ISPECL [`nu:real`; `tmax:real`; `w:real^3->real->real^3`;
                 `pr:real^3->real->real`; `g:num->num->real^3->real->real`]
                NSR_HARMONIC_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NSR_PID_DIVTEST]);;

print_string "NSR_PRESSURE_ID_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: the growth bound of the time-tested functional (step P4):   *)
(* spatial bounds of the stress, viscous and Riesz terms, the abstract time *)
(* integration by parts with one-sided derivatives at 0 and tmax, and the   *)
(* coefficient arithmetic.                                                  *)
(* ========================================================================= *)

let NSR_PID_SUM9_BOUND = prove
 (`!(x:num->num->real) c.
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> abs(x i j) <= c)
     ==> abs(sum(1..3) (\i. sum(1..3) (\j. x i j))) <= &9 * c`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MAP_EVERY (fun i -> MAP_EVERY (fun j ->
      MP_TAC(SPECL [mk_small_numeral i; mk_small_numeral j] th)) [1;2;3]) [1;2;3]) THEN
  REWRITE_TAC[ARITH; SUM_3; GSYM REAL_BOUNDS_LE] THEN REAL_ARITH_TAC);;

let NSR_PID_LNORM_PD_L2GRAD = prove
 (`!(phi:real^3->real^1) j.
     nsr_test phi /\ 1 <= j /\ j <= 3
     ==> partial_derivative j phi IN lspace (:real^3) (&2) /\
         &0 <= lnorm (:real^3) (&2) (partial_derivative j phi) /\
         lnorm (:real^3) (&2) (partial_derivative j phi) <= nsr_l2grad phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. partial_derivative k (phi:real^3->real^1) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
    REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
    MP_TAC(ISPECL [`phi:real^3->real^1`; `k:num`] NSR_PID_TEST_PARTIAL) THEN
    ASM_SIMP_TAC[NSR_PID_TEST_CONT; nsr_test];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (\x. lift(norm(partial_derivative k (phi:real^3->real^1) x) pow 2))
        integrable_on (:real^3)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN SIMP_TAC[lspace; IN_ELIM_THM; RPOW_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LNORM_POS_LE] THEN
  REWRITE_TAC[lnorm; nsr_l2grad; nsr_gradsq; RPOW_POW] THEN
  SUBGOAL_THEN `inv(&2) = &1 / &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= drop(integral (:real^3)
                 (\x. lift(norm(partial_derivative j (phi:real^3->real^1) x) pow 2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_SQRT] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
  MATCH_MP_TAC INTEGRAL_DROP_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`\k x. norm(partial_derivative k (phi:real^3->real^1) x) pow 2`; `3`]
     NSR_EW_INTEGRAL_SUM)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP; SUM_3] THEN
  MAP_EVERY (fun k -> MP_TAC(SPEC
    (subst [mk_small_numeral k,`k:num`]
       `norm(partial_derivative k (phi:real^3->real^1) x)`) REAL_LE_POW_2)) [1;2;3] THEN
  SUBGOAL_THEN `j = 1 \/ j = 2 \/ j = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The stress pairing with grad Psi.                                         *)
let NSR_PID_SBOUND = prove
 (`!(G:num->num->real^3->real) G1 (Psi:real^3->real^3) b0.
     (!i j. (\x. lift(G i j x)) absolutely_integrable_on (:real^3) /\
            drop(integral (:real^3) (\x. lift(abs(G i j x)))) <= G1) /\
     nsr_test Psi /\
     (!x j. 1 <= j /\ j <= 3 ==> norm(partial_derivative j Psi x) <= b0)
     ==> abs(sum(1..3) (\i. sum(1..3) (\j.
           drop(integral (:real^3)
             (\x. lift(G i j x * partial_derivative j Psi x$i)))))) <= &9 * (b0 * G1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= b0` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS; LE_REFL; ARITH_RULE `1 <= 3`];
    ALL_TAC] THEN
  MATCH_MP_TAC NSR_PID_SUM9_BOUND THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(G:num->num->real^3->real) i j`;
                 `\x. partial_derivative j (Psi:real^3->real^3) x$i`; `b0:real`]
                NSR_L1_LINF_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN REWRITE_TAC[OPEN_UNIV; ETA_AX] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN REWRITE_TAC[OPEN_UNIV] THEN
      ASM_MESON_TAC[nsr_test];
      X_GEN_TAC `x:real^3` THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(partial_derivative j (Psi:real^3->real^3) x)` THEN
      REWRITE_TAC[COMPONENT_LE_NORM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `b0 * drop(integral (:real^3)
                   (\x. lift(abs((G:num->num->real^3->real) i j x))))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]);;

(* The Riesz pairing with div Psi.                                           *)
let NSR_PID_RPBOUND = prove
 (`!(G:num->num->real^3->real) G1 (Psi:real^3->real^3) b1 CR.
     (!i j. (\x. lift(G i j x)) absolutely_integrable_on (:real^3) /\
            drop(integral (:real^3) (\x. lift(abs(G i j x)))) <= G1) /\
     nsr_test Psi /\
     (!x k. 1 <= k /\ k <= 3
            ==> norm(partial_derivative k (\y. lift(nsr_div Psi y)) x) <= b1) /\
     &0 < CR /\
     (!e i j (phi:real^3->real^1) B y.
         &0 <= e /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi /\
         (!x. norm(partial_derivative j phi x) <= B)
         ==> norm(nsr_conv (nsr_D e i) (partial_derivative j phi) y) <=
             CR * (B + lnorm (:real^3) (&2) (partial_derivative j phi)))
     ==> abs(nsr_rpair G (\x. lift(nsr_div Psi x))) <=
         &9 * ((CR * (b1 + nsr_l2grad (\y. lift(nsr_div Psi y)))) * G1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NSR_PID_DIVTEST) THEN
  SUBGOAL_THEN `&0 <= b1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS; LE_REFL; ARITH_RULE `1 <= 3`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. lift(nsr_div (Psi:real^3->real^3) y)`; `1`]
                NSR_PID_LNORM_PD_L2GRAD) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= CR * (b1 + nsr_l2grad (\y. lift(nsr_div (Psi:real^3->real^3) y)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[nsr_rpair] THEN MATCH_MP_TAC NSR_PID_SUM9_BOUND THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`i:num`; `j:num`; `\x. lift(nsr_div (Psi:real^3->real^3) x)`]
                NSR_PID_RIESZ_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`(G:num->num->real^3->real) i j`;
                 `\x. drop(nsr_riesz i j (\x. lift(nsr_div (Psi:real^3->real^3) x)) x)`;
                 `CR * (b1 + nsr_l2grad (\y. lift(nsr_div (Psi:real^3->real^3) y)))`]
                NSR_L1_LINF_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX; LIFT_DROP] THEN X_GEN_TAC `y:real^3` THEN
    REWRITE_TAC[ABS_DROP; nsr_riesz] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `CR * (b1 + lnorm (:real^3) (&2)
                 (partial_derivative j (\x. lift(nsr_div (Psi:real^3->real^3) x))))` THEN
    CONJ_TAC THENL
     [USE_THEN "sup" MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_LADD] THEN
      MP_TAC(ISPECL [`\x. lift(nsr_div (Psi:real^3->real^3) x)`; `j:num`]
                    NSR_PID_LNORM_PD_L2GRAD) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(CR * (b1 + nsr_l2grad (\y. lift(nsr_div (Psi:real^3->real^3) y)))) *
              drop(integral (:real^3) (\x. lift(abs((G:num->num->real^3->real) i j x))))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]);;

(* Bounded on a compact interval.                                            *)
let NSR_PID_RCONT_BOUND = prove
 (`!(f:real->real) a b.
     f real_continuous_on real_interval[a,b]
     ==> ?B. !t. t IN real_interval[a,b] ==> abs(f t) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `real_interval[a,b]`] REAL_COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[REAL_COMPACT_INTERVAL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[REAL_BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]);;

(* The time integration by parts: int a (Dt f) = - int a' f, with one-sided  *)
(* derivatives at the ends, and the resulting bound.                        *)
let NSR_PID_TIME_ESTIMATE = prove
 (`!(lamf:real->real) (f:real->real) (dd:real->real) (ee:real->real) (a:real->real)
    a' tmax A0 A1 F0 E0.
     &0 < tmax /\
     lamf real_continuous_on real_interval[&0,tmax] /\
     (!t. t IN real_interval[&0,tmax]
          ==> (f has_real_derivative dd t) (atreal t within real_interval[&0,tmax])) /\
     (!t. t IN real_interval[&0,tmax]
          ==> (a has_real_derivative a' t) (atreal t within real_interval[&0,tmax])) /\
     a' real_continuous_on real_interval[&0,tmax] /\ a(&0) = &0 /\ a tmax = &0 /\
     (!t. t IN real_interval[&0,tmax] ==> lamf t = dd t - ee t) /\
     (!t. t IN real_interval[&0,tmax]
          ==> abs(f t) <= F0 /\ abs(ee t) <= E0 /\ abs(a t) <= A0 /\ abs(a' t) <= A1)
     ==> abs(real_integral (real_interval[&0,tmax]) (\t. a t * lamf t)) <=
         tmax * (A1 * F0 + A0 * E0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2 (LABEL_TAC "ad")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "bd"))))))))) THEN
  SUBGOAL_THEN `&0 <= A0 /\ &0 <= A1 /\ &0 <= F0 /\ &0 <= E0` STRIP_ASSUME_TAC THENL
   [USE_THEN "bd" (MP_TAC o SPEC `&0`) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a real_continuous_on real_interval[&0,tmax] /\
                f real_continuous_on real_interval[&0,tmax]`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN CONJ_TAC THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. (a:real->real) t * f t`;
                 `\t. (a:real->real) t * dd t + a' t * f t`; `&0`; `tmax:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_WITHIN THEN
    CONJ_TAC THENL
     [USE_THEN "ad" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "fd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_REFL] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(\t. a' t * (f:real->real) t) real_integrable_on real_interval[&0,tmax] /\
                (\t. (a:real->real) t * lamf t) real_integrable_on real_interval[&0,tmax]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. (a:real->real) t * dd t) real_integrable_on real_interval[&0,tmax] /\
    real_integral (real_interval[&0,tmax]) (\t. a t * dd t) =
    --real_integral (real_interval[&0,tmax]) (\t. a' t * (f:real->real) t)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(\t. (a:real->real) t * dd t) =
                  (\t. (a t * dd t + a' t * f t) - a' t * (f:real->real) t)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(\t. (a:real->real) t * dd t + a' t * f t)
                  real_integrable_on real_interval[&0,tmax] /\
                  real_integral (real_interval[&0,tmax])
                    (\t. (a:real->real) t * dd t + a' t * f t) = &0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[];
        MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRABLE_SUB; REAL_INTEGRAL_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. (a:real->real) t * ee t) real_integrable_on real_interval[&0,tmax] /\
    real_integral (real_interval[&0,tmax]) (\t. a t * lamf t) =
    real_integral (real_interval[&0,tmax]) (\t. a t * dd t) -
    real_integral (real_interval[&0,tmax]) (\t. a t * ee t)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!t. t IN real_interval[&0,tmax]
                      ==> (a:real->real) t * dd t - a t * lamf t = a t * ee t`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "eq" (fun th -> ASM_SIMP_TAC[th]) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(\t. (a:real->real) t * ee t) real_integrable_on real_interval[&0,tmax]`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN
      EXISTS_TAC `\t. (a:real->real) t * dd t - a t * lamf t` THEN
      ASM_SIMP_TAC[REAL_INTEGRABLE_SUB];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,tmax])
                  (\t. (a:real->real) t * dd t - a t * ee t)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "eq" (fun th -> ASM_SIMP_TAC[th]) THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_INTEGRAL_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(real_integral (real_interval[&0,tmax]) (\t. a' t * (f:real->real) t)) <=
    (A1 * F0) * (tmax - &0) /\
    abs(real_integral (real_interval[&0,tmax]) (\t. (a:real->real) t * ee t)) <=
    (A0 * E0) * (tmax - &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THENL
     [EXISTS_TAC `\t. a' t * (f:real->real) t`;
      EXISTS_TAC `\t. (a:real->real) t * ee t`] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; GSYM HAS_REAL_INTEGRAL_INTEGRAL; REAL_LT_IMP_LE] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Coefficient arithmetic for the growth constant.                           *)
let NSR_PID_COEF_ARITH = prove
 (`!tmax A0 A1 m G1 nu CR x1 b0 b1 x4 x5.
     &0 <= tmax /\ &0 <= A0 /\ &0 <= A1 /\ &0 <= m /\ &0 <= G1 /\ &0 <= CR /\
     &0 <= x1 /\ &0 <= b0 /\ &0 <= b1 /\ &0 <= x4 /\ &0 <= x5
     ==> tmax * (A1 * (m * x1) +
                 A0 * (&9 * (b0 * G1) + abs nu * (m * x4) +
                       &9 * ((CR * (b1 + x5)) * G1))) <=
         (tmax * ((A1 + A0) * (m + &9 * G1 + abs nu * m + &9 * CR * G1))) *
         (x1 + b0 + b1 + x4 + x5)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = m + &9 * G1 + abs nu * m + &9 * CR * G1` THEN
  SUBGOAL_THEN `&0 <= abs nu * m /\ &0 <= &9 * G1 /\ &0 <= &9 * CR * G1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `A1 * m <= (A1 + A0) * Q /\ A0 * (&9 * G1) <= (A1 + A0) * Q /\
    A0 * (abs nu * m) <= (A1 + A0) * Q /\ A0 * (&9 * CR * G1) <= (A1 + A0) * Q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    EXPAND_TAC "Q" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `K = (A1 + A0) * Q` THEN
  SUBGOAL_THEN
   `tmax * ((A1 * m) * x1) <= tmax * (K * x1) /\
    tmax * ((A0 * (&9 * G1)) * b0) <= tmax * (K * b0) /\
    tmax * ((A0 * (abs nu * m)) * x4) <= tmax * (K * x4) /\
    tmax * ((A0 * (&9 * CR * G1)) * b1) <= tmax * (K * b1) /\
    tmax * ((A0 * (&9 * CR * G1)) * x5) <= tmax * (K * x5)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NSR_PRESSURE_ID_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: the time-tested functional T_a(Psi) = int_0^tmax a(t)        *)
(* Lambda_t(Psi) dt is linear, kills Laplacians and obeys the growth bound; *)
(* by NSR_HARMONIC_FUNCTIONAL_ZERO it vanishes, and by                       *)
(* NSR_FUNDAMENTAL_LEMMA_1D Lambda_t(Phi) = 0 at every t in [0,tmax]:        *)
(* the target NSR_PRESSURE_IDENTIFICATION.                                   *)
(* ========================================================================= *)

let NSR_PID_GROWTH_TA = prove
 (`!nu tmax (w:real^3->real->real^3) (pr:real^3->real->real)
      (g:num->num->real^3->real->real) m G1 CR (a:real->real) a' A0 A1
      (Psi:real^3->real^3) b0 b1.
     &0 < tmax /\
     (\z. lift(pr (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     (!i j. (\z. lift(g i j (fstcart z) (drop(sndcart z)))) continuous_on
              {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}) /\
     (!t. &0 <= t /\ t <= tmax
          ==> (\x. w x t) IN lspace (:real^3) (&2) /\
              lnorm (:real^3) (&2) (\x. w x t) <= m) /\
     (!t i j. &0 <= t /\ t <= tmax
              ==> (\x. lift(g i j x t)) absolutely_integrable_on (:real^3) /\
                  drop(integral (:real^3) (\x. lift(abs(g i j x t)))) <= G1) /\
     nsr_weak_ns nu tmax w pr g /\
     &0 < CR /\
     (!e i j (phi:real^3->real^1) B y.
         &0 <= e /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi /\
         (!x. norm(partial_derivative j phi x) <= B)
         ==> norm(nsr_conv (nsr_D e i) (partial_derivative j phi) y) <=
             CR * (B + lnorm (:real^3) (&2) (partial_derivative j phi))) /\
     (!t. t IN real_interval[&0,tmax]
          ==> (a has_real_derivative a' t) (atreal t within real_interval[&0,tmax])) /\
     a' real_continuous_on real_interval[&0,tmax] /\ a(&0) = &0 /\ a tmax = &0 /\
     (!t. t IN real_interval[&0,tmax] ==> abs(a t) <= A0 /\ abs(a' t) <= A1) /\
     nsr_test Psi /\
     (!x j. 1 <= j /\ j <= 3 ==> norm(partial_derivative j Psi x) <= b0) /\
     (!x k. 1 <= k /\ k <= 3
            ==> norm(partial_derivative k (\y. lift(nsr_div Psi y)) x) <= b1)
     ==> abs(real_integral (real_interval[&0,tmax])
               (\t. a t * (drop(integral (:real^3)
                                 (\x. lift(pr x t * nsr_div Psi x))) -
                           nsr_rpair (\i j x. g i j x t) (\x. lift(nsr_div Psi x))))) <=
         tmax * (A1 * (m * lnorm (:real^3) (&2) Psi) +
                 A0 * (&9 * (b0 * G1) +
                       abs nu * (m * lnorm (:real^3) (&2) (nsr_lap Psi)) +
                       &9 * ((CR * (b1 + nsr_l2grad (\y. lift(nsr_div Psi y)))) * G1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Psi:real^3->real^3) IN lspace (:real^3) (&2) /\
                nsr_lap Psi IN lspace (:real^3) (&2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
    REWRITE_TAC[REAL_ARITH `&0 < &2`] THENL
     [ASM_MESON_TAC[NSR_PID_TEST_CONT; nsr_test];
      MP_TAC(ISPEC `Psi:real^3->real^3` NSR_PID_LAP_TEST) THEN
      ASM_SIMP_TAC[NSR_PID_TEST_CONT; nsr_test]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= lnorm (:real^3) (&2) (Psi:real^3->real^3) /\
    &0 <= lnorm (:real^3) (&2) (nsr_lap Psi)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LNORM_POS_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* continuity of Lambda *)
  SUBGOAL_THEN
   `(\t. drop(integral (:real^3) (\x. lift(pr x t * nsr_div (Psi:real^3->real^3) x))) -
         nsr_rpair (\i j x. (g:num->num->real^3->real->real) i j x t)
                   (\x. lift(nsr_div Psi x)))
    real_continuous_on real_interval[&0,tmax]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_PID_LAM_CONT THEN EXISTS_TAC `G1:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the weak momentum equation tested with Psi *)
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,tmax]
        ==> ((\s. drop(integral (:real^3)
                     (\x. lift((w:real^3->real->real^3) x s dot Psi x))))
             has_real_derivative
             (drop(integral (:real^3) (\x. lift(pr x t * nsr_div (Psi:real^3->real^3) x))) +
              sum(1..3) (\i. sum(1..3) (\j.
                drop(integral (:real^3)
                  (\x. lift((g:num->num->real^3->real->real) i j x t *
                            partial_derivative j Psi x$i))))) +
              nu * drop(integral (:real^3) (\x. lift(w x t dot nsr_lap Psi x)))))
            (atreal t within real_interval[&0,tmax])`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    UNDISCH_TAC `nsr_weak_ns nu tmax w pr g` THEN REWRITE_TAC[nsr_weak_ns] THEN
    DISCH_THEN(MP_TAC o SPECL [`Psi:real^3->real^3`; `t:real`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the bounds at each time *)
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,tmax]
        ==> abs(drop(integral (:real^3)
                  (\x. lift((w:real^3->real->real^3) x t dot Psi x)))) <=
            m * lnorm (:real^3) (&2) (Psi:real^3->real^3) /\
            abs(sum(1..3) (\i. sum(1..3) (\j.
                  drop(integral (:real^3)
                    (\x. lift((g:num->num->real^3->real->real) i j x t *
                              partial_derivative j Psi x$i))))) +
                nu * drop(integral (:real^3) (\x. lift(w x t dot nsr_lap Psi x))) +
                nsr_rpair (\i j x. g i j x t) (\x. lift(nsr_div Psi x))) <=
            &9 * (b0 * G1) +
            abs nu * (m * lnorm (:real^3) (&2) (nsr_lap Psi)) +
            &9 * ((CR * (b1 + nsr_l2grad (\y. lift(nsr_div Psi y)))) * G1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `!t. &0 <= t /\ t <= tmax
          ==> (\x. (w:real^3->real->real^3) x t) IN lspace (:real^3) (&2) /\
              lnorm (:real^3) (&2) (\x. w x t) <= m` THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `t:real` th) THEN ASSUME_TAC th) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`\x. (w:real^3->real->real^3) x t`; `Psi:real^3->real^3`]
                  NSR_CS_PAIRING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\x. (w:real^3->real->real^3) x t`; `nsr_lap (Psi:real^3->real^3)`]
                  NSR_CS_PAIRING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\i j x. (g:num->num->real^3->real->real) i j x t`; `G1:real`;
       `Psi:real^3->real^3`; `b0:real`] NSR_PID_SBOUND)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
      [`\i j x. (g:num->num->real^3->real->real) i j x t`; `G1:real`;
       `Psi:real^3->real^3`; `b1:real`; `CR:real`] NSR_PID_RPBOUND) THEN
    ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `lnorm (:real^3) (&2) (\x. (w:real^3->real->real^3) x t) *
      lnorm (:real^3) (&2) (Psi:real^3->real^3) <=
      m * lnorm (:real^3) (&2) Psi /\
      lnorm (:real^3) (&2) (\x. (w:real^3->real->real^3) x t) *
      lnorm (:real^3) (&2) (nsr_lap (Psi:real^3->real^3)) <=
      m * lnorm (:real^3) (&2) (nsr_lap Psi)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `abs(nu * drop(integral (:real^3)
                 (\x. lift((w:real^3->real->real^3) x t dot nsr_lap Psi x)))) <=
      abs nu * (m * lnorm (:real^3) (&2) (nsr_lap (Psi:real^3->real^3)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `lnorm (:real^3) (&2) (\x. (w:real^3->real->real^3) x t) *
                  lnorm (:real^3) (&2) (nsr_lap (Psi:real^3->real^3))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `lnorm (:real^3) (&2) (\x. (w:real^3->real->real^3) x t) *
                  lnorm (:real^3) (&2) (Psi:real^3->real^3)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs s <= a /\ abs v <= b /\ abs r <= c ==> abs(s + v + r) <= a + b + c`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NSR_PID_TIME_ESTIMATE THEN
  MAP_EVERY EXISTS_TAC
   [`\t. drop(integral (:real^3)
           (\x. lift((w:real^3->real->real^3) x t dot (Psi:real^3->real^3) x)))`;
    `\t. drop(integral (:real^3) (\x. lift(pr x t * nsr_div (Psi:real^3->real^3) x))) +
         sum(1..3) (\i. sum(1..3) (\j.
           drop(integral (:real^3)
             (\x. lift((g:num->num->real^3->real->real) i j x t *
                       partial_derivative j Psi x$i))))) +
         nu * drop(integral (:real^3)
                (\x. lift((w:real^3->real->real^3) x t dot nsr_lap Psi x)))`;
    `\t. sum(1..3) (\i. sum(1..3) (\j.
           drop(integral (:real^3)
             (\x. lift((g:num->num->real^3->real->real) i j x t *
                       partial_derivative j (Psi:real^3->real^3) x$i))))) +
         nu * drop(integral (:real^3)
                (\x. lift((w:real^3->real->real^3) x t dot nsr_lap Psi x))) +
         nsr_rpair (\i j x. g i j x t) (\x. lift(nsr_div Psi x))`;
    `a':real->real`] THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[]]);;

(* Linearity of the time-tested functional.                                  *)
let NSR_PID_TA_LIN = prove
 (`!tmax (pr:real^3->real->real) (g:num->num->real^3->real->real) G1 (a:real->real)
      (Phi:real^3->real^3) Psi al be.
     (\z. lift(pr (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     (!i j. (\z. lift(g i j (fstcart z) (drop(sndcart z)))) continuous_on
              {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}) /\
     (!t i j. &0 <= t /\ t <= tmax
              ==> (\x. lift(g i j x t)) absolutely_integrable_on (:real^3) /\
                  drop(integral (:real^3) (\x. lift(abs(g i j x t)))) <= G1) /\
     (!t. &0 <= t /\ t <= tmax ==> (\x. lift(pr x t)) continuous_on (:real^3)) /\
     a real_continuous_on real_interval[&0,tmax] /\ nsr_test Phi /\ nsr_test Psi
     ==> real_integral (real_interval[&0,tmax])
           (\t. a t * (drop(integral (:real^3)
                         (\x. lift(pr x t * nsr_div (\x. al % Phi x + be % Psi x) x))) -
                       nsr_rpair (\i j x. g i j x t)
                         (\x. lift(nsr_div (\x. al % Phi x + be % Psi x) x)))) =
         al * real_integral (real_interval[&0,tmax])
                (\t. a t * (drop(integral (:real^3) (\x. lift(pr x t * nsr_div Phi x))) -
                            nsr_rpair (\i j x. g i j x t) (\x. lift(nsr_div Phi x)))) +
         be * real_integral (real_interval[&0,tmax])
                (\t. a t * (drop(integral (:real^3) (\x. lift(pr x t * nsr_div Psi x))) -
                            nsr_rpair (\i j x. g i j x t) (\x. lift(nsr_div Psi x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Phi:real^3->real^3) /\
                smooth_map_on (:real^3) (Psi:real^3->real^3)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_div (\x. al % (Phi:real^3->real^3) x + be % Psi x) x)) =
    (\x. al % lift(nsr_div Phi x) + be % lift(nsr_div Psi x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
    ASM_SIMP_TAC[NSR_PID_DIV_LIN] THEN REWRITE_TAC[LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Xi. nsr_test Xi
         ==> (\t. (a:real->real) t *
                  (drop(integral (:real^3) (\x. lift(pr x t * nsr_div Xi x))) -
                   nsr_rpair (\i j x. (g:num->num->real^3->real->real) i j x t)
                     (\x. lift(nsr_div Xi x))))
             real_integrable_on real_interval[&0,tmax]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NSR_PID_LAM_CONT THEN EXISTS_TAC `G1:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `real_integral (real_interval[&0,tmax])
      (\t. al * ((a:real->real) t *
              (drop(integral (:real^3) (\x. lift(pr x t * nsr_div (Phi:real^3->real^3) x))) -
               nsr_rpair (\i j x. (g:num->num->real^3->real->real) i j x t)
                 (\x. lift(nsr_div Phi x)))) +
           be * (a t *
              (drop(integral (:real^3) (\x. lift(pr x t * nsr_div (Psi:real^3->real^3) x))) -
               nsr_rpair (\i j x. g i j x t) (\x. lift(nsr_div Psi x)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `t:real` THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\x. (pr:real^3->real->real) x t`; `Phi:real^3->real^3`;
                   `Psi:real^3->real^3`; `al:real`; `be:real`] NSR_PID_PRESS_LIN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\i j x. (g:num->num->real^3->real->real) i j x t`;
                   `\x. lift(nsr_div (Phi:real^3->real^3) x)`;
                   `\x. lift(nsr_div (Psi:real^3->real^3) x)`; `al:real`; `be:real`]
                  NSR_PID_RPAIR_LIN) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NSR_PID_DIVTEST]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL]);;

let NSR_PRESSURE_IDENTIFICATION = prove
 (`!nu tmax (w:real^3->real->real^3) (pr:real^3->real->real)
      (g:num->num->real^3->real->real) m G1.
     &0 < tmax /\
     (\z. w (fstcart z) (drop(sndcart z))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     (\z. lift(pr (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     (!i j. (\z. lift(g i j (fstcart z) (drop(sndcart z)))) continuous_on
              {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}) /\
     (!t. &0 <= t /\ t <= tmax
          ==> (\x. w x t) IN lspace (:real^3) (&2) /\
              lnorm (:real^3) (&2) (\x. w x t) <= m) /\
     (!t i j. &0 <= t /\ t <= tmax
              ==> (\x. lift(g i j x t)) absolutely_integrable_on (:real^3) /\
                  drop(integral (:real^3) (\x. lift(abs(g i j x t)))) <= G1) /\
     nsr_weak_div tmax w /\ nsr_weak_ns nu tmax w pr g
     ==> !t (Phi:real^3->real^3).
           &0 <= t /\ t <= tmax /\ nsr_test Phi
           ==> drop(integral (:real^3) (\x. lift(pr x t * nsr_div Phi x))) =
               nsr_rpair (\i j x. g i j x t) (\x. lift(nsr_div Phi x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wL2") (CONJUNCTS_THEN2 (LABEL_TAC "gL1")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `!t. &0 <= t /\ t <= tmax
        ==> (\x. lift((pr:real^3->real->real) x t)) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSPU_RCONT_CONTINUOUS_ON THEN
    MP_TAC(ISPECL [`pr:real^3->real->real`; `tmax:real`; `t:real`]
                  NSPU_STRIP_CONT_AT_TIME) THEN
    ASM_REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t i j. &0 <= t /\ t <= tmax
            ==> (\x. lift((g:num->num->real^3->real->real) i j x t))
                absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL [USE_THEN "gL1" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 <= t /\ t <= tmax
        ==> (\x. (w:real^3->real->real^3) x t) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL [USE_THEN "wL2" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= m` ASSUME_TAC THENL
   [USE_THEN "wL2" (MP_TAC o SPEC `&0`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[LNORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= G1` ASSUME_TAC THENL
   [USE_THEN "gL1" (MP_TAC o SPECL [`&0`; `1`; `1`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `drop(integral (:real^3)
                  (\x. lift(abs((g:num->num->real^3->real->real) 1 1 x (&0)))))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    REWRITE_TAC[LIFT_DROP; REAL_ABS_POS] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MP_TAC(ISPECL [`\x. lift((g:num->num->real^3->real->real) 1 1 x (&0))`;
                   `(:real^3)`] ABSOLUTELY_INTEGRABLE_NORM) THEN
    ASM_REWRITE_TAC[NORM_LIFT];
    ALL_TAC] THEN
  MP_TAC NSR_RIESZ_SUP THEN DISCH_THEN(X_CHOOSE_THEN `CR:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`t:real`; `Phi:real^3->real^3`] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  MP_TAC(ISPECL
   [`\t. drop(integral (:real^3)
           (\x. lift((pr:real^3->real->real) x t * nsr_div (Phi:real^3->real^3) x))) -
         nsr_rpair (\i j x. (g:num->num->real^3->real->real) i j x t)
                   (\x. lift(nsr_div Phi x))`;
    `tmax:real`] NSR_FUNDAMENTAL_LEMMA_1D) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSR_PID_LAM_CONT THEN EXISTS_TAC `G1:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:real->real`; `a':real->real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:real->real) real_continuous_on real_interval[&0,tmax]`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:real->real`; `&0`; `tmax:real`] NSR_PID_RCONT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `A0:real`) THEN
  MP_TAC(ISPECL [`a':real->real`; `&0`; `tmax:real`] NSR_PID_RCONT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `A1:real`) THEN
  SUBGOAL_THEN `&0 <= A0 /\ &0 <= A1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 IN real_interval[&0,tmax]` ASSUME_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\Psi. real_integral (real_interval[&0,tmax])
             (\t. (a:real->real) t *
                  (drop(integral (:real^3)
                     (\x. lift((pr:real^3->real->real) x t *
                               nsr_div (Psi:real^3->real^3) x))) -
                   nsr_rpair (\i j x. (g:num->num->real^3->real->real) i j x t)
                     (\x. lift(nsr_div Psi x))))`;
    `tmax * ((A1 + A0) * (m + &9 * G1 + abs nu * m + &9 * CR * G1))`]
   NSR_HARMONIC_FUNCTIONAL_ZERO) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `Phi:real^3->real^3`) THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`Phi1:real^3->real^3`; `Psi1:real^3->real^3`;
                         `al:real`; `be:real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NSR_PID_TA_LIN THEN EXISTS_TAC `G1:real` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `Psi1:real^3->real^3` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,tmax]) (\t. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`nu:real`; `tmax:real`; `w:real^3->real->real^3`;
                   `pr:real^3->real->real`; `g:num->num->real^3->real->real`;
                   `s:real`; `Psi1:real^3->real^3`] NSR_PID_LAM_LAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`Psi1:real^3->real^3`; `b0:real`; `b1:real`] THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `tmax * (A1 * (m * lnorm (:real^3) (&2) (Psi1:real^3->real^3)) +
              A0 * (&9 * (b0 * G1) +
                    abs nu * (m * lnorm (:real^3) (&2) (nsr_lap Psi1)) +
                    &9 * ((CR * (b1 + nsr_l2grad (\y. lift(nsr_div Psi1 y)))) * G1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSR_PID_GROWTH_TA THEN
      MAP_EVERY EXISTS_TAC [`w:real^3->real->real^3`; `a':real->real`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NSR_PID_COEF_ARITH THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(ISPECL [`\y. lift(nsr_div (Psi1:real^3->real^3) y)`; `1`]
                  NSR_PID_LNORM_PD_L2GRAD) THEN
    ASM_SIMP_TAC[NSR_PID_DIVTEST; ARITH] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LNORM_POS_LE THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
      REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
      ASM_MESON_TAC[NSR_PID_TEST_CONT; nsr_test];
      ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS; LE_REFL; ARITH_RULE `1 <= 3`];
      ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS; LE_REFL; ARITH_RULE `1 <= 3`];
      MATCH_MP_TAC LNORM_POS_LE THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
      REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
      MP_TAC(ISPEC `Psi1:real^3->real^3` NSR_PID_LAP_TEST) THEN
      ASM_SIMP_TAC[NSR_PID_TEST_CONT; nsr_test];
      ASM_MESON_TAC[REAL_LE_TRANS]]]);;

print_string "NSR_PRESSURE_ID_F9_LOADED\n";;

