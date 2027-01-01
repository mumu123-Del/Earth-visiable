(* ========================================================================= *)
(* Unit nsr_energy_w, for the comparison lemma on R^3 (paper Lemma 10.5):    *)
(* slab continuity, the weak forms (H1), (H2) of the difference equation,    *)
(* the time derivative (3.1) of the weighted energy with weight psi^8, and   *)
(* the weighted energy identity (3.4), at every time of [0,T].  The labels   *)
(* (H1), (H2), (3.1) and (3.4) number steps of the proof of Lemma 10.5 (see  *)
(* nsr_closure.ml); they are not equation numbers of the paper.              *)
(*                                                                           *)
(* Fragment f0: generic tools.  Line derivatives and continuity of smooth   *)
(* maps, vanishing of partials off the support, integration by parts on     *)
(* the whole space for functions vanishing off a ball, and differentiation  *)
(* under the integral sign over the whole space for integrands vanishing    *)
(* off a ball.  Helper names are prefixed NSR_EW_.                          *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;
needs "src/ns_smooth_elem.ml";;
needs "src/nsr_bridge.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Smooth maps on the whole space: line derivatives and continuity of the   *)
(* components.                                                               *)
(* ------------------------------------------------------------------------- *)

let NSR_EW_SMOOTH_LINE = prove
 (`!(f:real^3->real^N) j k x.
     smooth_map_on (:real^3) f
     ==> ((\s. f(x + s % basis j)$k) has_real_derivative
          partial_derivative j f x$k) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:real^3->real^N) differentiable (at x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^3. lift((f:real^3->real^N) y$k)`;
                 `frechet_derivative (\y:real^3. lift((f:real^3->real^N) y$k)) (at x)`;
                 `x:real^3`; `basis j:real^3`; `&0`] HAS_REAL_DERIVATIVE_ALONG_LINE) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; LIFT_DROP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    MATCH_MP_TAC NSE_LIFT_COMPONENT_DIFFERENTIABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM partial_derivative] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP]);;

let NSR_EW_SMOOTH_RCONT = prove
 (`!(f:real^3->real^N) k x.
     smooth_map_on (:real^3) f ==> (\y. f y$k) real_continuous (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_LIFT_COMPONENT_COMPOSE THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV; ETA_AX]);;

(* The partials of a smooth map on the whole space are smooth.              *)
let NSR_EW_SMOOTH_PARTIALS = prove
 (`!(f:real^3->real^N).
     smooth_map_on (:real^3) f
     ==> (!j. smooth_map_on (:real^3) (partial_derivative j f)) /\
         (!j k. smooth_map_on (:real^3)
                  (partial_derivative k (partial_derivative j f)))`,
  SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Vanishing off the support.                                                *)
(* ------------------------------------------------------------------------- *)

let NSR_EW_VANISH_OPEN = prove
 (`!(g:real^3->real^N) w.
     open w /\ (!z. z IN w ==> g z = vec 0)
     ==> !z. z IN w
             ==> g z = vec 0 /\
                 (!j. partial_derivative j g z = vec 0) /\
                 (!j k. partial_derivative k (partial_derivative j g) z = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`[j:num]`; `g:real^3->real^N`; `w:real^3->bool`]
                  ITERATED_PARTIAL_VANISH_OPEN) THEN
    ASM_SIMP_TAC[iterated_partial];
    MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
    MP_TAC(ISPECL [`[k:num; j]`; `g:real^3->real^N`; `w:real^3->bool`]
                  ITERATED_PARTIAL_VANISH_OPEN) THEN
    ASM_SIMP_TAC[iterated_partial]]);;

let NSR_EW_VANISH_BALL = prove
 (`!(g:real^3->real^N) B.
     (!z. B < norm z ==> g z = vec 0)
     ==> !z. B < norm z
             ==> g z = vec 0 /\
                 (!j. partial_derivative j g z = vec 0) /\
                 (!j k. partial_derivative k (partial_derivative j g) z = vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real^N`; `(:real^3) DIFF cball(vec 0,B)`]
                NSR_EW_VANISH_OPEN) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_CBALL_0; REAL_NOT_LE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_CBALL]; SIMP_TAC[]]);;

let NSR_EW_TEST_SUPPORT = prove
 (`!(phi:real^3->real^N).
     nsr_test phi
     ==> ?r. &0 < r /\
             !x. r <= norm x
                 ==> phi x = vec 0 /\
                     (!j. partial_derivative j phi x = vec 0) /\
                     (!j k. partial_derivative k (partial_derivative j phi) x = vec 0)`,
  GEN_TAC THEN REWRITE_TAC[nsr_test; bounded; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real` o CONJUNCT2) THEN
  EXISTS_TAC `abs B + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`phi:real^3->real^N`; `abs B`] NSR_EW_VANISH_BALL) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:real^3`) THEN
    ASM_CASES_TAC `(phi:real^3->real^N) z = vec 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The weight psi_R^8: smoothness and support.                              *)
(* ------------------------------------------------------------------------- *)

let NSR_EW_CUT8_SMOOTH = prove
 (`!R. &0 < R ==> smooth_map_on (:real^3) (\y. lift(nsr_cut R y pow 8))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_cut] THEN
  MP_TAC(ISPECL [`(:real^3)`; `\y:real^3. lift(smooth_bump R (&2 * R) y)`; `8`]
                SMOOTH_MAP_ON_LIFT_POW) THEN
  REWRITE_TAC[LIFT_DROP; OPEN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN ASM_REAL_ARITH_TAC);;

let NSR_EW_CUT8_SUPPORT = prove
 (`!R. &0 < R
       ==> !x. &3 * R <= norm x
               ==> nsr_cut R x pow 8 = &0 /\
                   (!j. partial_derivative j (\y. lift(nsr_cut R y pow 8)) x = vec 0) /\
                   (!j k. partial_derivative k
                            (partial_derivative j (\y. lift(nsr_cut R y pow 8))) x =
                          vec 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\y:real^3. lift(nsr_cut R y pow 8)`; `&2 * R`]
                NSR_EW_VANISH_BALL) THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_VEC; LIFT_DROP] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN REWRITE_TAC[nsr_cut] THEN
    SUBGOAL_THEN `smooth_bump R (&2 * R) (z:real^3) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC SMOOTH_BUMP_0 THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    DISCH_TAC THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_VEC; LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* Integration over the whole space of functions vanishing off a ball.      *)
(* ------------------------------------------------------------------------- *)

let NSR_EW_OUTSIDE_BOX = prove
 (`!(x:real^3) r.
     ~(x IN interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1])
     ==> r <= norm x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INTERVAL; NOT_FORALL_THM; NOT_IMP; DIMINDEX_3] THEN
  REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT; VEC_COMPONENT;
              REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`x:real^3`; `i:num`] COMPONENT_LE_NORM) THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN ASM_REAL_ARITH_TAC);;

let NSR_EW_UNIV_BOX = prove
 (`!(g:real^3->real) r.
     (!x. g real_continuous (at x)) /\ (!x. r <= norm x ==> g x = &0)
     ==> (\x. lift(g x)) integrable_on (:real^3) /\
         integral (:real^3) (\x. lift(g x)) =
         integral (interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1])
                  (\x. lift(g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NSE_INTEGRAL_UNIV_BOX THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC NSR_EW_OUTSIDE_BOX THEN ASM_REWRITE_TAC[]);;

let NSR_EW_CS_INTEGRABLE = prove
 (`!(g:real^3->real) r.
     (!x. g real_continuous (at x)) /\ (!x. r <= norm x ==> g x = &0)
     ==> (\x. lift(g x)) integrable_on (:real^3)`,
  MESON_TAC[NSR_EW_UNIV_BOX]);;

(* Integration by parts: the integral of a coordinate derivative of a      *)
(* function vanishing off a ball is zero.                                   *)
let NSR_EW_IBP_UNIV = prove
 (`!(g:real^3->real) g' j r.
     1 <= j /\ j <= 3 /\
     (!x. g real_continuous (at x)) /\ (!x. g' real_continuous (at x)) /\
     (!x. ((\s. g(x + s % basis j)) has_real_derivative g' x) (atreal (&0))) /\
     (!x. r <= norm x ==> g x = &0 /\ g' x = &0)
     ==> (\x. lift(g' x)) integrable_on (:real^3) /\
         integral (:real^3) (\x. lift(g' x)) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g':real^3->real`; `r:real`] NSR_EW_UNIV_BOX) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NSE_INTEGRAL_DERIVATIVE_COMPACT THEN
  EXISTS_TAC `g:real^3->real` THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC NSR_EW_OUTSIDE_BOX THEN ASM_REWRITE_TAC[]);;

(* Differentiation in time under the integral over the whole space, for    *)
(* integrands vanishing off a fixed ball, with a derivative continuous on   *)
(* the closed slab (one-sided at the ends of [0,tmax]).                     *)
let NSR_EW_PARAM_UNIV = prove
 (`!(h:real^3->real->real) h' r tmax t.
     (!x s. &0 <= s /\ s <= tmax
            ==> ((\s. h x s) has_real_derivative h' x s)
                (atreal s within real_interval[&0,tmax])) /\
     (lift o (\z. h' (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     (!s x. &0 <= s /\ s <= tmax ==> (\x. h x s) real_continuous (at x)) /\
     (!x s. &0 <= s /\ s <= tmax /\ r <= norm x ==> h x s = &0 /\ h' x s = &0) /\
     &0 <= t /\ t <= tmax
     ==> ((\s. drop(integral (:real^3) (\x. lift(h x s)))) has_real_derivative
          drop(integral (:real^3) (\x. lift(h' x t))))
         (atreal t within real_interval[&0,tmax])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. (\y. (h':real^3->real->real) y t) real_continuous (at y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSPU_STRIP_CONT_AT_TIME THEN EXISTS_TAC `tmax:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`\x. (h':real^3->real->real) x t`; `r:real`]
                          NSR_EW_UNIV_BOX)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
  EXISTS_TAC `\s. drop(integral (interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1])
                              (\x. lift((h:real^3->real->real) x s)))` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; IN_REAL_INTERVAL] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:real` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(BETA_RULE(ISPECL [`\x. (h:real^3->real->real) x s`; `r:real`]
                            NSR_EW_UNIV_BOX)) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real^3->real->real`; `h':real^3->real->real`;
                 `--(abs r + &1) % vec 1:real^3`; `(abs r + &1) % vec 1:real^3`;
                 `&0`; `tmax:real`; `t:real`]
                NSPU_REAL_PARAMETRIC_INTEGRAL) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NSPU_RCONT_INTEGRABLE] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET) o
                REWRITE_RULE[o_DEF]) THEN
  REWRITE_TAC[SUBSET; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_INTERVAL_1;
              IN_ELIM_THM; SNDCART_PASTECART; DROP_VEC; LIFT_DROP] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f1: linearity of whole-space integrals of lifted real functions, *)
(* and removal of a sum of three exact coordinate derivatives (fluxes).     *)
(* ------------------------------------------------------------------------- *)

let NSR_EW_INTEGRAL_SUM = prove
 (`!(f:num->real^3->real) n.
     (!i. 1 <= i /\ i <= n ==> (\x. lift(f i x)) integrable_on (:real^3))
     ==> (\x. lift(sum(1..n) (\i. f i x))) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(sum(1..n) (\i. f i x)))) =
         sum(1..n) (\i. drop(integral (:real^3) (\x. lift(f i x))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LIFT_SUM; o_DEF] THEN
  SUBGOAL_THEN
   `!i. i IN 1..n ==> (\x. lift((f:num->real^3->real) i x)) integrable_on (:real^3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_NUMSEG]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\i x. lift((f:num->real^3->real) i x)`; `(:real^3)`; `1..n`]
                  INTEGRABLE_VSUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral (:real^3) (\x. vsum(1..n) (\i. lift((f:num->real^3->real) i x))) =
    vsum(1..n) (\i. integral (:real^3) (\x. lift(f i x)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\i x. lift((f:num->real^3->real) i x)`; `(:real^3)`; `1..n`]
                  INTEGRAL_VSUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG];
    REWRITE_TAC[DROP_VSUM; o_DEF]]);;

let NSR_EW_INTEGRAL_LIN3 = prove
 (`!(a1:real^3->real) a2 a3 c1 c2 c3.
     (\x. lift(a1 x)) integrable_on (:real^3) /\
     (\x. lift(a2 x)) integrable_on (:real^3) /\
     (\x. lift(a3 x)) integrable_on (:real^3)
     ==> (\x. lift(c1 * a1 x + c2 * a2 x + c3 * a3 x)) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(c1 * a1 x + c2 * a2 x + c3 * a3 x))) =
         c1 * drop(integral (:real^3) (\x. lift(a1 x))) +
         c2 * drop(integral (:real^3) (\x. lift(a2 x))) +
         c3 * drop(integral (:real^3) (\x. lift(a3 x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
  ASM_SIMP_TAC[INTEGRABLE_ADD; INTEGRABLE_CMUL; INTEGRAL_ADD; INTEGRAL_CMUL;
               DROP_ADD; DROP_CMUL]);;

let NSR_EW_INTEGRAL_LIN5 = prove
 (`!(a1:real^3->real) a2 a3 a4 a5 c1 c2 c3 c4 c5.
     (\x. lift(a1 x)) integrable_on (:real^3) /\
     (\x. lift(a2 x)) integrable_on (:real^3) /\
     (\x. lift(a3 x)) integrable_on (:real^3) /\
     (\x. lift(a4 x)) integrable_on (:real^3) /\
     (\x. lift(a5 x)) integrable_on (:real^3)
     ==> (\x. lift(c1 * a1 x + c2 * a2 x + c3 * a3 x + c4 * a4 x + c5 * a5 x))
           integrable_on (:real^3) /\
         drop(integral (:real^3)
                (\x. lift(c1 * a1 x + c2 * a2 x + c3 * a3 x + c4 * a4 x + c5 * a5 x))) =
         c1 * drop(integral (:real^3) (\x. lift(a1 x))) +
         c2 * drop(integral (:real^3) (\x. lift(a2 x))) +
         c3 * drop(integral (:real^3) (\x. lift(a3 x))) +
         c4 * drop(integral (:real^3) (\x. lift(a4 x))) +
         c5 * drop(integral (:real^3) (\x. lift(a5 x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a3:real^3->real`; `a4:real^3->real`; `a5:real^3->real`;
                 `c3:real`; `c4:real`; `c5:real`] NSR_EW_INTEGRAL_LIN3) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`a1:real^3->real`; `a2:real^3->real`;
     `\x. c3 * (a3:real^3->real) x + c4 * (a4:real^3->real) x + c5 * (a5:real^3->real) x`;
     `c1:real`; `c2:real`; `&1`] NSR_EW_INTEGRAL_LIN3)) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID]);;

(* A sum of three fluxes with zero integral can be dropped.                 *)
let NSR_EW_FLUX_SPLIT = prove
 (`!(f:real^3->real) (G:num->real^3->real) a.
     (!j. 1 <= j /\ j <= 3
          ==> (\x. lift(G j x)) integrable_on (:real^3) /\
              integral (:real^3) (\x. lift(G j x)) = vec 0) /\
     (\x. lift(a x)) integrable_on (:real^3) /\
     (!x. f x = sum(1..3) (\j. G j x) + a x)
     ==> (\x. lift(f x)) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(f x))) =
         drop(integral (:real^3) (\x. lift(a x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(\x. lift((f:real^3->real) x)) =
      (\x. lift(sum(1..3) (\j. (G:num->real^3->real) j x)) + lift(a x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_ADD; th]; ALL_TAC]) THEN
  MP_TAC(ISPECL [`G:num->real^3->real`; `3`] NSR_EW_INTEGRAL_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[INTEGRABLE_ADD; INTEGRAL_ADD; DROP_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `x = &0 ==> x + y = y`) THEN
  MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN ASM_SIMP_TAC[DROP_VEC]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f2: target NSR_SLAB_CONTINUITY, and the facts about regular      *)
(* fields that the energy argument uses: line derivatives and continuity of *)
(* the fixed-time slices, time derivatives within [0,tmax], and continuity  *)
(* on the closed slab.                                                       *)
(* ------------------------------------------------------------------------- *)

let NSR_SLAB_CONTINUITY = prove
 (`!tmax (u:real^3->real->real^3) (p:real^3->real->real).
     nsr_regular tmax u p
     ==> (\z. u (fstcart z) (drop(sndcart z))) continuous_on
           {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
         (\z. lift(p (fstcart z) (drop(sndcart z)))) continuous_on
           {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nsr_regular] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
    REWRITE_TAC[DIMINDEX_3] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`0`; `tmax:real`; `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`;
                   `[]:num list`] NSPU_REGULAR_CONT) THEN
    ASM_SIMP_TAC[ALL; LENGTH; LE_REFL; ns_iter_partial; o_DEF];
    MP_TAC(ISPECL [`0`; `tmax:real`; `p:real^3->real->real`; `[]:num list`]
                  NSPU_REGULAR_CONT) THEN
    ASM_SIMP_TAC[ALL; LENGTH; LE_REFL; ns_iter_partial; o_DEF]]);;

(* Fixed-time slices of a regular field: line derivatives along the axes   *)
(* (first and second order) and continuity of the partials.                 *)
let NSR_EW_FIELD_AT = prove
 (`!tmax (u:real^3->real->real^3) t.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u x t$i)) /\
     &0 <= t /\ t <= tmax
     ==> (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                  ==> ((\s. u (y + s % basis j) t$i) has_real_derivative
                       ns_partial j (\x t. u x t$i) y t) (atreal (&0)) /\
                      ((\s. ns_partial j (\x t. u x t$i) (y + s % basis j) t)
                       has_real_derivative
                       ns_partial j (ns_partial j (\x t. u x t$i)) y t) (atreal (&0))) /\
         (!i j k y. 1 <= i /\ i <= 3 /\ j <= 3 /\ k <= 3
                    ==> (\y. u y t$i) real_continuous (at y) /\
                        (\y. ns_partial k (\x t. u x t$i) y t) real_continuous (at y) /\
                        (\y. ns_partial j (ns_partial k (\x t. u x t$i)) y t)
                          real_continuous (at y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NSPU_COMP_SPACE0; MATCH_MP_TAC NSPU_COMP_SPACE1] THEN
    EXISTS_TAC `tmax:real` THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`tmax:real`; `u:real^3->real->real^3`; `i:num`; `j:num`; `k:num`;
                   `t:real`] NSPU_COMP_CONT) THEN
    ASM_SIMP_TAC[]]);;

let NSR_EW_SCALAR_AT = prove
 (`!tmax (p:real^3->real->real) t.
     (!m. ns_regular_upto m tmax p) /\ &0 <= t /\ t <= tmax
     ==> (!j y. 1 <= j /\ j <= 3
                ==> ((\s. p (y + s % basis j) t) has_real_derivative ns_partial j p y t)
                    (atreal (&0))) /\
         (!k y. k <= 3
                ==> (\y. p y t) real_continuous (at y) /\
                    (\y. ns_partial k p y t) real_continuous (at y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC NSPU_SCALAR_SPACE0 THEN EXISTS_TAC `tmax:real` THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`tmax:real`; `p:real^3->real->real`; `k:num`; `t:real`]
                  NSPU_SCALAR_CONT) THEN
    ASM_SIMP_TAC[]]);;

(* Time derivatives within [0,tmax] and continuity on the closed slab.     *)
let NSR_EW_FIELD_TIME = prove
 (`!tmax (u:real^3->real->real^3).
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u x t$i))
     ==> (!i x s. 1 <= i /\ i <= 3 /\ &0 <= s /\ s <= tmax
                  ==> ((\s. u x s$i) has_real_derivative ns_partial 0 (\x t. u x t$i) x s)
                      (atreal s within real_interval[&0,tmax])) /\
         (!i. 1 <= i /\ i <= 3
              ==> (lift o (\z. u (fstcart z) (drop(sndcart z))$i)) continuous_on
                    {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                              drop(sndcart z) <= tmax} /\
                  (lift o (\z. ns_partial 0 (\x t. u x t$i) (fstcart z) (drop(sndcart z))))
                    continuous_on
                    {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                              drop(sndcart z) <= tmax})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC NSPU_COMP_TIME THEN ASM_SIMP_TAC[];
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`0`; `tmax:real`; `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`;
                     `[]:num list`] NSPU_REGULAR_CONT) THEN
      ASM_SIMP_TAC[ALL; LENGTH; LE_REFL; ns_iter_partial];
      MP_TAC(ISPECL [`1`; `tmax:real`; `\x:real^3 t:real. (u:real^3->real->real^3) x t$i`;
                     `[0]:num list`] NSPU_REGULAR_CONT) THEN
      ASM_SIMP_TAC[ALL; LENGTH; LE_REFL; ns_iter_partial; ARITH]]]);;

(* Continuity leaves for the slab tactics.                                  *)
let NSR_EW_RCONT_FST = prove
 (`!(c:real^3->real) s (z:real^(3,1)finite_sum).
     c real_continuous (at (fstcart z))
     ==> (\z. c(fstcart z)) real_continuous (at z within s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^(3,1)finite_sum. (c:real^3->real)(fstcart z)) = c o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_CONTINUOUS_WITHIN_COMPOSE THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_AT_WITHIN; LINEAR_CONTINUOUS_WITHIN; LINEAR_FSTCART]);;

let NSR_EW_SLAB_LEAF = prove
 (`!(h:real^3->real->real) tmax z.
     (lift o (\z. h (fstcart z) (drop(sndcart z)))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     z IN {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}
     ==> (\z. h (fstcart z) (drop(sndcart z))) real_continuous
           (at z within {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                                   drop(sndcart z) <= tmax})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSPU_STRIP_CONT_WITHIN THEN
  EXISTS_TAC `tmax:real` THEN ASM_REWRITE_TAC[SUBSET_REFL]);;

let NSR_EW_NORM_SUB_POW2 = prove
 (`!(a:real^3) b. norm(a - b) pow 2 = sum(1..3) (\i. (a$i - b$i) pow 2)`,
  REWRITE_TAC[NORM_POW_2; DOT_3; SUM_3; VECTOR_SUB_COMPONENT] THEN REAL_ARITH_TAC);;

let NSR_EW_CUT8_RCONT = prove
 (`!R. &0 < R ==> !y. (\y. nsr_cut R y pow 8) real_continuous (at y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real^3. lift(nsr_cut R y pow 8)`; `1`; `y:real^3`]
                NSR_EW_SMOOTH_RCONT) THEN
  ASM_SIMP_TAC[NSR_EW_CUT8_SMOOTH; LIFT_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f3: target NSR_WEIGHTED_ENERGY_DERIV, the time derivative (3.1) *)
(* of E_R(t) = int psi_R^8 |u2 - u1|^2 at every t of [0,tmax] (one-sided at *)
(* the ends), by differentiation under the integral sign on a box.          *)
(* ------------------------------------------------------------------------- *)

(* The continuity tactic of ns_periodic_uniq, fed with all assumptions of   *)
(* the form f real_continuous net (any domain).                             *)
let NSR_EW_RCONT_ASM_TAC =
  let is_rc = can (term_match [] `(f:A->real) real_continuous net`) in
  W(fun (asl,w) -> NSPU_RCONT_TAC (filter (is_rc o concl) (map snd asl)));;

let NSR_EW_SLAB_LEAVES = prove
 (`!tmax (u:real^3->real->real^3) z.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u x t$i)) /\
     z IN {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}
     ==> !i. 1 <= i /\ i <= 3
             ==> (\z. u (fstcart z) (drop(sndcart z))$i) real_continuous
                   (at z within {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                                          drop(sndcart z) <= tmax}) /\
                 (\z. ns_partial 0 (\x t. u x t$i) (fstcart z) (drop(sndcart z)))
                   real_continuous
                   (at z within {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\
                                                          drop(sndcart z) <= tmax})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tmax:real`; `u:real^3->real->real^3`] NSR_EW_FIELD_TIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`\x:real^3 t:real. (u:real^3->real->real^3) x t$i`;
                             `tmax:real`; `z:real^(3,1)finite_sum`] NSR_EW_SLAB_LEAF));
    MP_TAC(ISPECL [`ns_partial 0 (\x:real^3 t:real. (u:real^3->real->real^3) x t$i)`;
                   `tmax:real`; `z:real^(3,1)finite_sum`] NSR_EW_SLAB_LEAF)] THEN
  ASM_REWRITE_TAC[]);;

(* The pointwise time derivative of the weighted energy density.            *)
let NSR_EW_DENSITY_DERIV = prove
 (`!tmax (u1:real^3->real->real^3) (u2:real^3->real->real^3) c x s.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u1 x t$i)) /\
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u2 x t$i)) /\
     &0 <= s /\ s <= tmax
     ==> ((\s. c * sum(1..3) (\i. (u2 x s$i - u1 x s$i) pow 2)) has_real_derivative
          &2 * (c * sum(1..3) (\i. (u2 x s$i - u1 x s$i) *
                                    (ns_partial 0 (\x t. u2 x t$i) x s -
                                     ns_partial 0 (\x t. u1 x t$i) x s))))
         (atreal s within real_interval[&0,tmax])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> ((\s. (u1:real^3->real->real^3) x s$i) has_real_derivative
             ns_partial 0 (\x t. u1 x t$i) x s) (atreal s within real_interval[&0,tmax]) /\
            ((\s. (u2:real^3->real->real^3) x s$i) has_real_derivative
             ns_partial 0 (\x t. u2 x t$i) x s) (atreal s within real_interval[&0,tmax])`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSPU_COMP_TIME THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun i ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
  REWRITE_TAC[SUM_3] THEN
  NSPU_DIFF_ASM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
  REAL_ARITH_TAC);;

let NSR_EW_INTEGRAL_CMUL = prove
 (`!(a:real^3->real) c.
     (\x. lift(a x)) integrable_on (:real^3)
     ==> drop(integral (:real^3) (\x. lift(c * a x))) =
         c * drop(integral (:real^3) (\x. lift(a x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL]);;

(* Continuity at a fixed time of the slices and of their time derivatives. *)
let NSR_EW_TIME_LEAVES = prove
 (`!tmax (u:real^3->real->real^3) t y.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u x t$i)) /\
     &0 <= t /\ t <= tmax
     ==> !i. 1 <= i /\ i <= 3
             ==> (\y. u y t$i) real_continuous (at y) /\
                 (\y. ns_partial 0 (\x t. u x t$i) y t) real_continuous (at y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tmax:real`; `u:real^3->real->real^3`; `t:real`] NSR_EW_FIELD_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `0`; `0`; `y:real^3`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[]);;

let NSR_WEIGHTED_ENERGY_DERIV = prove
 (`!tmax (u1:real^3->real->real^3) (p1:real^3->real->real)
      (u2:real^3->real->real^3) (p2:real^3->real->real) R t.
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\ &0 < R /\
     &0 <= t /\ t <= tmax
     ==> ((\s. nsr_energy R (\x. u2 x s - u1 x s)) has_real_derivative
          &2 * drop(integral (:real^3)
                 (\x. lift(nsr_cut R x pow 8 *
                           sum(1..3) (\i. (u2 x t$i - u1 x t$i) *
                                          (ns_partial 0 (\x t. u2 x t$i) x t -
                                           ns_partial 0 (\x t. u1 x t$i) x t))))))
         (atreal t within real_interval[&0,tmax])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nsr_regular] THEN STRIP_TAC THEN
  REWRITE_TAC[nsr_energy; NSR_EW_NORM_SUB_POW2] THEN
  SUBGOAL_THEN
   `&2 * drop(integral (:real^3)
           (\x. lift(nsr_cut R x pow 8 *
                     sum(1..3) (\i. ((u2:real^3->real->real^3) x t$i -
                                     (u1:real^3->real->real^3) x t$i) *
                                    (ns_partial 0 (\x t. u2 x t$i) x t -
                                     ns_partial 0 (\x t. u1 x t$i) x t))))) =
    drop(integral (:real^3)
           (\x. lift(&2 * (nsr_cut R x pow 8 *
                     sum(1..3) (\i. (u2 x t$i - u1 x t$i) *
                                    (ns_partial 0 (\x t. u2 x t$i) x t -
                                     ns_partial 0 (\x t. u1 x t$i) x t))))))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSR_EW_INTEGRAL_CMUL THEN
    MATCH_MP_TAC NSR_EW_CS_INTEGRABLE THEN EXISTS_TAC `&3 * R` THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real^3` THEN
      MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `t:real`; `y:real^3`]
                    NSR_EW_TIME_LEAVES) THEN
      MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `t:real`; `y:real^3`]
                    NSR_EW_TIME_LEAVES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> MAP_EVERY (fun i ->
        STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
      DISCH_THEN(fun th -> MAP_EVERY (fun i ->
        STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
      MP_TAC(SPEC `R:real` NSR_EW_CUT8_RCONT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o SPEC `y:real^3`) THEN
      REWRITE_TAC[SUM_3] THEN NSR_EW_RCONT_ASM_TAC;
      X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
      MP_TAC(SPEC `R:real` NSR_EW_CUT8_SUPPORT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[REAL_MUL_LZERO]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x s. nsr_cut R x pow 8 *
           sum(1..3) (\i. ((u2:real^3->real->real^3) x s$i -
                           (u1:real^3->real->real^3) x s$i) pow 2)`;
    `\x s. &2 * (nsr_cut R x pow 8 *
                 sum(1..3) (\i. ((u2:real^3->real->real^3) x s$i -
                                 (u1:real^3->real->real^3) x s$i) *
                                (ns_partial 0 (\x t. u2 x t$i) x s -
                                 ns_partial 0 (\x t. u1 x t$i) x s)))`;
    `&3 * R`; `tmax:real`; `t:real`] NSR_EW_PARAM_UNIV)) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_EW_DENSITY_DERIV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NSPU_RCONT_WITHIN_ON THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `z:real^(3,1)finite_sum`]
                  NSR_EW_SLAB_LEAVES) THEN
    MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `z:real^(3,1)finite_sum`]
                  NSR_EW_SLAB_LEAVES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\y:real^3. nsr_cut R y pow 8`;
       `{z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}`;
       `z:real^(3,1)finite_sum`] NSR_EW_RCONT_FST)) THEN
    ASM_SIMP_TAC[NSR_EW_CUT8_RCONT] THEN DISCH_TAC THEN
    REWRITE_TAC[SUM_3] THEN NSR_EW_RCONT_ASM_TAC;
    MAP_EVERY X_GEN_TAC [`s:real`; `y:real^3`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `s:real`; `y:real^3`]
                  NSR_EW_TIME_LEAVES) THEN
    MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `s:real`; `y:real^3`]
                  NSR_EW_TIME_LEAVES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    MP_TAC(SPEC `R:real` NSR_EW_CUT8_RCONT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SPEC `y:real^3`) THEN
    REWRITE_TAC[SUM_3] THEN NSR_EW_RCONT_ASM_TAC;
    MAP_EVERY X_GEN_TAC [`y:real^3`; `s:real`] THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:real` NSR_EW_CUT8_SUPPORT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f4: the weak forms for abstract fields at a fixed time.         *)
(* U, V are the components of the two velocities, DU j i, DDU j i the first *)
(* and second partials of component i along coordinate j, P, Q the         *)
(* pressures with partials DP, DQ, TU, TV the time derivatives, FF the      *)
(* common force, and H, DH, DDH a test field with its partials.  The        *)
(* weak momentum flux nsr_ew_wflux ... j is the j-th component of           *)
(*   - pi H - g H + nu ((grad w)^T H - (grad H)^T w),  w = U - V, pi = P - Q, *)
(* g_ij = U_i U_j - V_i V_j, and nsr_ew_wflux_d ... j its derivative along   *)
(* coordinate j.                                                             *)
(* ------------------------------------------------------------------------- *)

let NSR_EW_SMOOTH_LINE1 = prove
 (`!(f:real^3->real^1) j x.
     smooth_map_on (:real^3) f
     ==> ((\s. drop(f(x + s % basis j))) has_real_derivative
          drop(partial_derivative j f x)) (atreal (&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[drop] THEN ASM_SIMP_TAC[NSR_EW_SMOOTH_LINE]);;

let NSR_EW_SMOOTH_RCONT1 = prove
 (`!(f:real^3->real^1) x.
     smooth_map_on (:real^3) f ==> (\y. drop(f y)) real_continuous (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[drop] THEN ASM_SIMP_TAC[NSR_EW_SMOOTH_RCONT]);;

(* ------------------------------------------------------------------------- *)
(* (H1): the weak divergence.                                                *)
(* ------------------------------------------------------------------------- *)

(* Instantiate a labelled implicational assumption and discharge its       *)
(* antecedent from the assumptions (avoiding the collapse trap).            *)
let NSR_EW_USE lab tms =
  USE_THEN lab (fun th -> MP_TAC(SPECL tms th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; STRIP_TAC];;

let NSR_EW_DIV_ABSTRACT = prove
 (`!(U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (Ph:real^3->real) (DPh:num->real^3->real) r.
     (!k y. 1 <= k /\ k <= 3
            ==> ((\s. U k (y + s % basis k)) has_real_derivative DU k k y)
                (atreal (&0)) /\
                ((\s. V k (y + s % basis k)) has_real_derivative DV k k y)
                (atreal (&0)) /\
                ((\s. Ph (y + s % basis k)) has_real_derivative DPh k y)
                (atreal (&0))) /\
     (!k y. 1 <= k /\ k <= 3
            ==> U k real_continuous (at y) /\ V k real_continuous (at y) /\
                DU k k real_continuous (at y) /\ DV k k real_continuous (at y) /\
                Ph real_continuous (at y) /\ DPh k real_continuous (at y)) /\
     (!k y. 1 <= k /\ k <= 3 /\ r <= norm y ==> Ph y = &0 /\ DPh k y = &0) /\
     (!y. sum(1..3) (\k. DU k k y) = &0 /\ sum(1..3) (\k. DV k k y) = &0)
     ==> drop(integral (:real^3)
                (\x. lift(sum(1..3) (\k. (U k x - V k x) * DPh k x)))) = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D")
   (CONJUNCTS_THEN2 (LABEL_TAC "C") (CONJUNCTS_THEN2 (LABEL_TAC "S") (LABEL_TAC "V")))) THEN
  MP_TAC(ISPECL
   [`\x. sum(1..3) (\k. ((U:num->real^3->real) k x - V k x) *
                        (DPh:num->real^3->real) k x)`;
    `\k x. ((DU:num->num->real^3->real) k k x - (DV:num->num->real^3->real) k k x) *
           (Ph:real^3->real) x +
           ((U:num->real^3->real) k x - V k x) * (DPh:num->real^3->real) k x`;
    `\x:real^3. &0`] NSR_EW_FLUX_SPLIT) THEN
  REWRITE_TAC[LIFT_NUM; INTEGRAL_0; INTEGRABLE_0; DROP_VEC] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC NSR_EW_IBP_UNIV THEN
    EXISTS_TAC `\x. ((U:num->real^3->real) k x - V k x) * (Ph:real^3->real) x` THEN
    EXISTS_TAC `k:num` THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `y:real^3` THENL
     [NSR_EW_USE "C" [`k:num`; `y:real^3`] THEN NSPU_RCONT_ASM_TAC;
      NSR_EW_USE "C" [`k:num`; `y:real^3`] THEN NSPU_RCONT_ASM_TAC;
      NSR_EW_USE "D" [`k:num`; `y:real^3`] THEN NSPU_DIFF_ASM_TAC THEN
      REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN REAL_ARITH_TAC;
      DISCH_TAC THEN NSR_EW_USE "S" [`k:num`; `y:real^3`] THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID]];
    X_GEN_TAC `y:real^3` THEN USE_THEN "V" (MP_TAC o SPEC `y:real^3`) THEN
    REWRITE_TAC[SUM_3] THEN CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* (H2): the weak momentum equation.                                         *)
(* ------------------------------------------------------------------------- *)

let nsr_ew_wflux = new_definition
 `nsr_ew_wflux nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
               (P:real^3->real) Q (H:num->real^3->real) (DH:num->num->real^3->real) j =
    \y:real^3. --((P y - Q y) * H j y) -
               sum(1..3) (\i. (U i y * U j y - V i y * V j y) * H i y) +
               nu * sum(1..3) (\i. (DU j i y - DV j i y) * H i y -
                                   (U i y - V i y) * DH j i y)`;;

let nsr_ew_wflux_d = new_definition
 `nsr_ew_wflux_d nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
                 (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
                 (DP:num->real^3->real) DQ (H:num->real^3->real)
                 (DH:num->num->real^3->real) (DDH:num->num->real^3->real) j =
    \y:real^3. --((DP j y - DQ j y) * H j y + (P y - Q y) * DH j j y) -
               sum(1..3) (\i. (DU j i y * U j y + U i y * DU j j y -
                               (DV j i y * V j y + V i y * DV j j y)) * H i y +
                              (U i y * U j y - V i y * V j y) * DH j i y) +
               nu * sum(1..3) (\i. ((DDU j i y - DDV j i y) * H i y +
                                    (DU j i y - DV j i y) * DH j i y) -
                                   ((DU j i y - DV j i y) * DH j i y +
                                    (U i y - V i y) * DDH j i y))`;;

let NSR_EW_WFLUX_DERIV = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ (H:num->real^3->real)
     (DH:num->num->real^3->real) (DDH:num->num->real^3->real) j.
     1 <= j /\ j <= 3 /\
     (!i y. 1 <= i /\ i <= 3
            ==> ((\s. U i (y + s % basis j)) has_real_derivative DU j i y)
                (atreal (&0)) /\
                ((\s. V i (y + s % basis j)) has_real_derivative DV j i y)
                (atreal (&0)) /\
                ((\s. DU j i (y + s % basis j)) has_real_derivative DDU j i y)
                (atreal (&0)) /\
                ((\s. DV j i (y + s % basis j)) has_real_derivative DDV j i y)
                (atreal (&0)) /\
                ((\s. H i (y + s % basis j)) has_real_derivative DH j i y)
                (atreal (&0)) /\
                ((\s. DH j i (y + s % basis j)) has_real_derivative DDH j i y)
                (atreal (&0))) /\
     (!y. ((\s. P (y + s % basis j)) has_real_derivative DP j y) (atreal (&0)) /\
          ((\s. Q (y + s % basis j)) has_real_derivative DQ j y) (atreal (&0)))
     ==> !y. ((\s. nsr_ew_wflux nu U V DU DV P Q H DH j (y + s % basis j))
              has_real_derivative
              nsr_ew_wflux_d nu U V DU DV DDU DDV P Q DP DQ H DH DDH j y)
             (atreal (&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "D") (LABEL_TAC "P")))) THEN
  X_GEN_TAC `y:real^3` THEN
  REWRITE_TAC[nsr_ew_wflux; nsr_ew_wflux_d; SUM_3] THEN
  USE_THEN "P" (STRIP_ASSUME_TAC o SPEC `y:real^3`) THEN
  USE_THEN "D" (fun th ->
    MAP_EVERY (fun i -> STRIP_ASSUME_TAC
                 (REWRITE_RULE[ARITH] (SPECL [i; `y:real^3`] th)))
              [`1`; `2`; `3`]) THEN
  USE_THEN "D" (fun th -> STRIP_ASSUME_TAC
    (MP (SPECL [`j:num`; `y:real^3`] th)
        (CONJ (ASSUME `1 <= j`) (ASSUME `j <= 3`)))) THEN
  NSPU_DIFF_ASM_TAC THEN REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  CONV_TAC REAL_RING);;

let NSR_EW_WFLUX_CONT = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ (H:num->real^3->real)
     (DH:num->num->real^3->real) (DDH:num->num->real^3->real) j y.
     1 <= j /\ j <= 3 /\
     (!i. 1 <= i /\ i <= 3
          ==> U i real_continuous (at y) /\ V i real_continuous (at y) /\
              DU j i real_continuous (at y) /\ DV j i real_continuous (at y) /\
              DDU j i real_continuous (at y) /\ DDV j i real_continuous (at y) /\
              H i real_continuous (at y) /\ DH j i real_continuous (at y) /\
              DDH j i real_continuous (at y)) /\
     P real_continuous (at y) /\ Q real_continuous (at y) /\
     DP j real_continuous (at y) /\ DQ j real_continuous (at y)
     ==> nsr_ew_wflux nu U V DU DV P Q H DH j real_continuous (at y) /\
         nsr_ew_wflux_d nu U V DU DV DDU DDV P Q DP DQ H DH DDH j
           real_continuous (at y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "C") STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[nsr_ew_wflux; nsr_ew_wflux_d; SUM_3] THEN
  USE_THEN "C" (fun th ->
    MAP_EVERY (fun i -> STRIP_ASSUME_TAC (REWRITE_RULE[ARITH] (SPEC i th)))
              [`1`; `2`; `3`]) THEN
  USE_THEN "C" (fun th -> STRIP_ASSUME_TAC
    (MP (SPEC `j:num` th) (CONJ (ASSUME `1 <= j`) (ASSUME `j <= 3`)))) THEN
  CONJ_TAC THEN NSPU_RCONT_ASM_TAC);;

let NSR_EW_WFLUX_ZERO = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ (H:num->real^3->real)
     (DH:num->num->real^3->real) (DDH:num->num->real^3->real) j y.
     1 <= j /\ j <= 3 /\
     (!i. 1 <= i /\ i <= 3 ==> H i y = &0 /\ DH j i y = &0 /\ DDH j i y = &0)
     ==> nsr_ew_wflux nu U V DU DV P Q H DH j y = &0 /\
         nsr_ew_wflux_d nu U V DU DV DDU DDV P Q DP DQ H DH DDH j y = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Z"))) THEN
  NSR_EW_USE "Z" [`1`] THEN NSR_EW_USE "Z" [`2`] THEN NSR_EW_USE "Z" [`3`] THEN
  NSR_EW_USE "Z" [`j:num`] THEN
  ASM_REWRITE_TAC[nsr_ew_wflux; nsr_ew_wflux_d; SUM_3] THEN REAL_ARITH_TAC);;

(* The pointwise identity: the paired time derivative is the sum of the    *)
(* three flux derivatives plus the three weak terms.                         *)
let NSR_EW_WEAK_ALGEBRA = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ (TU:num->real^3->real) TV (FF:num->real^3->real)
     (H:num->real^3->real) (DH:num->num->real^3->real) (DDH:num->num->real^3->real) y.
     (!i. 1 <= i /\ i <= 3
          ==> TU i y + sum(1..3) (\j. U j y * DU j i y) =
              nu * sum(1..3) (\j. DDU j i y) - DP i y + FF i y /\
              TV i y + sum(1..3) (\j. V j y * DV j i y) =
              nu * sum(1..3) (\j. DDV j i y) - DQ i y + FF i y) /\
     sum(1..3) (\i. DU i i y) = &0 /\ sum(1..3) (\i. DV i i y) = &0
     ==> sum(1..3) (\i. (TU i y - TV i y) * H i y) =
         sum(1..3) (\j. nsr_ew_wflux_d nu U V DU DV DDU DDV P Q DP DQ H DH DDH j y) +
         &1 * ((P y - Q y) * sum(1..3) (\i. DH i i y)) +
         &1 * sum(1..3) (\i. sum(1..3) (\j. (U i y * U j y - V i y * V j y) *
                                             DH j i y)) +
         nu * sum(1..3) (\i. (U i y - V i y) * sum(1..3) (\j. DDH j i y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E") MP_TAC) THEN
  REWRITE_TAC[SUM_3] THEN STRIP_TAC THEN
  USE_THEN "E" (fun th ->
    MAP_EVERY (fun i -> STRIP_ASSUME_TAC
                 (REWRITE_RULE[ARITH; SUM_3] (SPEC i th)))
              [`1`; `2`; `3`]) THEN
  REMOVE_THEN "E" (K ALL_TAC) THEN
  REWRITE_TAC[nsr_ew_wflux_d; SUM_3] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING);;

(* Whole-space integrals of double sums over 1..3.                          *)
let NSR_EW_INTEGRAL_SUM2 = prove
 (`!(f:num->num->real^3->real).
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
            ==> (\x. lift(f i j x)) integrable_on (:real^3))
     ==> (\x. lift(sum(1..3) (\i. sum(1..3) (\j. f i j x)))) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(sum(1..3) (\i. sum(1..3) (\j. f i j x))))) =
         sum(1..3) (\i. sum(1..3) (\j. drop(integral (:real^3) (\x. lift(f i j x)))))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> (\x. lift(sum(1..3) (\j. (f:num->num->real^3->real) i j x)))
              integrable_on (:real^3) /\
            drop(integral (:real^3) (\x. lift(sum(1..3) (\j. f i j x)))) =
            sum(1..3) (\j. drop(integral (:real^3) (\x. lift(f i j x))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(f:num->num->real^3->real) i`; `3`] NSR_EW_INTEGRAL_SUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i x. sum(1..3) (\j. (f:num->num->real^3->real) i j x)`; `3`]
                NSR_EW_INTEGRAL_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]);;

let NSR_EW_WEAK_ABSTRACT = prove
 (`!nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ (TU:num->real^3->real) TV (FF:num->real^3->real)
     (H:num->real^3->real) (DH:num->num->real^3->real) (DDH:num->num->real^3->real) r.
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> ((\s. U i (y + s % basis j)) has_real_derivative DU j i y)
                  (atreal (&0)) /\
                  ((\s. V i (y + s % basis j)) has_real_derivative DV j i y)
                  (atreal (&0)) /\
                  ((\s. DU j i (y + s % basis j)) has_real_derivative DDU j i y)
                  (atreal (&0)) /\
                  ((\s. DV j i (y + s % basis j)) has_real_derivative DDV j i y)
                  (atreal (&0)) /\
                  ((\s. H i (y + s % basis j)) has_real_derivative DH j i y)
                  (atreal (&0)) /\
                  ((\s. DH j i (y + s % basis j)) has_real_derivative DDH j i y)
                  (atreal (&0))) /\
     (!j y. 1 <= j /\ j <= 3
            ==> ((\s. P (y + s % basis j)) has_real_derivative DP j y) (atreal (&0)) /\
                ((\s. Q (y + s % basis j)) has_real_derivative DQ j y) (atreal (&0))) /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> U i real_continuous (at y) /\ V i real_continuous (at y) /\
                  DU j i real_continuous (at y) /\ DV j i real_continuous (at y) /\
                  DDU j i real_continuous (at y) /\ DDV j i real_continuous (at y) /\
                  H i real_continuous (at y) /\ DH j i real_continuous (at y) /\
                  DDH j i real_continuous (at y)) /\
     (!j y. 1 <= j /\ j <= 3
            ==> P real_continuous (at y) /\ Q real_continuous (at y) /\
                DP j real_continuous (at y) /\ DQ j real_continuous (at y)) /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ r <= norm y
              ==> H i y = &0 /\ DH j i y = &0 /\ DDH j i y = &0) /\
     (!i y. 1 <= i /\ i <= 3
            ==> TU i y + sum(1..3) (\j. U j y * DU j i y) =
                nu * sum(1..3) (\j. DDU j i y) - DP i y + FF i y /\
                TV i y + sum(1..3) (\j. V j y * DV j i y) =
                nu * sum(1..3) (\j. DDV j i y) - DQ i y + FF i y) /\
     (!y. sum(1..3) (\i. DU i i y) = &0 /\ sum(1..3) (\i. DV i i y) = &0)
     ==> drop(integral (:real^3)
                (\x. lift(sum(1..3) (\i. (TU i x - TV i x) * H i x)))) =
         drop(integral (:real^3)
                (\x. lift((P x - Q x) * sum(1..3) (\i. DH i i x)))) +
         sum(1..3) (\i. sum(1..3) (\j.
           drop(integral (:real^3)
                  (\x. lift((U i x * U j x - V i x * V j x) * DH j i x))))) +
         nu * drop(integral (:real^3)
                (\x. lift(sum(1..3) (\i. (U i x - V i x) *
                                          sum(1..3) (\j. DDH j i x)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D") (CONJUNCTS_THEN2 (LABEL_TAC "DP")
   (CONJUNCTS_THEN2 (LABEL_TAC "C") (CONJUNCTS_THEN2 (LABEL_TAC "CP")
   (CONJUNCTS_THEN2 (LABEL_TAC "S") (CONJUNCTS_THEN2 (LABEL_TAC "E") (LABEL_TAC "V"))))))) THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
          ==> (\x. lift(((U:num->real^3->real) i x * U j x -
                         (V:num->real^3->real) i x * V j x) *
                        (DH:num->num->real^3->real) j i x)) integrable_on (:real^3)`
  (LABEL_TAC "I2") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_EW_CS_INTEGRABLE THEN EXISTS_TAC `r:real` THEN
    CONJ_TAC THEN X_GEN_TAC `y:real^3` THENL
     [NSR_EW_USE "C" [`i:num`; `j:num`; `y:real^3`] THEN
      NSR_EW_USE "C" [`j:num`; `i:num`; `y:real^3`] THEN NSPU_RCONT_ASM_TAC;
      DISCH_TAC THEN NSR_EW_USE "S" [`i:num`; `j:num`; `y:real^3`] THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPEC
   `\i j x. ((U:num->real^3->real) i x * U j x - (V:num->real^3->real) i x * V j x) *
            (DH:num->num->real^3->real) j i x` NSR_EW_INTEGRAL_SUM2)) THEN
  ANTS_TAC THENL [USE_THEN "I2" MATCH_ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(((P:real^3->real) x - Q x) *
              sum(1..3) (\i. (DH:num->num->real^3->real) i i x)))
    integrable_on (:real^3) /\
    (\x. lift(sum(1..3) (\i. ((U:num->real^3->real) i x - (V:num->real^3->real) i x) *
                              sum(1..3) (\j. (DDH:num->num->real^3->real) j i x))))
    integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_EW_CS_INTEGRABLE THEN EXISTS_TAC `r:real` THEN
    CONJ_TAC THEN X_GEN_TAC `y:real^3` THEN REWRITE_TAC[SUM_3] THENL
     [NSR_EW_USE "CP" [`1`; `y:real^3`] THEN
      MAP_EVERY (fun (i,j) -> NSR_EW_USE "C" [i; j; `y:real^3`])
        [(`1`,`1`); (`2`,`2`); (`3`,`3`)] THEN
      NSPU_RCONT_ASM_TAC;
      DISCH_TAC THEN
      MAP_EVERY (fun (i,j) -> NSR_EW_USE "S" [i; j; `y:real^3`])
        [(`1`,`1`); (`2`,`2`); (`3`,`3`)] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MAP_EVERY (fun (i,j) -> NSR_EW_USE "C" [i; j; `y:real^3`])
        [(`1`,`1`); (`1`,`2`); (`1`,`3`); (`2`,`1`); (`2`,`2`); (`2`,`3`);
         (`3`,`1`); (`3`,`2`); (`3`,`3`)] THEN
      NSPU_RCONT_ASM_TAC;
      DISCH_TAC THEN
      MAP_EVERY (fun (i,j) -> NSR_EW_USE "S" [i; j; `y:real^3`])
        [(`1`,`1`); (`1`,`2`); (`1`,`3`); (`2`,`1`); (`2`,`2`); (`2`,`3`);
         (`3`,`1`); (`3`,`2`); (`3`,`3`)] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. sum(1..3) (\i. ((TU:num->real^3->real) i x - (TV:num->real^3->real) i x) *
                         (H:num->real^3->real) i x)`;
    `nsr_ew_wflux_d nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
                    (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
                    (DP:num->real^3->real) DQ (H:num->real^3->real)
                    (DH:num->num->real^3->real) (DDH:num->num->real^3->real)`;
    `\x. &1 * (((P:real^3->real) x - Q x) *
               sum(1..3) (\i. (DH:num->num->real^3->real) i i x)) +
         &1 * sum(1..3) (\i. sum(1..3) (\j. ((U:num->real^3->real) i x * U j x -
                                             (V:num->real^3->real) i x * V j x) *
                                            DH j i x)) +
         nu * sum(1..3) (\i. (U i x - V i x) *
                             sum(1..3) (\j. (DDH:num->num->real^3->real) j i x))`]
   NSR_EW_FLUX_SPLIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN MATCH_MP_TAC NSR_EW_IBP_UNIV THEN
      EXISTS_TAC `nsr_ew_wflux nu (U:num->real^3->real) V (DU:num->num->real^3->real) DV
                    (P:real^3->real) Q (H:num->real^3->real) (DH:num->num->real^3->real) j` THEN
      EXISTS_TAC `j:num` THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[ETA_AX] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `y:real^3` THEN
        MP_TAC(SPEC_ALL NSR_EW_WFLUX_CONT) THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
            NSR_EW_USE "C" [`i:num`; `j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
            NSR_EW_USE "CP" [`j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[]];
          SIMP_TAC[]];
        X_GEN_TAC `y:real^3` THEN
        MP_TAC(SPEC_ALL NSR_EW_WFLUX_CONT) THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
            NSR_EW_USE "C" [`i:num`; `j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
            NSR_EW_USE "CP" [`j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[]];
          SIMP_TAC[]];
        MATCH_MP_TAC NSR_EW_WFLUX_DERIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MAP_EVERY X_GEN_TAC [`i:num`; `y:real^3`] THEN STRIP_TAC THEN
          NSR_EW_USE "D" [`i:num`; `j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `y:real^3` THEN NSR_EW_USE "DP" [`j:num`; `y:real^3`] THEN
          ASM_REWRITE_TAC[]];
        X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
        MATCH_MP_TAC NSR_EW_WFLUX_ZERO THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        NSR_EW_USE "S" [`i:num`; `j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[]];
      MP_TAC(BETA_RULE(ISPECL
        [`\x. ((P:real^3->real) x - Q x) * sum(1..3) (\i. (DH:num->num->real^3->real) i i x)`;
         `\x. sum(1..3) (\i. sum(1..3) (\j. ((U:num->real^3->real) i x * U j x -
                                             (V:num->real^3->real) i x * V j x) *
                                            (DH:num->num->real^3->real) j i x))`;
         `\x. sum(1..3) (\i. ((U:num->real^3->real) i x - (V:num->real^3->real) i x) *
                              sum(1..3) (\j. (DDH:num->num->real^3->real) j i x))`;
         `&1`; `&1`; `nu:real`] NSR_EW_INTEGRAL_LIN3)) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:real^3` THEN MATCH_MP_TAC NSR_EW_WEAK_ALGEBRA THEN
      EXISTS_TAC `FF:num->real^3->real` THEN
      USE_THEN "V" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT STRIP_TAC THEN NSR_EW_USE "E" [`i:num`; `y:real^3`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. ((P:real^3->real) x - Q x) * sum(1..3) (\i. (DH:num->num->real^3->real) i i x)`;
     `\x. sum(1..3) (\i. sum(1..3) (\j. ((U:num->real^3->real) i x * U j x -
                                         (V:num->real^3->real) i x * V j x) *
                                        (DH:num->num->real^3->real) j i x))`;
     `\x. sum(1..3) (\i. ((U:num->real^3->real) i x - (V:num->real^3->real) i x) *
                          sum(1..3) (\j. (DDH:num->num->real^3->real) j i x))`;
     `&1`; `&1`; `nu:real`] NSR_EW_INTEGRAL_LIN3)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Fragment f5: target NSR_WEAK_FORMS, the weak divergence (H1) and the     *)
(* weak momentum equation (H2) of the difference w = u2 - u1 of two regular *)
(* solutions with the same force, at every t of [0,tmax].                   *)
(* ------------------------------------------------------------------------- *)

let NSR_EW_DOT_GRAD = prove
 (`!(a:real^3) b (phi:real^3->real^1) x.
     (a - b) dot nsr_grad phi x =
     sum(1..3) (\k. (a$k - b$k) * drop(partial_derivative k phi x))`,
  SIMP_TAC[nsr_grad; DOT_3; SUM_3; LAMBDA_BETA; DIMINDEX_3; ARITH;
           VECTOR_SUB_COMPONENT]);;

let NSR_EW_DOT_LAP = prove
 (`!(a:real^3) b (Phi:real^3->real^3) x.
     (a - b) dot nsr_lap Phi x =
     sum(1..3) (\i. (a$i - b$i) *
                    sum(1..3) (\j. partial_derivative j (partial_derivative j Phi) x$i))`,
  REWRITE_TAC[nsr_lap; DOT_3; SUM_3; VSUM_3; VECTOR_ADD_COMPONENT;
              VECTOR_SUB_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* (H1).                                                                     *)
let NSR_EW_WEAK_DIV = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
      (u2:real^3->real->real^3) (p2:real^3->real->real).
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2
     ==> nsr_weak_div tmax (\x t. u2 x t - u1 x t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nsr_regular; ns_equations_upto] THEN STRIP_TAC THEN
  REWRITE_TAC[nsr_weak_div; NSR_EW_DOT_GRAD] THEN
  MAP_EVERY X_GEN_TAC [`t:real`; `phi:real^3->real^1`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_EW_TEST_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (phi:real^3->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `t:real`] NSR_EW_FIELD_AT) THEN
  MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `t:real`] NSR_EW_FIELD_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D2") (LABEL_TAC "C2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D1") (LABEL_TAC "C1")) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`\k y. (u2:real^3->real->real^3) y t$k`; `\k y. (u1:real^3->real->real^3) y t$k`;
    `\j k y. ns_partial j (\x t. (u2:real^3->real->real^3) x t$k) y t`;
    `\j k y. ns_partial j (\x t. (u1:real^3->real->real^3) x t$k) y t`;
    `\y. drop((phi:real^3->real^1) y)`;
    `\k y. drop(partial_derivative k (phi:real^3->real^1) y)`; `r:real`]
   NSR_EW_DIV_ABSTRACT)) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "D2" [`k:num`; `k:num`; `y:real^3`] THEN
    NSR_EW_USE "D1" [`k:num`; `k:num`; `y:real^3`] THEN
    ASM_SIMP_TAC[NSR_EW_SMOOTH_LINE1];
    MAP_EVERY X_GEN_TAC [`k:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "C2" [`k:num`; `0`; `k:num`; `y:real^3`] THEN
    NSR_EW_USE "C1" [`k:num`; `0`; `k:num`; `y:real^3`] THEN
    ASM_SIMP_TAC[NSR_EW_SMOOTH_RCONT1; NSR_EW_SMOOTH_PARTIALS; ETA_AX];
    MAP_EVERY X_GEN_TAC [`k:num`; `y:real^3`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DROP_VEC];
    X_GEN_TAC `y:real^3` THEN ASM_SIMP_TAC[]]);;

(* The time derivative of the pairing with a time-independent field.       *)
let NSR_EW_PAIR_DERIV = prove
 (`!tmax (u1:real^3->real->real^3) (u2:real^3->real->real^3) (Phi:real^3->real^3) x s.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u1 x t$i)) /\
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u2 x t$i)) /\
     &0 <= s /\ s <= tmax
     ==> ((\s. (u2 x s - u1 x s) dot Phi x) has_real_derivative
          sum(1..3) (\i. (ns_partial 0 (\x t. u2 x t$i) x s -
                          ns_partial 0 (\x t. u1 x t$i) x s) * Phi x$i))
         (atreal s within real_interval[&0,tmax])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> ((\s. (u1:real^3->real->real^3) x s$i) has_real_derivative
             ns_partial 0 (\x t. u1 x t$i) x s) (atreal s within real_interval[&0,tmax]) /\
            ((\s. (u2:real^3->real->real^3) x s$i) has_real_derivative
             ns_partial 0 (\x t. u2 x t$i) x s) (atreal s within real_interval[&0,tmax])`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSPU_COMP_TIME THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun i ->
    STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
  REWRITE_TAC[DOT_3; SUM_3; VECTOR_SUB_COMPONENT] THEN
  NSPU_DIFF_ASM_TAC THEN REAL_ARITH_TAC);;

(* The value of the derivative in (H2): the abstract identity applied to    *)
(* the fixed-time slices.                                                   *)
let NSR_EW_WEAK_NS_VALUE = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
      (u2:real^3->real->real^3) (p2:real^3->real->real) (Phi:real^3->real^3) t.
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     nsr_test Phi /\ &0 <= t /\ t <= tmax
     ==> drop(integral (:real^3)
                (\x. lift(sum(1..3) (\i. (ns_partial 0 (\x t. u2 x t$i) x t -
                                          ns_partial 0 (\x t. u1 x t$i) x t) *
                                         Phi x$i)))) =
         drop(integral (:real^3)
                (\x. lift((p2 x t - p1 x t) *
                          sum(1..3) (\i. partial_derivative i Phi x$i)))) +
         sum(1..3) (\i. sum(1..3) (\j.
           drop(integral (:real^3)
                  (\x. lift((u2 x t$i * u2 x t$j - u1 x t$i * u1 x t$j) *
                            partial_derivative j Phi x$i))))) +
         nu * drop(integral (:real^3)
                (\x. lift(sum(1..3) (\i. (u2 x t$i - u1 x t$i) *
                    sum(1..3) (\j. partial_derivative j (partial_derivative j Phi) x$i)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nsr_regular; ns_equations_upto] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_EW_TEST_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Phi:real^3->real^3)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `t:real`] NSR_EW_FIELD_AT) THEN
  MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `t:real`] NSR_EW_FIELD_AT) THEN
  MP_TAC(ISPECL [`tmax:real`; `p1:real^3->real->real`; `t:real`] NSR_EW_SCALAR_AT) THEN
  MP_TAC(ISPECL [`tmax:real`; `p2:real^3->real->real`; `t:real`] NSR_EW_SCALAR_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "PD2") (LABEL_TAC "PC2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "PD1") (LABEL_TAC "PC1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D2") (LABEL_TAC "C2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D1") (LABEL_TAC "C1")) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`nu:real`;
    `\i y. (u2:real^3->real->real^3) y t$i`; `\i y. (u1:real^3->real->real^3) y t$i`;
    `\j i y. ns_partial j (\x t. (u2:real^3->real->real^3) x t$i) y t`;
    `\j i y. ns_partial j (\x t. (u1:real^3->real->real^3) x t$i) y t`;
    `\j i y. ns_partial j (ns_partial j (\x t. (u2:real^3->real->real^3) x t$i)) y t`;
    `\j i y. ns_partial j (ns_partial j (\x t. (u1:real^3->real->real^3) x t$i)) y t`;
    `\y. (p2:real^3->real->real) y t`; `\y. (p1:real^3->real->real) y t`;
    `\j y. ns_partial j (p2:real^3->real->real) y t`;
    `\j y. ns_partial j (p1:real^3->real->real) y t`;
    `\i y. ns_partial 0 (\x t. (u2:real^3->real->real^3) x t$i) y t`;
    `\i y. ns_partial 0 (\x t. (u1:real^3->real->real^3) x t$i) y t`;
    `\i y. (f:real^3->real->real^3) y t$i`;
    `\i y. (Phi:real^3->real^3) y$i`;
    `\j i y. partial_derivative j (Phi:real^3->real^3) y$i`;
    `\j i y. partial_derivative j (partial_derivative j (Phi:real^3->real^3)) y$i`;
    `r:real`] NSR_EW_WEAK_ABSTRACT)) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "D2" [`i:num`; `j:num`; `y:real^3`] THEN
    NSR_EW_USE "D1" [`i:num`; `j:num`; `y:real^3`] THEN
    ASM_SIMP_TAC[NSR_EW_SMOOTH_LINE; NSR_EW_SMOOTH_PARTIALS; ETA_AX];
    MAP_EVERY X_GEN_TAC [`j:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "PD2" [`j:num`; `y:real^3`] THEN
    NSR_EW_USE "PD1" [`j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "C2" [`i:num`; `j:num`; `j:num`; `y:real^3`] THEN
    NSR_EW_USE "C1" [`i:num`; `j:num`; `j:num`; `y:real^3`] THEN
    ASM_SIMP_TAC[NSR_EW_SMOOTH_RCONT; NSR_EW_SMOOTH_PARTIALS; ETA_AX];
    MAP_EVERY X_GEN_TAC [`j:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "PC2" [`j:num`; `y:real^3`] THEN
    NSR_EW_USE "PC1" [`j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `y:real^3`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[VEC_COMPONENT];
    MAP_EVERY X_GEN_TAC [`i:num`; `y:real^3`] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:real^3` THEN ASM_SIMP_TAC[]]);;

(* (H2).                                                                     *)
let NSR_EW_WEAK_NS = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
      (u2:real^3->real->real^3) (p2:real^3->real->real).
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2
     ==> nsr_weak_ns nu tmax (\x t. u2 x t - u1 x t) (\x t. p2 x t - p1 x t)
                     (\i j x t. u2 x t$i * u2 x t$j - u1 x t$i * u1 x t$j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[nsr_weak_ns; nsr_div; NSR_EW_DOT_LAP] THEN
  MAP_EVERY X_GEN_TAC [`Phi:real^3->real^3`; `t:real`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NSR_EW_WEAK_NS_VALUE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_EW_TEST_SUPPORT) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (Phi:real^3->real^3)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[nsr_regular]) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x s. ((u2:real^3->real->real^3) x s - (u1:real^3->real->real^3) x s) dot
           (Phi:real^3->real^3) x`;
    `\x s. sum(1..3) (\i. (ns_partial 0 (\x t. (u2:real^3->real->real^3) x t$i) x s -
                           ns_partial 0 (\x t. (u1:real^3->real->real^3) x t$i) x s) *
                          (Phi:real^3->real^3) x$i)`;
    `r:real`; `tmax:real`; `t:real`] NSR_EW_PARAM_UNIV)) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_EW_PAIR_DERIV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NSPU_RCONT_WITHIN_ON THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `z:real^(3,1)finite_sum`]
                  NSR_EW_SLAB_LEAVES) THEN
    MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `z:real^(3,1)finite_sum`]
                  NSR_EW_SLAB_LEAVES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    MAP_EVERY (fun i ->
      MP_TAC(BETA_RULE(ISPECL
        [mk_abs(`y:real^3`, mk_comb(mk_comb(`($):real^3->num->real`,
                                            `(Phi:real^3->real^3) y`), i));
         `{z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}`;
         `z:real^(3,1)finite_sum`] NSR_EW_RCONT_FST)) THEN
      ASM_SIMP_TAC[NSR_EW_SMOOTH_RCONT] THEN DISCH_TAC) [`1`; `2`; `3`] THEN
    REWRITE_TAC[SUM_3] THEN NSR_EW_RCONT_ASM_TAC;
    MAP_EVERY X_GEN_TAC [`s:real`; `y:real^3`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `s:real`; `y:real^3`]
                  NSR_EW_TIME_LEAVES) THEN
    MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `s:real`; `y:real^3`]
                  NSR_EW_TIME_LEAVES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    MAP_EVERY (fun i ->
      MP_TAC(ISPECL [`Phi:real^3->real^3`; i; `y:real^3`] NSR_EW_SMOOTH_RCONT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) [`1`; `2`; `3`] THEN
    REWRITE_TAC[DOT_3; VECTOR_SUB_COMPONENT] THEN NSR_EW_RCONT_ASM_TAC;
    MAP_EVERY X_GEN_TAC [`y:real^3`; `s:real`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DOT_RZERO; VEC_COMPONENT; REAL_MUL_RZERO; SUM_0];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let NSR_WEAK_FORMS = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
      (u2:real^3->real->real^3) (p2:real^3->real->real).
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2
     ==> nsr_weak_div tmax (\x t. u2 x t - u1 x t) /\
         nsr_weak_ns nu tmax (\x t. u2 x t - u1 x t) (\x t. p2 x t - p1 x t)
                     (\i j x t. u2 x t$i * u2 x t$j - u1 x t$i * u1 x t$j)`,
  MESON_TAC[NSR_EW_WEAK_DIV; NSR_EW_WEAK_NS]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f6: the weighted energy identity for abstract fields at a fixed *)
(* time (notation of f4, plus a weight C with first partials DC j and       *)
(* second partials DDC j along coordinate j).  The energy flux              *)
(* nsr_ew_eflux ... j is the j-th component of                              *)
(*   2 nu C (grad w)^T w - nu |w|^2 grad C - C |w|^2 U - 2 C pi w,           *)
(* w = U - V, pi = P - Q, and nsr_ew_eflux_d ... j its derivative along     *)
(* coordinate j (the integrations by parts (a)-(c) of the proof).            *)
(* ------------------------------------------------------------------------- *)

let nsr_ew_eflux = new_definition
 `nsr_ew_eflux nu (C:real^3->real) (DC:num->real^3->real) (U:num->real^3->real) V
               (DU:num->num->real^3->real) DV (P:real^3->real) Q j =
    \y:real^3. &2 * nu * C y * sum(1..3) (\i. (U i y - V i y) * (DU j i y - DV j i y)) -
               nu * DC j y * sum(1..3) (\i. (U i y - V i y) pow 2) -
               C y * U j y * sum(1..3) (\i. (U i y - V i y) pow 2) -
               &2 * C y * (U j y - V j y) * (P y - Q y)`;;

let nsr_ew_eflux_d = new_definition
 `nsr_ew_eflux_d nu (C:real^3->real) (DC:num->real^3->real) (DDC:num->real^3->real)
                 (U:num->real^3->real) V (DU:num->num->real^3->real) DV
                 (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
                 (DP:num->real^3->real) DQ j =
    \y:real^3.
      &2 * nu * (DC j y * sum(1..3) (\i. (U i y - V i y) * (DU j i y - DV j i y)) +
                 C y * sum(1..3) (\i. (DU j i y - DV j i y) pow 2 +
                                      (U i y - V i y) * (DDU j i y - DDV j i y))) -
      nu * (DDC j y * sum(1..3) (\i. (U i y - V i y) pow 2) +
            DC j y * sum(1..3) (\i. &2 * (U i y - V i y) * (DU j i y - DV j i y))) -
      (DC j y * U j y * sum(1..3) (\i. (U i y - V i y) pow 2) +
       C y * DU j j y * sum(1..3) (\i. (U i y - V i y) pow 2) +
       C y * U j y * sum(1..3) (\i. &2 * (U i y - V i y) * (DU j i y - DV j i y))) -
      &2 * (DC j y * (U j y - V j y) * (P y - Q y) +
            C y * (DU j j y - DV j j y) * (P y - Q y) +
            C y * (U j y - V j y) * (DP j y - DQ j y))`;;

let NSR_EW_EFLUX_DERIV = prove
 (`!nu (C:real^3->real) (DC:num->real^3->real) (DDC:num->real^3->real)
     (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ j.
     1 <= j /\ j <= 3 /\
     (!i y. 1 <= i /\ i <= 3
            ==> ((\s. U i (y + s % basis j)) has_real_derivative DU j i y)
                (atreal (&0)) /\
                ((\s. V i (y + s % basis j)) has_real_derivative DV j i y)
                (atreal (&0)) /\
                ((\s. DU j i (y + s % basis j)) has_real_derivative DDU j i y)
                (atreal (&0)) /\
                ((\s. DV j i (y + s % basis j)) has_real_derivative DDV j i y)
                (atreal (&0))) /\
     (!y. ((\s. C (y + s % basis j)) has_real_derivative DC j y) (atreal (&0)) /\
          ((\s. DC j (y + s % basis j)) has_real_derivative DDC j y) (atreal (&0)) /\
          ((\s. P (y + s % basis j)) has_real_derivative DP j y) (atreal (&0)) /\
          ((\s. Q (y + s % basis j)) has_real_derivative DQ j y) (atreal (&0)))
     ==> !y. ((\s. nsr_ew_eflux nu C DC U V DU DV P Q j (y + s % basis j))
              has_real_derivative
              nsr_ew_eflux_d nu C DC DDC U V DU DV DDU DDV P Q DP DQ j y)
             (atreal (&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "D") (LABEL_TAC "P")))) THEN
  X_GEN_TAC `y:real^3` THEN
  REWRITE_TAC[nsr_ew_eflux; nsr_ew_eflux_d; SUM_3] THEN
  USE_THEN "P" (STRIP_ASSUME_TAC o SPEC `y:real^3`) THEN
  USE_THEN "D" (fun th ->
    MAP_EVERY (fun i -> STRIP_ASSUME_TAC
                 (REWRITE_RULE[ARITH] (SPECL [i; `y:real^3`] th)))
              [`1`; `2`; `3`]) THEN
  USE_THEN "D" (fun th -> STRIP_ASSUME_TAC
    (MP (SPECL [`j:num`; `y:real^3`] th)
        (CONJ (ASSUME `1 <= j`) (ASSUME `j <= 3`)))) THEN
  NSPU_DIFF_ASM_TAC THEN REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
  CONV_TAC REAL_RING);;

let NSR_EW_EFLUX_CONT = prove
 (`!nu (C:real^3->real) (DC:num->real^3->real) (DDC:num->real^3->real)
     (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ j y.
     1 <= j /\ j <= 3 /\
     (!i. 1 <= i /\ i <= 3
          ==> U i real_continuous (at y) /\ V i real_continuous (at y) /\
              DU j i real_continuous (at y) /\ DV j i real_continuous (at y) /\
              DDU j i real_continuous (at y) /\ DDV j i real_continuous (at y)) /\
     C real_continuous (at y) /\ DC j real_continuous (at y) /\
     DDC j real_continuous (at y) /\
     P real_continuous (at y) /\ Q real_continuous (at y) /\
     DP j real_continuous (at y) /\ DQ j real_continuous (at y)
     ==> nsr_ew_eflux nu C DC U V DU DV P Q j real_continuous (at y) /\
         nsr_ew_eflux_d nu C DC DDC U V DU DV DDU DDV P Q DP DQ j
           real_continuous (at y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "C") STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[nsr_ew_eflux; nsr_ew_eflux_d; SUM_3] THEN
  USE_THEN "C" (fun th ->
    MAP_EVERY (fun i -> STRIP_ASSUME_TAC (REWRITE_RULE[ARITH] (SPEC i th)))
              [`1`; `2`; `3`]) THEN
  USE_THEN "C" (fun th -> STRIP_ASSUME_TAC
    (MP (SPEC `j:num` th) (CONJ (ASSUME `1 <= j`) (ASSUME `j <= 3`)))) THEN
  CONJ_TAC THEN NSPU_RCONT_ASM_TAC);;

let NSR_EW_EFLUX_ZERO = prove
 (`!nu (C:real^3->real) (DC:num->real^3->real) (DDC:num->real^3->real)
     (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ j y.
     C y = &0 /\ DC j y = &0 /\ DDC j y = &0
     ==> nsr_ew_eflux nu C DC U V DU DV P Q j y = &0 /\
         nsr_ew_eflux_d nu C DC DDC U V DU DV DDU DDV P Q DP DQ j y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[nsr_ew_eflux; nsr_ew_eflux_d] THEN REAL_ARITH_TAC);;

(* The pointwise energy identity (3.4) before integration.                  *)
let NSR_EW_ENERGY_ALGEBRA = prove
 (`!nu (C:real^3->real) (DC:num->real^3->real) (DDC:num->real^3->real)
     (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ (TU:num->real^3->real) TV (FF:num->real^3->real) y.
     (!i. 1 <= i /\ i <= 3
          ==> TU i y + sum(1..3) (\j. U j y * DU j i y) =
              nu * sum(1..3) (\j. DDU j i y) - DP i y + FF i y /\
              TV i y + sum(1..3) (\j. V j y * DV j i y) =
              nu * sum(1..3) (\j. DDV j i y) - DQ i y + FF i y) /\
     sum(1..3) (\i. DU i i y) = &0 /\ sum(1..3) (\i. DV i i y) = &0
     ==> &2 * (C y * sum(1..3) (\i. (U i y - V i y) * (TU i y - TV i y))) =
         sum(1..3) (\j. nsr_ew_eflux_d nu C DC DDC U V DU DV DDU DDV P Q DP DQ j y) +
         --(&2 * nu) *
           (C y * sum(1..3) (\j. sum(1..3) (\i. (DU j i y - DV j i y) pow 2))) +
         nu * (sum(1..3) (\j. DDC j y) * sum(1..3) (\i. (U i y - V i y) pow 2)) +
         &1 * (sum(1..3) (\k. DC k y * U k y) * sum(1..3) (\i. (U i y - V i y) pow 2)) +
         &2 * ((P y - Q y) * sum(1..3) (\k. DC k y * (U k y - V k y))) +
         --(&2) * (C y * sum(1..3) (\i. sum(1..3) (\j.
                     (U i y - V i y) * (U j y - V j y) * DV j i y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E") MP_TAC) THEN
  REWRITE_TAC[SUM_3] THEN STRIP_TAC THEN
  USE_THEN "E" (fun th ->
    MAP_EVERY (fun i -> STRIP_ASSUME_TAC
                 (REWRITE_RULE[ARITH; SUM_3] (SPEC i th)))
              [`1`; `2`; `3`]) THEN
  REMOVE_THEN "E" (K ALL_TAC) THEN
  REWRITE_TAC[nsr_ew_eflux_d; SUM_3] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING);;

(* Continuity and support instances used below.                             *)
let NSR_EW_ALL_PAIRS =
  [(`1`,`1`); (`1`,`2`); (`1`,`3`); (`2`,`1`); (`2`,`2`); (`2`,`3`);
   (`3`,`1`); (`3`,`2`); (`3`,`3`)];;

let NSR_EW_ENERGY_ABSTRACT = prove
 (`!nu (C:real^3->real) (DC:num->real^3->real) (DDC:num->real^3->real)
     (U:num->real^3->real) V (DU:num->num->real^3->real) DV
     (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
     (DP:num->real^3->real) DQ (TU:num->real^3->real) TV (FF:num->real^3->real) r.
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> ((\s. U i (y + s % basis j)) has_real_derivative DU j i y)
                  (atreal (&0)) /\
                  ((\s. V i (y + s % basis j)) has_real_derivative DV j i y)
                  (atreal (&0)) /\
                  ((\s. DU j i (y + s % basis j)) has_real_derivative DDU j i y)
                  (atreal (&0)) /\
                  ((\s. DV j i (y + s % basis j)) has_real_derivative DDV j i y)
                  (atreal (&0))) /\
     (!j y. 1 <= j /\ j <= 3
            ==> ((\s. C (y + s % basis j)) has_real_derivative DC j y) (atreal (&0)) /\
                ((\s. DC j (y + s % basis j)) has_real_derivative DDC j y)
                (atreal (&0)) /\
                ((\s. P (y + s % basis j)) has_real_derivative DP j y) (atreal (&0)) /\
                ((\s. Q (y + s % basis j)) has_real_derivative DQ j y) (atreal (&0))) /\
     (!i j y. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> U i real_continuous (at y) /\ V i real_continuous (at y) /\
                  DU j i real_continuous (at y) /\ DV j i real_continuous (at y) /\
                  DDU j i real_continuous (at y) /\ DDV j i real_continuous (at y)) /\
     (!j y. 1 <= j /\ j <= 3
            ==> C real_continuous (at y) /\ DC j real_continuous (at y) /\
                DDC j real_continuous (at y) /\
                P real_continuous (at y) /\ Q real_continuous (at y) /\
                DP j real_continuous (at y) /\ DQ j real_continuous (at y)) /\
     (!j y. 1 <= j /\ j <= 3 /\ r <= norm y
            ==> C y = &0 /\ DC j y = &0 /\ DDC j y = &0) /\
     (!i y. 1 <= i /\ i <= 3
            ==> TU i y + sum(1..3) (\j. U j y * DU j i y) =
                nu * sum(1..3) (\j. DDU j i y) - DP i y + FF i y /\
                TV i y + sum(1..3) (\j. V j y * DV j i y) =
                nu * sum(1..3) (\j. DDV j i y) - DQ i y + FF i y) /\
     (!y. sum(1..3) (\i. DU i i y) = &0 /\ sum(1..3) (\i. DV i i y) = &0)
     ==> drop(integral (:real^3)
                (\x. lift(&2 * (C x * sum(1..3) (\i. (U i x - V i x) *
                                                     (TU i x - TV i x)))))) =
         --(&2 * nu) *
           drop(integral (:real^3)
                  (\x. lift(C x * sum(1..3) (\j. sum(1..3) (\i.
                                    (DU j i x - DV j i x) pow 2))))) +
         nu * drop(integral (:real^3)
                (\x. lift(sum(1..3) (\j. DDC j x) *
                          sum(1..3) (\i. (U i x - V i x) pow 2)))) +
         &1 * drop(integral (:real^3)
                (\x. lift(sum(1..3) (\k. DC k x * U k x) *
                          sum(1..3) (\i. (U i x - V i x) pow 2)))) +
         &2 * drop(integral (:real^3)
                (\x. lift((P x - Q x) * sum(1..3) (\k. DC k x * (U k x - V k x))))) +
         --(&2) * drop(integral (:real^3)
                (\x. lift(C x * sum(1..3) (\i. sum(1..3) (\j.
                            (U i x - V i x) * (U j x - V j x) * DV j i x)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D") (CONJUNCTS_THEN2 (LABEL_TAC "DC")
   (CONJUNCTS_THEN2 (LABEL_TAC "C") (CONJUNCTS_THEN2 (LABEL_TAC "CC")
   (CONJUNCTS_THEN2 (LABEL_TAC "S") (CONJUNCTS_THEN2 (LABEL_TAC "E") (LABEL_TAC "V"))))))) THEN
  SUBGOAL_THEN
   `(\x. lift((C:real^3->real) x *
              sum(1..3) (\j. sum(1..3) (\i. ((DU:num->num->real^3->real) j i x -
                                             (DV:num->num->real^3->real) j i x) pow 2))))
      integrable_on (:real^3) /\
    (\x. lift(sum(1..3) (\j. (DDC:num->real^3->real) j x) *
              sum(1..3) (\i. ((U:num->real^3->real) i x - (V:num->real^3->real) i x) pow 2)))
      integrable_on (:real^3) /\
    (\x. lift(sum(1..3) (\k. (DC:num->real^3->real) k x * (U:num->real^3->real) k x) *
              sum(1..3) (\i. (U i x - (V:num->real^3->real) i x) pow 2)))
      integrable_on (:real^3) /\
    (\x. lift(((P:real^3->real) x - Q x) *
              sum(1..3) (\k. (DC:num->real^3->real) k x *
                             ((U:num->real^3->real) k x - (V:num->real^3->real) k x))))
      integrable_on (:real^3) /\
    (\x. lift((C:real^3->real) x *
              sum(1..3) (\i. sum(1..3) (\j. ((U:num->real^3->real) i x -
                                             (V:num->real^3->real) i x) * (U j x - V j x) *
                                            (DV:num->num->real^3->real) j i x))))
      integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NSR_EW_CS_INTEGRABLE THEN EXISTS_TAC `r:real` THEN
    CONJ_TAC THEN X_GEN_TAC `y:real^3` THENL
     [ALL_TAC; DISCH_TAC; ALL_TAC; DISCH_TAC; ALL_TAC; DISCH_TAC; ALL_TAC; DISCH_TAC;
      ALL_TAC; DISCH_TAC] THEN
    REWRITE_TAC[SUM_3] THEN
    TRY(MAP_EVERY (fun j -> NSR_EW_USE "S" [j; `y:real^3`]) [`1`; `2`; `3`] THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC THEN NO_TAC) THEN
    MAP_EVERY (fun (i,j) -> NSR_EW_USE "C" [i; j; `y:real^3`]) NSR_EW_ALL_PAIRS THEN
    MAP_EVERY (fun j -> NSR_EW_USE "CC" [j; `y:real^3`]) [`1`; `2`; `3`] THEN
    NSPU_RCONT_ASM_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. &2 * ((C:real^3->real) x *
               sum(1..3) (\i. ((U:num->real^3->real) i x - (V:num->real^3->real) i x) *
                              ((TU:num->real^3->real) i x - (TV:num->real^3->real) i x)))`;
    `nsr_ew_eflux_d nu (C:real^3->real) (DC:num->real^3->real) (DDC:num->real^3->real)
                    (U:num->real^3->real) V (DU:num->num->real^3->real) DV
                    (DDU:num->num->real^3->real) DDV (P:real^3->real) Q
                    (DP:num->real^3->real) DQ`;
    `\x. --(&2 * nu) *
           ((C:real^3->real) x *
            sum(1..3) (\j. sum(1..3) (\i. ((DU:num->num->real^3->real) j i x -
                                           (DV:num->num->real^3->real) j i x) pow 2))) +
         nu * (sum(1..3) (\j. (DDC:num->real^3->real) j x) *
               sum(1..3) (\i. ((U:num->real^3->real) i x - (V:num->real^3->real) i x) pow 2)) +
         &1 * (sum(1..3) (\k. (DC:num->real^3->real) k x * U k x) *
               sum(1..3) (\i. (U i x - V i x) pow 2)) +
         &2 * (((P:real^3->real) x - Q x) * sum(1..3) (\k. DC k x * (U k x - V k x))) +
         --(&2) * (C x * sum(1..3) (\i. sum(1..3) (\j.
                     (U i x - V i x) * (U j x - V j x) * DV j i x)))`]
   NSR_EW_FLUX_SPLIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN MATCH_MP_TAC NSR_EW_IBP_UNIV THEN
      EXISTS_TAC `nsr_ew_eflux nu (C:real^3->real) (DC:num->real^3->real)
                    (U:num->real^3->real) V (DU:num->num->real^3->real) DV
                    (P:real^3->real) Q j` THEN
      EXISTS_TAC `j:num` THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[ETA_AX] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `y:real^3` THEN
        MP_TAC(SPEC_ALL NSR_EW_EFLUX_CONT) THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
            NSR_EW_USE "C" [`i:num`; `j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
            NSR_EW_USE "CC" [`j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[]];
          SIMP_TAC[]];
        X_GEN_TAC `y:real^3` THEN
        MP_TAC(SPEC_ALL NSR_EW_EFLUX_CONT) THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
            NSR_EW_USE "C" [`i:num`; `j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
            NSR_EW_USE "CC" [`j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[]];
          SIMP_TAC[]];
        MATCH_MP_TAC NSR_EW_EFLUX_DERIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MAP_EVERY X_GEN_TAC [`i:num`; `y:real^3`] THEN STRIP_TAC THEN
          NSR_EW_USE "D" [`i:num`; `j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `y:real^3` THEN NSR_EW_USE "DC" [`j:num`; `y:real^3`] THEN
          ASM_REWRITE_TAC[]];
        X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
        MATCH_MP_TAC NSR_EW_EFLUX_ZERO THEN
        NSR_EW_USE "S" [`j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[]];
      MP_TAC(BETA_RULE(ISPECL
        [`\x. (C:real^3->real) x *
              sum(1..3) (\j. sum(1..3) (\i. ((DU:num->num->real^3->real) j i x -
                                             (DV:num->num->real^3->real) j i x) pow 2))`;
         `\x. sum(1..3) (\j. (DDC:num->real^3->real) j x) *
              sum(1..3) (\i. ((U:num->real^3->real) i x - (V:num->real^3->real) i x) pow 2)`;
         `\x. sum(1..3) (\k. (DC:num->real^3->real) k x * (U:num->real^3->real) k x) *
              sum(1..3) (\i. (U i x - (V:num->real^3->real) i x) pow 2)`;
         `\x. ((P:real^3->real) x - Q x) *
              sum(1..3) (\k. (DC:num->real^3->real) k x *
                             ((U:num->real^3->real) k x - (V:num->real^3->real) k x))`;
         `\x. (C:real^3->real) x *
              sum(1..3) (\i. sum(1..3) (\j. ((U:num->real^3->real) i x -
                                             (V:num->real^3->real) i x) * (U j x - V j x) *
                                            (DV:num->num->real^3->real) j i x))`;
         `--(&2 * nu)`; `nu:real`; `&1`; `&2`; `--(&2)`] NSR_EW_INTEGRAL_LIN5)) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:real^3` THEN MATCH_MP_TAC NSR_EW_ENERGY_ALGEBRA THEN
      EXISTS_TAC `FF:num->real^3->real` THEN
      USE_THEN "V" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT STRIP_TAC THEN NSR_EW_USE "E" [`i:num`; `y:real^3`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. (C:real^3->real) x *
          sum(1..3) (\j. sum(1..3) (\i. ((DU:num->num->real^3->real) j i x -
                                         (DV:num->num->real^3->real) j i x) pow 2))`;
     `\x. sum(1..3) (\j. (DDC:num->real^3->real) j x) *
          sum(1..3) (\i. ((U:num->real^3->real) i x - (V:num->real^3->real) i x) pow 2)`;
     `\x. sum(1..3) (\k. (DC:num->real^3->real) k x * (U:num->real^3->real) k x) *
          sum(1..3) (\i. (U i x - (V:num->real^3->real) i x) pow 2)`;
     `\x. ((P:real^3->real) x - Q x) *
          sum(1..3) (\k. (DC:num->real^3->real) k x *
                         ((U:num->real^3->real) k x - (V:num->real^3->real) k x))`;
     `\x. (C:real^3->real) x *
          sum(1..3) (\i. sum(1..3) (\j. ((U:num->real^3->real) i x -
                                         (V:num->real^3->real) i x) * (U j x - V j x) *
                                        (DV:num->num->real^3->real) j i x))`;
     `--(&2 * nu)`; `nu:real`; `&1`; `&2`; `--(&2)`] NSR_EW_INTEGRAL_LIN5)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f7: target NSR_WEIGHTED_ENERGY_IDENTITY, the weighted energy    *)
(* identity (3.4) with weight psi_R^8 at every t of [0,tmax]: the abstract  *)
(* identity of f6 applied to the fixed-time slices, the weight and its      *)
(* partials, and the vocabulary of ns_m6_base (nsr_diss, nsr_lap,           *)
(* nsr_fluxtest) unfolded.  The slice gradient in nsr_diss is identified    *)
(* with the classical partials by NSR_SLICE_SMOOTH_FIELD (unit nsr_bridge). *)
(* ------------------------------------------------------------------------- *)

let NSR_EW_DROP_LAP = prove
 (`!(f:real^3->real^1) x.
     drop(nsr_lap f x) =
     sum(1..3) (\j. drop(partial_derivative j (partial_derivative j f) x))`,
  REWRITE_TAC[nsr_lap; DROP_VSUM; o_DEF]);;

let NSR_EW_CUT8_LINE = prove
 (`!R. &0 < R
       ==> !j y. ((\s. nsr_cut R (y + s % basis j) pow 8) has_real_derivative
                  drop(partial_derivative j (\y. lift(nsr_cut R y pow 8)) y))
                 (atreal (&0)) /\
                 ((\s. drop(partial_derivative j (\y. lift(nsr_cut R y pow 8))
                                               (y + s % basis j)))
                  has_real_derivative
                  drop(partial_derivative j (partial_derivative j
                                               (\y. lift(nsr_cut R y pow 8))) y))
                 (atreal (&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NSR_EW_CUT8_SMOOTH) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\y:real^3. lift(nsr_cut R y pow 8)`; `j:num`; `y:real^3`]
                  NSR_EW_SMOOTH_LINE1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    MATCH_MP_TAC NSR_EW_SMOOTH_LINE1 THEN ASM_SIMP_TAC[NSR_EW_SMOOTH_PARTIALS]]);;

let NSR_EW_CUT8_CONT = prove
 (`!R. &0 < R
       ==> !j y. (\y. nsr_cut R y pow 8) real_continuous (at y) /\
                 (\y. drop(partial_derivative j (\y. lift(nsr_cut R y pow 8)) y))
                   real_continuous (at y) /\
                 (\y. drop(partial_derivative j (partial_derivative j
                                                   (\y. lift(nsr_cut R y pow 8))) y))
                   real_continuous (at y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NSR_EW_CUT8_SMOOTH) THEN
  ASM_SIMP_TAC[NSR_EW_CUT8_RCONT] THEN CONJ_TAC THEN
  MATCH_MP_TAC NSR_EW_SMOOTH_RCONT1 THEN
  ASM_SIMP_TAC[NSR_EW_SMOOTH_PARTIALS; ETA_AX]);;

(* The squared gradient of the difference slice in classical partials.     *)
let NSR_EW_GRADSQ_SLICE = prove
 (`!tmax (u1:real^3->real->real^3) (u2:real^3->real->real^3) t x.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u1 x t$i)) /\
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u2 x t$i)) /\
     &0 <= t /\ t <= tmax
     ==> nsr_gradsq (\x. u2 x t - u1 x t) x =
         sum(1..3) (\j. sum(1..3) (\i. (ns_partial j (\x t. u2 x t$i) x t -
                                        ns_partial j (\x t. u1 x t$i) x t) pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `t:real`]
                NSR_SLICE_SMOOTH_FIELD) THEN
  MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `t:real`]
                NSR_SLICE_SMOOTH_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "P2") (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "P1") (K ALL_TAC))) THEN
  REWRITE_TAC[nsr_gradsq] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(BETA_RULE(ISPECL [`j:num`; `\x:real^3. (u2:real^3->real->real^3) x t`;
                           `\x:real^3. (u1:real^3->real->real^3) x t`; `x:real^3`]
                          PARTIAL_DERIVATIVE_SUB)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NSR_EW_NORM_SUB_POW2] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  NSR_EW_USE "P2" [`j:num`; `i:num`; `x:real^3`] THEN
  NSR_EW_USE "P1" [`j:num`; `i:num`; `x:real^3`] THEN
  ASM_REWRITE_TAC[]);;

(* The square of the weighted dissipation A_R of the difference.            *)
let NSR_EW_DISS_POW2 = prove
 (`!tmax (u1:real^3->real->real^3) (u2:real^3->real->real^3) R t.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u1 x t$i)) /\
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u2 x t$i)) /\
     &0 < R /\ &0 <= t /\ t <= tmax
     ==> nsr_diss R (\x. u2 x t - u1 x t) pow 2 =
         drop(integral (:real^3)
                (\x. lift(nsr_cut R x pow 8 *
                          sum(1..3) (\j. sum(1..3) (\i.
                            (ns_partial j (\x t. u2 x t$i) x t -
                             ns_partial j (\x t. u1 x t$i) x t) pow 2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `u2:real^3->real->real^3`;
                 `t:real`] NSR_EW_GRADSQ_SLICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[nsr_diss] THEN MATCH_MP_TAC SQRT_POW_2 THEN
  MATCH_MP_TAC INTEGRAL_DROP_POS THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSR_EW_CS_INTEGRABLE THEN EXISTS_TAC `&3 * R` THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real^3` THEN
      MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `t:real`] NSR_EW_FIELD_AT) THEN
      MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `t:real`] NSR_EW_FIELD_AT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(LABEL_TAC "C2" o CONJUNCT2) THEN DISCH_THEN(LABEL_TAC "C1" o CONJUNCT2) THEN
      MAP_EVERY (fun (i,k) -> NSR_EW_USE "C2" [i; `0`; k; `y:real^3`] THEN
                              NSR_EW_USE "C1" [i; `0`; k; `y:real^3`]) NSR_EW_ALL_PAIRS THEN
      MP_TAC(SPEC `R:real` NSR_EW_CUT8_RCONT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o SPEC `y:real^3`) THEN
      REWRITE_TAC[SUM_3] THEN NSPU_RCONT_ASM_TAC;
      X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
      MP_TAC(SPEC `R:real` NSR_EW_CUT8_SUPPORT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN ASM_SIMP_TAC[REAL_MUL_LZERO]];
    X_GEN_TAC `y:real^3` THEN REWRITE_TAC[IN_UNIV; LIFT_DROP] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[nsr_cut; SMOOTH_BUMP_BOUNDS];
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[REAL_LE_POW_2]]]);;

(* The rate integrand psi^8 w . dt w is integrable at each time.            *)
let NSR_EW_RATE_INTEGRABLE = prove
 (`!tmax (u1:real^3->real->real^3) (u2:real^3->real->real^3) R t.
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u1 x t$i)) /\
     (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u2 x t$i)) /\
     &0 < R /\ &0 <= t /\ t <= tmax
     ==> (\x. lift(nsr_cut R x pow 8 *
                   sum(1..3) (\i. (u2 x t$i - u1 x t$i) *
                                  (ns_partial 0 (\x t. u2 x t$i) x t -
                                   ns_partial 0 (\x t. u1 x t$i) x t))))
         integrable_on (:real^3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NSR_EW_CS_INTEGRABLE THEN EXISTS_TAC `&3 * R` THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^3` THEN
    MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `t:real`; `y:real^3`]
                  NSR_EW_TIME_LEAVES) THEN
    MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `t:real`; `y:real^3`]
                  NSR_EW_TIME_LEAVES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun i ->
      STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC i th))) [`1`; `2`; `3`]) THEN
    MP_TAC(SPEC `R:real` NSR_EW_CUT8_RCONT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SPEC `y:real^3`) THEN
    REWRITE_TAC[SUM_3] THEN NSR_EW_RCONT_ASM_TAC;
    X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
    MP_TAC(SPEC `R:real` NSR_EW_CUT8_SUPPORT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_MUL_LZERO]]);;

(* The abstract identity of f6 for the fixed-time slices.                   *)
let NSR_EW_ENERGY_SLICES = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
      (u2:real^3->real->real^3) (p2:real^3->real->real) R t.
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     &0 < R /\ &0 <= t /\ t <= tmax
     ==> drop(integral (:real^3)
                (\x. lift(&2 * (nsr_cut R x pow 8 *
                     sum(1..3) (\i. (u2 x t$i - u1 x t$i) *
                                    (ns_partial 0 (\x t. u2 x t$i) x t -
                                     ns_partial 0 (\x t. u1 x t$i) x t)))))) =
         --(&2 * nu) *
           drop(integral (:real^3)
                  (\x. lift(nsr_cut R x pow 8 * sum(1..3) (\j. sum(1..3) (\i.
                     (ns_partial j (\x t. u2 x t$i) x t -
                      ns_partial j (\x t. u1 x t$i) x t) pow 2))))) +
         nu * drop(integral (:real^3)
                (\x. lift(sum(1..3) (\j. drop(partial_derivative j (partial_derivative j
                                               (\y. lift(nsr_cut R y pow 8))) x)) *
                          sum(1..3) (\i. (u2 x t$i - u1 x t$i) pow 2)))) +
         &1 * drop(integral (:real^3)
                (\x. lift(sum(1..3) (\k. drop(partial_derivative k
                                               (\y. lift(nsr_cut R y pow 8)) x) * u2 x t$k) *
                          sum(1..3) (\i. (u2 x t$i - u1 x t$i) pow 2)))) +
         &2 * drop(integral (:real^3)
                (\x. lift((p2 x t - p1 x t) *
                          sum(1..3) (\k. drop(partial_derivative k
                                               (\y. lift(nsr_cut R y pow 8)) x) *
                                         (u2 x t$k - u1 x t$k))))) +
         --(&2) * drop(integral (:real^3)
                (\x. lift(nsr_cut R x pow 8 *
                          sum(1..3) (\i. sum(1..3) (\j.
                            (u2 x t$i - u1 x t$i) * (u2 x t$j - u1 x t$j) *
                            ns_partial j (\x t. u1 x t$i) x t)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nsr_regular; ns_equations_upto] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `t:real`] NSR_EW_FIELD_AT) THEN
  MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `t:real`] NSR_EW_FIELD_AT) THEN
  MP_TAC(ISPECL [`tmax:real`; `p1:real^3->real->real`; `t:real`] NSR_EW_SCALAR_AT) THEN
  MP_TAC(ISPECL [`tmax:real`; `p2:real^3->real->real`; `t:real`] NSR_EW_SCALAR_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "PD2") (LABEL_TAC "PC2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "PD1") (LABEL_TAC "PC1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D2") (LABEL_TAC "C2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D1") (LABEL_TAC "C1")) THEN
  MP_TAC(SPEC `R:real` NSR_EW_CUT8_LINE) THEN
  MP_TAC(SPEC `R:real` NSR_EW_CUT8_CONT) THEN
  MP_TAC(SPEC `R:real` NSR_EW_CUT8_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "KS") THEN DISCH_THEN(LABEL_TAC "KC") THEN
  DISCH_THEN(LABEL_TAC "KD") THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`nu:real`;
    `\y:real^3. nsr_cut R y pow 8`;
    `\j y. drop(partial_derivative j (\y:real^3. lift(nsr_cut R y pow 8)) y)`;
    `\j y. drop(partial_derivative j (partial_derivative j
                  (\y:real^3. lift(nsr_cut R y pow 8))) y)`;
    `\i y. (u2:real^3->real->real^3) y t$i`; `\i y. (u1:real^3->real->real^3) y t$i`;
    `\j i y. ns_partial j (\x t. (u2:real^3->real->real^3) x t$i) y t`;
    `\j i y. ns_partial j (\x t. (u1:real^3->real->real^3) x t$i) y t`;
    `\j i y. ns_partial j (ns_partial j (\x t. (u2:real^3->real->real^3) x t$i)) y t`;
    `\j i y. ns_partial j (ns_partial j (\x t. (u1:real^3->real->real^3) x t$i)) y t`;
    `\y. (p2:real^3->real->real) y t`; `\y. (p1:real^3->real->real) y t`;
    `\j y. ns_partial j (p2:real^3->real->real) y t`;
    `\j y. ns_partial j (p1:real^3->real->real) y t`;
    `\i y. ns_partial 0 (\x t. (u2:real^3->real->real^3) x t$i) y t`;
    `\i y. ns_partial 0 (\x t. (u1:real^3->real->real^3) x t$i) y t`;
    `\i y. (f:real^3->real->real^3) y t$i`;
    `&3 * R`] NSR_EW_ENERGY_ABSTRACT)) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "D2" [`i:num`; `j:num`; `y:real^3`] THEN
    NSR_EW_USE "D1" [`i:num`; `j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "PD2" [`j:num`; `y:real^3`] THEN
    NSR_EW_USE "PD1" [`j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "C2" [`i:num`; `j:num`; `j:num`; `y:real^3`] THEN
    NSR_EW_USE "C1" [`i:num`; `j:num`; `j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `y:real^3`] THEN STRIP_TAC THEN
    NSR_EW_USE "PC2" [`j:num`; `y:real^3`] THEN
    NSR_EW_USE "PC1" [`j:num`; `y:real^3`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `y:real^3`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DROP_VEC];
    MAP_EVERY X_GEN_TAC [`i:num`; `y:real^3`] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:real^3` THEN ASM_SIMP_TAC[]]);;

let NSR_WEIGHTED_ENERGY_IDENTITY = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
      (u2:real^3->real->real^3) (p2:real^3->real->real) R t.
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     &0 < R /\ &0 <= t /\ t <= tmax
     ==> &2 * drop(integral (:real^3)
                (\x. lift(nsr_cut R x pow 8 *
                          sum(1..3) (\i. (u2 x t$i - u1 x t$i) *
                                         (ns_partial 0 (\x t. u2 x t$i) x t -
                                          ns_partial 0 (\x t. u1 x t$i) x t))))) =
         --(&2 * nu * nsr_diss R (\x. u2 x t - u1 x t) pow 2) +
         nu * drop(integral (:real^3)
                (\x. lift(drop(nsr_lap (\y. lift(nsr_cut R y pow 8)) x) *
                          norm(u2 x t - u1 x t) pow 2))) +
         drop(integral (:real^3)
                (\x. lift(sum(1..3) (\k. drop(partial_derivative k
                                               (\y. lift(nsr_cut R y pow 8)) x) * u2 x t$k) *
                          norm(u2 x t - u1 x t) pow 2))) +
         &2 * drop(integral (:real^3)
                (\x. lift((p2 x t - p1 x t) *
                          drop(nsr_fluxtest R (\y. u2 y t - u1 y t) x)))) -
         &2 * drop(integral (:real^3)
                (\x. lift(nsr_cut R x pow 8 *
                          sum(1..3) (\i. sum(1..3) (\j.
                            (u2 x t$i - u1 x t$i) * (u2 x t$j - u1 x t$j) *
                            ns_partial j (\x t. u1 x t$i) x t)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. (u1:real^3->real->real^3) x t$i)) /\
    (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. (u2:real^3->real->real^3) x t$i))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[nsr_regular]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * drop(integral (:real^3)
           (\x. lift(nsr_cut R x pow 8 *
                     sum(1..3) (\i. ((u2:real^3->real->real^3) x t$i -
                                     (u1:real^3->real->real^3) x t$i) *
                                    (ns_partial 0 (\x t. u2 x t$i) x t -
                                     ns_partial 0 (\x t. u1 x t$i) x t))))) =
    drop(integral (:real^3)
           (\x. lift(&2 * (nsr_cut R x pow 8 *
                     sum(1..3) (\i. (u2 x t$i - u1 x t$i) *
                                    (ns_partial 0 (\x t. u2 x t$i) x t -
                                     ns_partial 0 (\x t. u1 x t$i) x t))))))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSR_EW_INTEGRAL_CMUL THEN
    MATCH_MP_TAC NSR_EW_RATE_INTEGRABLE THEN EXISTS_TAC `tmax:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `u2:real^3->real->real^3`;
                 `R:real`; `t:real`] NSR_EW_DISS_POW2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NSR_EW_DROP_LAP; NSR_EW_NORM_SUB_POW2; nsr_fluxtest; LIFT_DROP;
              VECTOR_SUB_COMPONENT] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!l a b c d e nu:real.
      l = --(&2 * nu) * a + nu * b + &1 * c + &2 * d + --(&2) * e
      ==> l = --(&2 * nu * a) + nu * b + c + &2 * d - &2 * e`) THEN
  MATCH_MP_TAC NSR_EW_ENERGY_SLICES THEN
  MAP_EVERY EXISTS_TAC [`tmax:real`; `f:real^3->real->real^3`] THEN
  ASM_REWRITE_TAC[]);;

