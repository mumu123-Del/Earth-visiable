(* ========================================================================= *)
(* Unit ns_pf_cycle: the correction cycle of Section 9 (Propositions 9.5 and *)
(* 9.6), in the form NS_PROP_9_5_RUN (for fixed data there is a setup and,   *)
(* eventually in the first band n0, a cyclable w0 with a whole run of        *)
(* correction states, which is what Proposition 9.9 uses) and                *)
(* NS_PROP_9_5_PRIMARY.  Proposition 9.6 is not stated for arbitrary         *)
(* cyclable data: its proof needs Lemma 7.7 and Proposition 9.1, which hold  *)
(* only eventually in n0, and primary data built from the pulses of Lemma    *)
(* 7.4.                                                                      *)
(*                                                                           *)
(* Fragment f0: a small smoothness toolkit for lifted real expressions, and  *)
(* the dyadic profile of (6.9): chi(s) = sin(pi/2 (v(2s) - v(s))) with the   *)
(* smooth step v(s) = smooth_step(s - 1), so that chi(s)^2 + chi(2s)^2 = 1   *)
(* on [1/2, 1] and the dyadic squares telescope to 1.                        *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_cutoff.ml";;
needs "src/ns_pf_labels.ml";;
(* Propositions 7.2 and 7.5, the explicit Proposition 7.5 and the units it  *)
(* needs; ns_pf_cov_defs.ml holds the shared definitions of the explicit    *)
(* primary data.                                                            *)
needs "src/ns_pf_cov_defs.ml";;
needs "src/ns_pf_pulse.ml";;
needs "src/ns_pf_cov_l77.ml";;
needs "src/ns_pf_ucone.ml";;
needs "src/ns_pf_cov.ml";;
needs "src/ns_pf_cov_explicit.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Smoothness of lifted real expressions (forms of the ns_smooth_elem rules  *)
(* with the real function written directly).                                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CYCLE_SM_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_PF_CYCLE_SM_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_PF_CYCLE_SM_DROP = prove
 (`!s. smooth_map_on s (\x:real^1. lift(drop x))`,
  REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID]);;

let NS_PF_CYCLE_SM_ADD = prove
 (`!s f g. open s /\ smooth_map_on s (\x:real^M. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
           ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
    SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_CYCLE_SM_SUB = prove
 (`!s f g. open s /\ smooth_map_on s (\x:real^M. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
           ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
    SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_CYCLE_SM_MUL = prove
 (`!s f g. open s /\ smooth_map_on s (\x:real^M. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
           ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
    SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_CYCLE_SM_CMUL = prove
 (`!s c f. open s /\ smooth_map_on s (\x:real^M. lift(f x))
           ==> smooth_map_on s (\x. lift(c * f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `c:real`; `\x:real^M. lift(f x)`]
    SMOOTH_MAP_ON_LIFT_CMUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_CYCLE_SM_POW = prove
 (`!s f n. open s /\ smooth_map_on s (\x:real^M. lift(f x))
           ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`]
    SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_CYCLE_SM_SIN = prove
 (`!s f. open s /\ smooth_map_on s (\x:real^M. lift(f x))
         ==> smooth_map_on s (\x. lift(sin(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SIN) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_CYCLE_SM_STEP = prove
 (`!s f. open s /\ smooth_map_on s (\x:real^M. lift(f x))
         ==> smooth_map_on s (\x. lift(smooth_step(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_CYCLE_SM_COMPOSE = prove
 (`!s f g. open s /\ smooth_map_on s (\x:real^M. lift(f x)) /\
           smooth_map_on (:real^1) (lift o g o drop)
           ==> smooth_map_on s (\x. lift(g(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `(:real^1)`; `\x:real^M. lift(f x)`; `g:real->real`]
    SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_REWRITE_TAC[LIFT_DROP; OPEN_UNIV; IN_UNIV]);;

(* A recursive tactic for goals smooth_map_on s (\x. lift(e x)), s open in   *)
(* the assumptions; extra closed facts can be supplied in ths.               *)
let NS_PF_CYCLE_SM_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC
                     (ths @ [NS_PF_CYCLE_SM_CONST; NS_PF_CYCLE_SM_DROP])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_PF_CYCLE_SM_COORD THEN ASM_REWRITE_TAC[OPEN_UNIV]) ORELSE
     (MATCH_MP_TAC NS_PF_CYCLE_SM_ADD THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_CYCLE_SM_SUB THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_CYCLE_SM_MUL THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_CYCLE_SM_POW THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_CYCLE_SM_SIN THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_CYCLE_SM_STEP THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN tac)) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* The dyadic profile.                                                       *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cycle_chi = new_definition
 `ns_pf_cycle_chi s = sin(pi / &2 * (smooth_step(&2 * s - &1) - smooth_step(s - &1)))`;;

let NS_PF_CYCLE_CHI_SMOOTH = prove
 (`smooth_map_on (:real^1) (lift o ns_pf_cycle_chi o drop)`,
  REWRITE_TAC[o_DEF; ns_pf_cycle_chi] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_SIN THEN REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_CMUL THEN REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_SUB THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_STEP THEN REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_PF_CYCLE_SM_CONST] THEN
  TRY(MATCH_MP_TAC NS_PF_CYCLE_SM_CMUL THEN REWRITE_TAC[OPEN_UNIV]) THEN
  REWRITE_TAC[NS_PF_CYCLE_SM_DROP]);;

let NS_PF_CYCLE_CHI_POS = prove
 (`!s. &0 <= ns_pf_cycle_chi s`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_cycle_chi] THEN MATCH_MP_TAC SIN_POS_PI_LE THEN
  ASM_CASES_TAC `&0 <= s` THENL
   [MP_TAC(SPECL [`s - &1`; `&2 * s - &1`] SMOOTH_STEP_MONO) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `s - &1` SMOOTH_STEP_BOUNDS) THEN
    MP_TAC(SPEC `&2 * s - &1` SMOOTH_STEP_BOUNDS) THEN
    MP_TAC PI_POS THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 < p /\ &0 <= p * (&1 - d) ==> p / &2 * d <= p`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `smooth_step(&2 * s - &1) = &0 /\ smooth_step(s - &1) = &0`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_REAL_ARITH_TAC;
      MP_TAC PI_POS THEN REAL_ARITH_TAC]]);;

let NS_PF_CYCLE_CHI_SUPPORT = prove
 (`!s. ~(ns_pf_cycle_chi s = &0) ==> &1 / &2 <= s /\ s <= &2`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LE] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_cycle_chi] THENL
   [SUBGOAL_THEN `smooth_step(&2 * s - &1) = &0 /\ smooth_step(s - &1) = &0`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; SIN_0]];
    SUBGOAL_THEN `smooth_step(&2 * s - &1) = &1 /\ smooth_step(s - &1) = &1`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; SIN_0]]]);;

let NS_PF_CYCLE_CHI_PAIR = prove
 (`!s. &1 / &2 <= s /\ s <= &1
       ==> ns_pf_cycle_chi s pow 2 + ns_pf_cycle_chi(&2 * s) pow 2 = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cycle_chi] THEN
  SUBGOAL_THEN `smooth_step(s - &1) = &0 /\ smooth_step(&2 * &2 * s - &1) = &1`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_STEP_1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_RZERO; REAL_ARITH `p / &2 * (&1 - x) = p / &2 - p / &2 * x`] THEN
  REWRITE_TAC[GSYM COS_SIN; SIN_CIRCLE]);;

(* The dyadic squares telescope: for 0 < q <= 1/2 exactly two consecutive   *)
(* terms are nonzero, at the band m with 1/2 < q 2^m <= 1.                   *)
let NS_PF_CYCLE_DYADIC_BAND = prove
 (`!q. &0 < q /\ q <= &1 / &2
       ==> ?m. 1 <= m /\ &1 / &2 < q * &2 pow m /\ q * &2 pow m <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?m. &1 / &2 < q * &2 pow m` MP_TAC THENL
   [MP_TAC(SPECL [`&2`; `inv q`] REAL_ARCH_POW) THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN EXISTS_TAC `m:num` THEN
    MP_TAC(SPECL [`q:real`; `inv q`; `&2 pow m`] REAL_LT_LMUL) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `m = 0` THENL
   [UNDISCH_TAC `&1 / &2 < q * &2 pow m` THEN ASM_REWRITE_TAC[real_pow] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m = SUC(m - 1)` (fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC);;

let NS_PF_CYCLE_CHI_LOW = prove
 (`!s. s <= &1 / &2 ==> ns_pf_cycle_chi s = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cycle_chi] THEN
  SUBGOAL_THEN `smooth_step(&2 * s - &1) = &0 /\ smooth_step(s - &1) = &0`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; SIN_0]]);;

let NS_PF_CYCLE_CHI_HIGH = prove
 (`!s. &2 <= s ==> ns_pf_cycle_chi s = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cycle_chi] THEN
  SUBGOAL_THEN `smooth_step(&2 * s - &1) = &1 /\ smooth_step(s - &1) = &1`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; SIN_0]]);;

let NS_PF_CYCLE_DYADIC_PROFILE = prove
 (`ns_dyadic_profile ns_pf_cycle_chi`,
  REWRITE_TAC[ns_dyadic_profile; NS_PF_CYCLE_CHI_SMOOTH; NS_PF_CYCLE_CHI_POS;
              NS_PF_CYCLE_CHI_SUPPORT] THEN
  X_GEN_TAC `q:real` THEN STRIP_TAC THEN
  MP_TAC(SPEC `q:real` NS_PF_CYCLE_DYADIC_BAND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\n. ns_pf_cycle_chi(q * &2 pow n) pow 2`; `{m:num, m + 1}`; `from 0`]
    REAL_SERIES_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{m:num, m + 1} INTER from 0 = {m, m + 1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_FROM; LE_0]; ALL_TAC] THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
    STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN
    SUBGOAL_THEN `n < m \/ m + 2 <= n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC NS_PF_CYCLE_CHI_LOW THEN
      SUBGOAL_THEN `&2 * &2 pow n <= &2 pow m` MP_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN MATCH_MP_TAC REAL_POW_MONO THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `q * (&2 * &2 pow n) <= q * &2 pow m` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `q * &2 pow m <= &1` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_PF_CYCLE_CHI_HIGH THEN
      SUBGOAL_THEN `&4 * &2 pow m <= &2 pow n` MP_TAC THENL
       [SUBGOAL_THEN `&4 * &2 pow m = &2 pow (m + 2)` SUBST1_TAC THENL
         [REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `q * (&4 * &2 pow m) <= q * &2 pow n` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&1 / &2 < q * &2 pow m` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
           ARITH_RULE `~(m = m + 1)`] THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_POW_ADD; REAL_POW_1] THEN
  REWRITE_TAC[REAL_ARITH `q * x * &2 = &2 * q * x`] THEN
  MP_TAC(SPEC `q * &2 pow m` NS_PF_CYCLE_CHI_PAIR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * q * x = &2 * (q * x)`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ========================================================================= *)
(* Fragment f1: a slow partition of unity (6.9) on the grid of mesh S^(-3).  *)
(* One-dimensional telescoping profile b(t) = sin(pi/2 (v(t+1) - v(t))),     *)
(* v = smooth_step, so that the squares of the integer translates of b sum  *)
(* to 1; the masks are products b(S^3 x_1 - a_1) b(S^3 x_2 - a_2)            *)
(* b(S^3 x_3 - a_3) for bands n >= 1 (and 0 for n = 0).  The derivative      *)
(* bounds C S^(3|l|) come from the scaling rule for iterated partials of     *)
(* x |-> G(c x - a).                                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Iterated partials of a smooth map composed with x |-> c x - a.            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CYCLE_AFFINE_HAS_DERIVATIVE = prove
 (`!c (a:real^M) x. ((\x. c % x - a) has_derivative (\y. c % y)) (at x)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\y:real^M. c % y) = (\y. c % y - vec 0)` SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_SUB_RZERO]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN REWRITE_TAC[HAS_DERIVATIVE_ID]);;

let NS_PF_CYCLE_PARTIAL_AFFINE = prove
 (`!i (H:real^M->real^N) c (a:real^M) x.
     smooth_map_on (:real^M) H
     ==> partial_derivative i (\x. H(c % x - a)) x = c % partial_derivative i H (c % x - a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y:real^M. (H:real^M->real^N) differentiable (at y)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^M)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^M. c % x - a) differentiable (at x)` ASSUME_TAC THENL
   [REWRITE_TAC[differentiable] THEN EXISTS_TAC `\y:real^M. c % y` THEN
    REWRITE_TAC[NS_PF_CYCLE_AFFINE_HAS_DERIVATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^M. H(c % x - a):real^N) = H o (\x. c % x - a)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\x:real^M. c % x - a`; `H:real^M->real^N`; `x:real^M`]
    PARTIAL_DERIVATIVE_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`i:num`; `\x:real^M. c % x - a`; `\y:real^M. c % y`; `x:real^M`]
    PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[NS_PF_CYCLE_AFFINE_HAS_DERIVATIVE] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `linear(frechet_derivative (H:real^M->real^N) (at (c % x - a)))` MP_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL th]) THEN
  REWRITE_TAC[partial_derivative]);;

let NS_PF_CYCLE_ITERATED_PARTIAL_AFFINE = prove
 (`!l (G:real^M->real^N) c (a:real^M).
     smooth_map_on (:real^M) G
     ==> iterated_partial l (\x. G(c % x - a)) =
         (\x. (c pow LENGTH l) % iterated_partial l G (c % x - a))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[iterated_partial; LENGTH; real_pow; VECTOR_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[iterated_partial; LENGTH] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
  SUBGOAL_THEN `smooth_map_on (:real^M) (iterated_partial t (G:real^M->real^N))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[OPEN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^M. iterated_partial t (G:real^M->real^N) (c % x - a)) differentiable (at x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\x:real^M. iterated_partial t (G:real^M->real^N) (c % x - a)) =
                  iterated_partial t G o (\x. c % x - a)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN CONJ_TAC THENL
     [REWRITE_TAC[differentiable] THEN EXISTS_TAC `\y:real^M. c % y` THEN
      REWRITE_TAC[NS_PF_CYCLE_AFFINE_HAS_DERIVATIVE];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^M)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; NS_PF_CYCLE_PARTIAL_AFFINE] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; real_pow] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The one-dimensional telescoping profile.                                  *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cycle_b1 = new_definition
 `ns_pf_cycle_b1 t = sin(pi / &2 * (smooth_step(t + &1) - smooth_step t))`;;

let NS_PF_CYCLE_B1_SMOOTH_ON = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_pf_cycle_b1(f x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cycle_b1] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_SIN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_CMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_STEP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_ADD THEN ASM_REWRITE_TAC[NS_PF_CYCLE_SM_CONST]);;

let NS_PF_CYCLE_B1_ZERO = prove
 (`!t. t <= --(&1) \/ &1 <= t ==> ns_pf_cycle_b1 t = &0`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_cycle_b1] THENL
   [SUBGOAL_THEN `smooth_step(t + &1) = &0 /\ smooth_step t = &0` (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; SIN_0]];
    SUBGOAL_THEN `smooth_step(t + &1) = &1 /\ smooth_step t = &1` (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; SIN_0]]]);;

let NS_PF_CYCLE_B1_NZ = prove
 (`!t. ~(ns_pf_cycle_b1 t = &0) ==> abs t < &1`,
  MESON_TAC[NS_PF_CYCLE_B1_ZERO; REAL_ARITH `~(abs t < &1) ==> t <= --(&1) \/ &1 <= t`]);;

let NS_PF_CYCLE_B1_PAIR = prove
 (`!t. --(&1) <= t /\ t <= &0
       ==> ns_pf_cycle_b1 t pow 2 + ns_pf_cycle_b1(t + &1) pow 2 = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cycle_b1] THEN
  SUBGOAL_THEN `smooth_step t = &0 /\ smooth_step((t + &1) + &1) = &1`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_STEP_0 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_STEP_1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_RZERO; REAL_ARITH `p / &2 * (&1 - x) = p / &2 - p / &2 * x`] THEN
  REWRITE_TAC[GSYM COS_SIN; SIN_CIRCLE]);;

(* The squares of the integer translates of b sum to one.                     *)
let NS_PF_CYCLE_B1_SUM = prove
 (`!t. FINITE {k:int | ~(ns_pf_cycle_b1(t - real_of_int k) = &0)} /\
       sum {k:int | ~(ns_pf_cycle_b1(t - real_of_int k) = &0)}
           (\k. ns_pf_cycle_b1(t - real_of_int k) pow 2) = &1`,
  GEN_TAC THEN
  MP_TAC(SPEC `t:real` FLOOR) THEN
  ABBREV_TAC `k0 = int_of_real(floor t)` THEN
  SUBGOAL_THEN `real_of_int k0 = floor t` ASSUME_TAC THENL
   [EXPAND_TAC "k0" THEN MESON_TAC[int_tybij; FLOOR]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `{k:int | ~(ns_pf_cycle_b1(t - real_of_int k) = &0)} SUBSET {k0, k0 + &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `k:int` THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CYCLE_B1_NZ) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `--(&1) < real_of_int(k - k0) /\ real_of_int(k - k0) < &2` MP_TAC THENL
     [REWRITE_TAC[int_sub_th] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM int_lt; int_neg_th; int_of_num_th] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th; GSYM int_lt] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{k0:int, k0 + &1}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\k:int. ns_pf_cycle_b1(t - real_of_int k) pow 2`;
                 `{k:int | ~(ns_pf_cycle_b1(t - real_of_int k) = &0)}`; `{k0:int, k0 + &1}`]
    SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
           INT_ARITH `~(k0:int = k0 + &1)`; REAL_ADD_RID] THEN
  REWRITE_TAC[int_add_th; int_of_num_th] THEN
  MP_TAC(SPEC `t - real_of_int k0 - &1` NS_PF_CYCLE_B1_PAIR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(t - k - &1) + &1 = t - k`; REAL_ARITH `t - (k + &1) = t - k - &1`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Products of sums over a cartesian product.                                *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CYCLE_SUM_PRODUCT2 = prove
 (`!(s:A->bool) (t:B->bool) f g.
     FINITE s /\ FINITE t
     ==> sum {i,j | i IN s /\ j IN t} (\(i,j). f i * g j) = sum s f * sum t g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\i:A. (t:B->bool)`; `\(i:A) (j:B). f i * g j`] SUM_SUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SUM_LMUL; SUM_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* The masks.                                                                *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cycle_g3 = new_definition
 `ns_pf_cycle_g3 (y:real^3) = ns_pf_cycle_b1(y$1) * ns_pf_cycle_b1(y$2) * ns_pf_cycle_b1(y$3)`;;

let ns_pf_cycle_avec = new_definition
 `ns_pf_cycle_avec (a:int#int#int) =
    vector[real_of_int(FST a); real_of_int(FST(SND a)); real_of_int(SND(SND a))]:real^3`;;

let ns_pf_cycle_sm = new_definition
 `ns_pf_cycle_sm n (a:int#int#int) (x:real^3) =
    if n = 0 then &0 else ns_pf_cycle_g3(ns_bS n pow 3 % x - ns_pf_cycle_avec a)`;;

let NS_PF_CYCLE_FORALL_3 = prove
 (`!P. (!j. 1 <= j /\ j <= 3 ==> P j) <=> P 1 /\ P 2 /\ P 3`,
  GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[ARITH]; ALL_TAC] THEN
  STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE `1 <= j /\ j <= 3 ==> j = 1 \/ j = 2 \/ j = 3`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_CYCLE_G3_SMOOTH = prove
 (`smooth_map_on (:real^3) (\y. lift(ns_pf_cycle_g3 y))`,
  REWRITE_TAC[ns_pf_cycle_g3] THEN
  REPEAT(MATCH_MP_TAC NS_PF_CYCLE_SM_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_PF_CYCLE_B1_SMOOTH_ON THEN REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_COORD THEN REWRITE_TAC[OPEN_UNIV]);;

let NS_PF_CYCLE_G3_NZ = prove
 (`!y:real^3. ~(ns_pf_cycle_g3 y = &0)
              ==> abs(y$1) < &1 /\ abs(y$2) < &1 /\ abs(y$3) < &1`,
  REWRITE_TAC[ns_pf_cycle_g3; REAL_ENTIRE; DE_MORGAN_THM] THEN
  MESON_TAC[NS_PF_CYCLE_B1_NZ]);;

let NS_PF_CYCLE_G3_JETS = prove
 (`!l. ?B. !y:real^3. norm(iterated_partial l (\y. lift(ns_pf_cycle_g3 y)) y) <= B`,
  GEN_TAC THEN MATCH_MP_TAC TEXT_ITERATED_PARTIAL_BOUNDED_COMPACT_SUPPORT THEN
  EXISTS_TAC `interval[--vec 1:real^3,vec 1]` THEN
  REWRITE_TAC[NS_PF_CYCLE_G3_SMOOTH; COMPACT_INTERVAL] THEN
  X_GEN_TAC `y:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CYCLE_G3_NZ) THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; NS_PF_CYCLE_FORALL_3; VECTOR_NEG_COMPONENT;
              VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_CYCLE_SM_SMOOTH = prove
 (`!n a. smooth_map_on (:real^3) (lift o ns_pf_cycle_sm n a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[o_DEF; ns_pf_cycle_sm] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[NS_PF_CYCLE_SM_CONST] THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(ns_pf_cycle_g3(ns_bS n pow 3 % x - ns_pf_cycle_avec a))) =
    (\y. lift(ns_pf_cycle_g3 y)) o (\x. ns_bS n pow 3 % x - ns_pf_cycle_avec a)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_CYCLE_G3_SMOOTH] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID]);;

let NS_PF_CYCLE_BS_POS = prove
 (`!n. 1 <= n ==> &0 < ns_bS n /\ &0 < ns_bS n pow 3`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_bS] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_LT]);;

let NS_PF_CYCLE_SM_COMPONENTS = prove
 (`!n a (x:real^3). ~(n = 0)
     ==> ns_pf_cycle_sm n a x =
         ns_pf_cycle_b1(ns_bS n pow 3 * x$1 - real_of_int(FST a)) *
         ns_pf_cycle_b1(ns_bS n pow 3 * x$2 - real_of_int(FST(SND a))) *
         ns_pf_cycle_b1(ns_bS n pow 3 * x$3 - real_of_int(SND(SND a)))`,
  SIMP_TAC[ns_pf_cycle_sm; ns_pf_cycle_g3; ns_pf_cycle_avec; VECTOR_SUB_COMPONENT;
           VECTOR_MUL_COMPONENT; VECTOR_3]);;

let NS_PF_CYCLE_SM_SUPPORT = prove
 (`!n a x. ~(ns_pf_cycle_sm n a x = &0) ==> x IN ns_sbox (&2) n a`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[ns_pf_cycle_sm] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CYCLE_G3_NZ) THEN
  REWRITE_TAC[ns_pf_cycle_avec; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_CYCLE_BS_POS) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `cc = ns_bS n pow 3` THEN STRIP_TAC THEN
  REWRITE_TAC[ns_sbox; IN_ELIM_THM; NS_PF_CYCLE_FORALL_3; ns_gridpt; ns_mesh] THEN
  ASM_REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_3] THEN
  SUBGOAL_THEN `!u v. abs(cc * u - v) < &1 ==> abs(u - inv cc * v) <= &2 * inv cc`
    (fun th -> MESON_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u - inv cc * v = inv cc * (cc * u - v)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < cc` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `&0 < inv cc` ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < i /\ i * a <= i * &1 ==> i * a <= &2 * i`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC);;

let NS_PF_CYCLE_SM_SUM = prove
 (`!n x. 1 <= n
         ==> FINITE {a | ~(ns_pf_cycle_sm n a x = &0)} /\
             sum {a | ~(ns_pf_cycle_sm n a x = &0)} (\a. ns_pf_cycle_sm n a x pow 2) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `t1 = ns_bS n pow 3 * (x:real^3)$1` THEN
  ABBREV_TAC `t2 = ns_bS n pow 3 * (x:real^3)$2` THEN
  ABBREV_TAC `t3 = ns_bS n pow 3 * (x:real^3)$3` THEN
  ABBREV_TAC `K1 = {k:int | ~(ns_pf_cycle_b1(t1 - real_of_int k) = &0)}` THEN
  ABBREV_TAC `K2 = {k:int | ~(ns_pf_cycle_b1(t2 - real_of_int k) = &0)}` THEN
  ABBREV_TAC `K3 = {k:int | ~(ns_pf_cycle_b1(t3 - real_of_int k) = &0)}` THEN
  SUBGOAL_THEN
   `!a. ns_pf_cycle_sm n a x =
        ns_pf_cycle_b1(t1 - real_of_int(FST a)) *
        ns_pf_cycle_b1(t2 - real_of_int(FST(SND a))) *
        ns_pf_cycle_b1(t3 - real_of_int(SND(SND a)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CYCLE_SM_COMPONENTS] THEN
    MAP_EVERY EXPAND_TAC ["t1"; "t2"; "t3"] THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | ~(ns_pf_cycle_sm n a x = &0)} =
    {i,j | i IN K1 /\ j IN {k,l | k IN K2 /\ l IN K3}}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; REAL_ENTIRE; DE_MORGAN_THM] THEN
    MAP_EVERY EXPAND_TAC ["K1"; "K2"; "K3"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[CONJ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(K1:int->bool) /\ FINITE(K2:int->bool) /\ FINITE(K3:int->bool) /\
                sum K1 (\k. ns_pf_cycle_b1(t1 - real_of_int k) pow 2) = &1 /\
                sum K2 (\k. ns_pf_cycle_b1(t2 - real_of_int k) pow 2) = &1 /\
                sum K3 (\k. ns_pf_cycle_b1(t3 - real_of_int k) pow 2) = &1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["K1"; "K2"; "K3"] THEN REWRITE_TAC[NS_PF_CYCLE_B1_SUM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. ns_pf_cycle_sm n a x pow 2) =
    (\(i,j). (\k. ns_pf_cycle_b1(t1 - real_of_int k) pow 2) i *
             (\(k,l). (\k. ns_pf_cycle_b1(t2 - real_of_int k) pow 2) k *
                      (\l. ns_pf_cycle_b1(t3 - real_of_int l) pow 2) l) j)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CYCLE_SUM_PRODUCT2; FINITE_PRODUCT] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  MP_TAC(ISPECL [`K2:int->bool`; `K3:int->bool`;
                 `\k. ns_pf_cycle_b1(t2 - real_of_int k) pow 2`;
                 `\l. ns_pf_cycle_b1(t3 - real_of_int l) pow 2`] NS_PF_CYCLE_SUM_PRODUCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[REAL_MUL_LID]);;

let NS_PF_CYCLE_ITERATED_PARTIAL_ZERO = prove
 (`!l. iterated_partial l (\x:real^M. vec 0:real^N) = (\x. vec 0)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN
  REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]);;

let NS_PF_CYCLE_SM_JETS = prove
 (`!l. ?C. !n a x. norm(iterated_partial l (lift o ns_pf_cycle_sm n a) x) <=
                   C * ns_bS n pow (3 * LENGTH l)`,
  GEN_TAC THEN
  X_CHOOSE_TAC `B:real` (SPEC `l:num list` NS_PF_CYCLE_G3_JETS) THEN
  EXISTS_TAC `max (&0) B` THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[o_DEF; ns_pf_cycle_sm] THEN
    REWRITE_TAC[LIFT_NUM; NS_PF_CYCLE_ITERATED_PARTIAL_ZERO; NORM_0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lift o ns_pf_cycle_sm n a =
    (\x. (\y. lift(ns_pf_cycle_g3 y)) (ns_bS n pow 3 % x - ns_pf_cycle_avec a))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_cycle_sm]; ALL_TAC] THEN
  SIMP_TAC[NS_PF_CYCLE_ITERATED_PARTIAL_AFFINE; NS_PF_CYCLE_G3_SMOOTH] THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_POW] THEN
  MP_TAC(SPEC `n:num` NS_PF_CYCLE_BS_POS) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; GSYM REAL_POW_POW] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= B ==> x <= max (&0) B`) THEN ASM_REWRITE_TAC[]);;

let NS_PF_CYCLE_SLOW_PARTITION = prove
 (`ns_slow_partition ns_pf_cycle_sm`,
  REWRITE_TAC[ns_slow_partition; NS_PF_CYCLE_SM_SMOOTH; NS_PF_CYCLE_SM_SUPPORT;
              NS_PF_CYCLE_SM_SUM] THEN
  MESON_TAC[NS_PF_CYCLE_SM_JETS]);;

print_string "NS_PF_CYCLE_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the one-dimensional cutoffs and bumps of the geometry:       *)
(* translated radial bumps, the transverse cutoff chi_g (support r0 / 2),    *)
(* the pulse cutoff psi of (6.16), the collar cutoff chi_m, and the bump    *)
(* phi of the reserved interval (i1, i2) normalized to unit mass, unit      *)
(* second and unit first moment (the profiles of ns_geo_mean).              *)
(* ========================================================================= *)

let ns_pf_cycle_bump = new_definition
 `ns_pf_cycle_bump a b m s = smooth_bump a b (lift(s - m))`;;

let NS_PF_CYCLE_BUMP_SMOOTH = prove
 (`!a b m. &0 <= a /\ a < b ==> smooth_map_on (:real^1) (lift o ns_pf_cycle_bump a b m o drop)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lift o ns_pf_cycle_bump a b m o drop =
                (\x:real^1. lift(smooth_bump a b x)) o (\x. x - lift m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_cycle_bump; LIFT_SUB; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; SMOOTH_BUMP_SMOOTH] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID]);;

let NS_PF_CYCLE_BUMP_BOUNDS = prove
 (`!a b m s. &0 <= ns_pf_cycle_bump a b m s /\ ns_pf_cycle_bump a b m s <= &1`,
  REWRITE_TAC[ns_pf_cycle_bump; SMOOTH_BUMP_BOUNDS]);;

let NS_PF_CYCLE_BUMP_1 = prove
 (`!a b m s. &0 <= a /\ a < b /\ abs(s - m) <= a ==> ns_pf_cycle_bump a b m s = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cycle_bump] THEN
  MATCH_MP_TAC SMOOTH_BUMP_1 THEN ASM_REWRITE_TAC[NORM_LIFT]);;

let NS_PF_CYCLE_BUMP_NZ = prove
 (`!a b m s. &0 <= a /\ a < b /\ ~(ns_pf_cycle_bump a b m s = &0) ==> abs(s - m) < b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ns_pf_cycle_bump a b m s = &0)` THEN REWRITE_TAC[ns_pf_cycle_bump] THEN
  MATCH_MP_TAC SMOOTH_BUMP_0 THEN ASM_REWRITE_TAC[NORM_LIFT]);;

(* ------------------------------------------------------------------------- *)
(* Transverse cutoff chi_g (radius r0) and pulse cutoff psi (6.16).          *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cycle_chig = new_definition
 `ns_pf_cycle_chig r0 = ns_pf_cycle_bump (r0 / &4) (r0 / &2) (&0)`;;

let NS_PF_CYCLE_CHIG = prove
 (`!r0. &0 < r0
        ==> smooth_map_on (:real^1) (lift o ns_pf_cycle_chig r0 o drop) /\
            (!s. ~(ns_pf_cycle_chig r0 s = &0) ==> abs s < r0) /\
            ns_pf_cycle_chig r0 (&0) = &1 /\
            (!s. &0 <= ns_pf_cycle_chig r0 s /\ ns_pf_cycle_chig r0 s <= &1)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_cycle_chig; NS_PF_CYCLE_BUMP_BOUNDS] THEN
  SUBGOAL_THEN `&0 <= r0 / &4 /\ r0 / &4 < r0 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CYCLE_BUMP_SMOOTH] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CYCLE_BUMP_NZ o
      CONJ (ASSUME `&0 <= r0 / &4`) o CONJ (ASSUME `r0 / &4 < r0 / &2`)) THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_CYCLE_BUMP_1 THEN ASM_REAL_ARITH_TAC]);;

let ns_pf_cycle_psi = new_definition
 `ns_pf_cycle_psi = ns_pf_cycle_bump (&1 / &5) (&3 / &10) (&1 / &2)`;;

let NS_PF_CYCLE_PSI = prove
 (`smooth_map_on (:real^1) (lift o ns_pf_cycle_psi o drop) /\
   (!s. abs(s - &1 / &2) <= &1 / &5 ==> ns_pf_cycle_psi s = &1) /\
   (!s. ~(ns_pf_cycle_psi s = &0) ==> abs(s - &1 / &2) < &1 / &3) /\
   (!s. &0 <= ns_pf_cycle_psi s /\ ns_pf_cycle_psi s <= &1)`,
  REWRITE_TAC[ns_pf_cycle_psi; NS_PF_CYCLE_BUMP_BOUNDS] THEN
  SUBGOAL_THEN `&0 <= &1 / &5 /\ &1 / &5 < &3 / &10` STRIP_ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CYCLE_BUMP_SMOOTH; NS_PF_CYCLE_BUMP_1] THEN
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CYCLE_BUMP_NZ o
    CONJ (ASSUME `&0 <= &1 / &5`) o CONJ (ASSUME `&1 / &5 < &3 / &10`)) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Collar cutoff chi_m: 0 for X <= xl, 1 for X >= xr.                        *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cycle_chim = new_definition
 `ns_pf_cycle_chim xl xr X = smooth_step((X - xl) / (xr - xl))`;;

let NS_PF_CYCLE_CHIM = prove
 (`!xl xr. xl < xr
           ==> smooth_map_on (:real^1) (lift o ns_pf_cycle_chim xl xr o drop) /\
               (!X. X <= xl ==> ns_pf_cycle_chim xl xr X = &0) /\
               (!X. xr <= X ==> ns_pf_cycle_chim xl xr X = &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_cycle_chim] THEN
  SUBGOAL_THEN `&0 < xr - xl` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; ns_pf_cycle_chim] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SM_STEP THEN REWRITE_TAC[OPEN_UNIV] THEN
    REWRITE_TAC[real_div] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SM_CMUL THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SM_SUB THEN
    REWRITE_TAC[OPEN_UNIV; NS_PF_CYCLE_SM_DROP; NS_PF_CYCLE_SM_CONST];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Positive integrals of continuous nonnegative functions.                   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CYCLE_SMOOTH_REAL_CONTINUOUS = prove
 (`!f s. smooth_map_on (:real^1) (lift o f o drop) ==> f real_continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_CYCLE_INTEGRAL_POS = prove
 (`!f a b c d e.
     a <= c /\ c < d /\ d <= b /\ &0 < e /\
     f real_continuous_on real_interval[a,b] /\
     (!x. x IN real_interval[a,b] ==> &0 <= f x) /\
     (!x. x IN real_interval[c,d] ==> e <= f x)
     ==> &0 < real_integral (real_interval[a,b]) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `f real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `real_interval[c,d] SUBSET real_interval[a,b]` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `f real_integrable_on real_interval[c,d]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `b:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[c,d]) f` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[c,d]) (\x. e)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST]];
    MATCH_MP_TAC REAL_INTEGRAL_SUBSET_LE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The bump phi of the reserved interval (i1, i2) and its moments.           *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cycle_phi = new_definition
 `ns_pf_cycle_phi i1 i2 = ns_pf_cycle_bump ((i2 - i1) / &8) ((i2 - i1) / &4) ((i1 + i2) / &2)`;;

let NS_PF_CYCLE_PHI = prove
 (`!i1 i2. i1 < i2
     ==> smooth_map_on (:real^1) (lift o ns_pf_cycle_phi i1 i2 o drop) /\
         (!x. ~(ns_pf_cycle_phi i1 i2 x = &0) ==> i1 < x /\ x < i2) /\
         (!x. abs(x - (i1 + i2) / &2) <= (i2 - i1) / &8 ==> ns_pf_cycle_phi i1 i2 x = &1) /\
         (!x. &0 <= ns_pf_cycle_phi i1 i2 x /\ ns_pf_cycle_phi i1 i2 x <= &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_cycle_phi; NS_PF_CYCLE_BUMP_BOUNDS] THEN
  SUBGOAL_THEN `&0 <= (i2 - i1) / &8 /\ (i2 - i1) / &8 < (i2 - i1) / &4` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CYCLE_BUMP_SMOOTH; NS_PF_CYCLE_BUMP_1] THEN
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CYCLE_BUMP_NZ o
    CONJ (ASSUME `&0 <= (i2 - i1) / &8`) o CONJ (ASSUME `(i2 - i1) / &8 < (i2 - i1) / &4`)) THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_CYCLE_PHI_MOMENT_SMOOTH = prove
 (`!i1 i2 e. i1 < i2
     ==> smooth_map_on (:real^1) (lift o (\x. x pow e * ns_pf_cycle_phi i1 i2 x) o drop)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CYCLE_SM_POW THEN REWRITE_TAC[OPEN_UNIV; NS_PF_CYCLE_SM_DROP];
    MATCH_MP_TAC NS_PF_CYCLE_SM_COMPOSE THEN
    ASM_SIMP_TAC[OPEN_UNIV; NS_PF_CYCLE_SM_DROP; NS_PF_CYCLE_PHI]]);;

let NS_PF_CYCLE_PHI_MOMENT_POS = prove
 (`!i1 i2 e. &0 <= i1 /\ i1 < i2
     ==> &0 < real_integral (real_interval[i1,i2]) (\x. x pow e * ns_pf_cycle_phi i1 i2 x)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CYCLE_PHI) THEN
  MATCH_MP_TAC NS_PF_CYCLE_INTEGRAL_POS THEN
  MAP_EVERY EXISTS_TAC
   [`(i1 + i2) / &2 - (i2 - i1) / &8`; `(i1 + i2) / &2 + (i2 - i1) / &8`;
    `((i1 + i2) / &2 - (i2 - i1) / &8) pow e`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_CYCLE_SMOOTH_REAL_CONTINUOUS THEN
    ASM_SIMP_TAC[NS_PF_CYCLE_PHI_MOMENT_SMOOTH];
    REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ns_pf_cycle_phi i1 i2 x = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RID] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]);;

(* Normalized profiles: integral of x^e times the profile equals one.        *)
let ns_pf_cycle_nprof = new_definition
 `ns_pf_cycle_nprof i1 i2 e x =
    inv(real_integral (real_interval[i1,i2]) (\x. x pow e * ns_pf_cycle_phi i1 i2 x)) *
    ns_pf_cycle_phi i1 i2 x`;;

let NS_PF_CYCLE_NPROF = prove
 (`!i1 i2 e. &0 <= i1 /\ i1 < i2
     ==> smooth_map_on (:real^1) (lift o ns_pf_cycle_nprof i1 i2 e o drop) /\
         (!x. ~(ns_pf_cycle_nprof i1 i2 e x = &0) ==> i1 < x /\ x < i2) /\
         real_integral (real_interval[i1,i2]) (\x. x pow e * ns_pf_cycle_nprof i1 i2 e x) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CYCLE_PHI) THEN
  MP_TAC(SPECL [`i1:real`; `i2:real`; `e:num`] NS_PF_CYCLE_PHI_MOMENT_POS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `I0 = real_integral (real_interval[i1,i2]) (\x. x pow e * ns_pf_cycle_phi i1 i2 x)` THEN
  DISCH_TAC THEN REWRITE_TAC[ns_pf_cycle_nprof] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; ns_pf_cycle_nprof] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SM_CMUL THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SM_COMPOSE THEN ASM_REWRITE_TAC[OPEN_UNIV; NS_PF_CYCLE_SM_DROP];
    REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[REAL_ARITH `x * i * p = i * (x * p)`] THEN
    MP_TAC(ISPECL [`\x. x pow e * ns_pf_cycle_phi i1 i2 x`; `inv I0`; `real_interval[i1,i2]`]
      REAL_INTEGRAL_LMUL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC NS_PF_CYCLE_SMOOTH_REAL_CONTINUOUS THEN
      ASM_SIMP_TAC[NS_PF_CYCLE_PHI_MOMENT_SMOOTH];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]]);;

print_string "NS_PF_CYCLE_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the explicit geometry of Section 6 and the existence of      *)
(* setups (non-vacuity of ns69_setup).  For a first band n0, centres cen and *)
(* radius r0, ns_pf_cycle_geo c n0 cen r0 uses the dyadic profile of f0, the *)
(* slow partition of f1, chosen representatives, the cutoffs and normalized  *)
(* bumps of f2.  The slots (cen, r0) are those of Lemma 6.1 in its threshold *)
(* form (NS_PF_LABELS_LEMMA_6_1_SP) for n0 >= N(c).                          *)
(* ========================================================================= *)

let NS_PF_CYCLE_FIXED_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < ns69_h c /\ ns69_h c < &1 / &100 /\
         &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c /\
         &0 < ns69_m1 c /\ ns69_m1 c < ns69_m2 c /\ ns69_m2 c < ns69_Xb c /\
         ns69_Xa c < ns69_m1 c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* Representatives: any point of the doubled box in the active region.       *)
let ns_pf_cycle_x0 = new_definition
 `ns_pf_cycle_x0 (c:ns69ctx) (lab:num#(int#int#int)#bool) =
    @x:real^3. x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c`;;

let ns_pf_cycle_geo = new_definition
 `ns_pf_cycle_geo (c:ns69ctx) n0 (cen:num#(int#int#int)#bool->real^2) r0 =
    ((n0, ns_pf_cycle_chi, ns_pf_cycle_sm, cen, r0, ns_pf_cycle_x0 c,
      ns_pf_cycle_chig r0, ns_pf_cycle_psi,
      ns_pf_cycle_chim (ns69_Xa c + (ns69_Xb c - ns69_Xa c) / &3)
                       (ns69_Xa c + &2 * (ns69_Xb c - ns69_Xa c) / &3),
      ns_pf_cycle_nprof (sqrt(&2 * ns69_m1 c)) (sqrt(&2 * ns69_m2 c)) 0,
      ns_pf_cycle_nprof (sqrt(&2 * ns69_m1 c)) (sqrt(&2 * ns69_m2 c)) 2,
      ns_pf_cycle_nprof (sqrt(&2 * ns69_m1 c)) (sqrt(&2 * ns69_m2 c)) 1,
      (\j:num. ns_pf_cycle_phi (sqrt(&2 * ns69_m1 c)) (sqrt(&2 * ns69_m2 c)))):ns69geo)`;;

let NS_PF_CYCLE_GEO_ACC = prove
 (`!(c:ns69ctx) n0 cen r0.
     ns69g_n0 (ns_pf_cycle_geo c n0 cen r0) = n0 /\
     ns69g_chi (ns_pf_cycle_geo c n0 cen r0) = ns_pf_cycle_chi /\
     ns69g_sm (ns_pf_cycle_geo c n0 cen r0) = ns_pf_cycle_sm /\
     ns69g_cen (ns_pf_cycle_geo c n0 cen r0) = cen /\
     ns69g_r0 (ns_pf_cycle_geo c n0 cen r0) = r0 /\
     ns69g_x0 (ns_pf_cycle_geo c n0 cen r0) = ns_pf_cycle_x0 c /\
     ns69g_chig (ns_pf_cycle_geo c n0 cen r0) = ns_pf_cycle_chig r0 /\
     ns69g_psi (ns_pf_cycle_geo c n0 cen r0) = ns_pf_cycle_psi /\
     ns69g_chim (ns_pf_cycle_geo c n0 cen r0) =
       ns_pf_cycle_chim (ns69_Xa c + (ns69_Xb c - ns69_Xa c) / &3)
                        (ns69_Xa c + &2 * (ns69_Xb c - ns69_Xa c) / &3) /\
     ns69g_rhob (ns_pf_cycle_geo c n0 cen r0) =
       ns_pf_cycle_nprof (sqrt(&2 * ns69_m1 c)) (sqrt(&2 * ns69_m2 c)) 0 /\
     ns69g_sgth (ns_pf_cycle_geo c n0 cen r0) =
       ns_pf_cycle_nprof (sqrt(&2 * ns69_m1 c)) (sqrt(&2 * ns69_m2 c)) 2 /\
     ns69g_sgz (ns_pf_cycle_geo c n0 cen r0) =
       ns_pf_cycle_nprof (sqrt(&2 * ns69_m1 c)) (sqrt(&2 * ns69_m2 c)) 1 /\
     ns69g_fiv (ns_pf_cycle_geo c n0 cen r0) =
       (\j:num. ns_pf_cycle_phi (sqrt(&2 * ns69_m1 c)) (sqrt(&2 * ns69_m2 c)))`,
  REWRITE_TAC(ns_pf_cycle_geo :: ns69geo_accessors));;

let NS_PF_CYCLE_GEO_WITH_N0 = prove
 (`!(c:ns69ctx) n0 cen r0 n1.
     ns69g_with_n0 (ns_pf_cycle_geo c n0 cen r0) n1 = ns_pf_cycle_geo c n1 cen r0`,
  REWRITE_TAC[ns_pf_cycle_geo; ns69g_with_n0]);;

let NS_PF_CYCLE_X0 = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     lab IN ns_labels c g
     ==> ns_pf_cycle_x0 c lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_labels; IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN
  STRIP_TAC THEN REWRITE_TAC[ns_pf_cycle_x0] THEN CONV_TAC SELECT_CONV THEN
  ASM_MESON_TAC[]);;

let NS_PF_CYCLE_GEO_BASE = prove
 (`!(c:ns69ctx) n0 cen r0.
     4 <= n0 /\ &0 < r0 ==> ns_geo_base c (ns_pf_cycle_geo c n0 cen r0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_geo_base; NS_PF_CYCLE_GEO_ACC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CYCLE_CHIG) THEN
  ASM_REWRITE_TAC[NS_PF_CYCLE_DYADIC_PROFILE; NS_PF_CYCLE_SLOW_PARTITION; NS_PF_CYCLE_PSI] THEN
  CONJ_TAC THENL [MESON_TAC[NS_PF_CYCLE_X0]; ALL_TAC] THEN
  EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_CYCLE_I12 = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 <= sqrt(&2 * ns69_m1 c) /\ sqrt(&2 * ns69_m1 c) < sqrt(&2 * ns69_m2 c)`,
  GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CYCLE_FIXED_FACTS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_CYCLE_GEO_MEAN = prove
 (`!(c:ns69ctx) n0 cen r0. ns69_fixed c ==> ns_geo_mean c (ns_pf_cycle_geo c n0 cen r0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CYCLE_FIXED_FACTS) THEN
  REWRITE_TAC[ns_geo_mean; NS_PF_CYCLE_GEO_ACC] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `i1 = sqrt(&2 * ns69_m1 c)` THEN ABBREV_TAC `i2 = sqrt(&2 * ns69_m2 c)` THEN
  SUBGOAL_THEN `&0 <= i1 /\ i1 < i2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["i1"; "i2"] THEN ASM_MESON_TAC[NS_PF_CYCLE_I12]; ALL_TAC] THEN
  ABBREV_TAC `xl = ns69_Xa c + (ns69_Xb c - ns69_Xa c) / &3` THEN
  ABBREV_TAC `xr = ns69_Xa c + &2 * (ns69_Xb c - ns69_Xa c) / &3` THEN
  SUBGOAL_THEN `ns69_Xa c < xl /\ xl < xr /\ xr < ns69_Xb c` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xl"; "xr"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`xl:real`; `xr:real`] NS_PF_CYCLE_CHIM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`i1:real`; `i2:real`] NS_PF_CYCLE_PHI) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`i1:real`; `i2:real`; `0`] NS_PF_CYCLE_NPROF) THEN
  MP_TAC(SPECL [`i1:real`; `i2:real`; `1`] NS_PF_CYCLE_NPROF) THEN
  MP_TAC(SPECL [`i1:real`; `i2:real`; `2`] NS_PF_CYCLE_NPROF) THEN
  ASM_REWRITE_TAC[real_pow; REAL_POW_1; REAL_MUL_LID; ETA_AX] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN REPEAT CONJ_TAC THEN
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         MAP_EVERY EXISTS_TAC [`xl:real`; `xr:real`] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
         GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Slots (Lemma 6.1 in its threshold form) and the existence of setups.      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CYCLE_SLOTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?N. !n0. N <= n0 /\ 4 <= n0
                  ==> ?(cen:num#(int#int#int)#bool->real^2) r0.
                        ns_slot_system c (ns_pf_cycle_geo c n0 cen r0)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_LABELS_LEMMA_6_1_SP) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n0:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ns_pf_cycle_geo c n0 (\lab. vec 0) (&1)`) THEN
  ASM_REWRITE_TAC[NS_PF_CYCLE_GEO_ACC; NS_PF_CYCLE_SLOW_PARTITION] THEN
  DISCH_THEN(X_CHOOSE_THEN `cen:num#(int#int#int)#bool->real^2`
    (X_CHOOSE_THEN `r0:real` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`cen:num#(int#int#int)#bool->real^2`; `r0:real`] THEN
  MP_TAC(ISPECL [`c:ns69ctx`;
                 `ns69g_with_slots (ns_pf_cycle_geo c n0 (\lab. vec 0) (&1)) cen r0`;
                 `ns_pf_cycle_geo c n0 cen r0`] NS_PF_LABELS_SLOT_SYSTEM_DEPS) THEN
  REWRITE_TAC[NS_PF_CYCLE_GEO_ACC; NS_PF_LABELS_WITH_SLOTS] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_CYCLE_SLOT_R0 = prove
 (`!(c:ns69ctx) (g:ns69geo). ns_slot_system c g ==> &0 < ns69g_r0 g`,
  SIMP_TAC[ns_slot_system]);;

(* Non-vacuity: for every large first band the explicit geometry (with the  *)
(* slots of Lemma 6.1) is a setup with the Section 8 profiles.              *)
let NS_PF_CYCLE_SETUP_EXISTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?N. 4 <= N /\
             !n0. N <= n0
                  ==> ?(cen:num#(int#int#int)#bool->real^2) r0.
                        &0 < r0 /\
                        ns69_setup c (ns_pf_cycle_geo c n0 cen r0) (&1) /\
                        ns_geo_mean c (ns_pf_cycle_geo c n0 cen r0)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CYCLE_SLOTS) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `MAX 4 N` THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n0:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n0:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cen:num#(int#int#int)#bool->real^2`
    (X_CHOOSE_THEN `r0:real` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`cen:num#(int#int#int)#bool->real^2`; `r0:real`] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CYCLE_SLOT_R0) THEN
  REWRITE_TAC[NS_PF_CYCLE_GEO_ACC] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ns69_setup; NS_PF_CYCLE_GEO_MEAN; REAL_LT_01] THEN
  MATCH_MP_TAC NS_PF_CYCLE_GEO_BASE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NS_PF_CYCLE_SETUP_NONEMPTY = prove
 (`!c:ns69ctx. ns69_fixed c ==> ?(g:ns69geo) us. ns69_setup c g us /\ ns_geo_mean c g`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CYCLE_SETUP_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `N:num`))) THEN
  REWRITE_TAC[LE_REFL] THEN MESON_TAC[]);;

(* Raising the first band of the explicit geometry keeps the setup.         *)
let NS_PF_CYCLE_SETUP_RAISE = prove
 (`!(c:ns69ctx) n0 cen r0 us n1.
     ns69_setup c (ns_pf_cycle_geo c n0 cen r0) us /\ n0 <= n1
     ==> ns69_setup c (ns_pf_cycle_geo c n1 cen r0) us /\
         ns_geo_mean c (ns_pf_cycle_geo c n1 cen r0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_CYCLE_GEO_MEAN] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns_pf_cycle_geo c n0 cen r0`; `n1:num`] NS_PF_LABELS_GEO_BASE_MONO) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns_pf_cycle_geo c n0 cen r0`; `n1:num`] NS_PF_LABELS_SLOT_MONO) THEN
  ASM_REWRITE_TAC[NS_PF_CYCLE_GEO_ACC; NS_PF_CYCLE_GEO_WITH_N0] THEN SIMP_TAC[]);;

print_string "NS_PF_CYCLE_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: first-band raises and ns_eventually_g; Proposition 9.5,      *)
(* primary part (NS_PROP_9_5_PRIMARY): a setup whose every raise of the     *)
(* first band is cyclable, from the eventual Propositions 7.2 and 7.5.       *)
(* ========================================================================= *)

let NS_PF_CYCLE_WITH_N0_TWICE = prove
 (`!(g:ns69geo) a b. ns69g_with_n0 (ns69g_with_n0 g a) b = ns69g_with_n0 g b`,
  REWRITE_TAC[FORALL_PAIR_THM; ns69g_with_n0]);;

let NS_PF_CYCLE_WITH_N0_SELF = prove
 (`!(g:ns69geo). ns69g_with_n0 g (ns69g_n0 g) = g`,
  REWRITE_TAC[FORALL_PAIR_THM; ns69g_with_n0] THEN REWRITE_TAC ns69geo_accessors);;

let NS_PF_CYCLE_MAX_LE = prove
 (`!a b n. MAX a b <= n <=> a <= n /\ b <= n`,
  ARITH_TAC);;

let NS_PF_CYCLE_EVENTUALLY_AND = prove
 (`!(g:ns69geo) P Q.
     ns_eventually_g g P /\ ns_eventually_g g Q ==> ns_eventually_g g (\g'. P g' /\ Q g')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `N1:num`) (X_CHOOSE_TAC `N2:num`)) THEN
  EXISTS_TAC `MAX N1 N2` THEN REWRITE_TAC[NS_PF_CYCLE_MAX_LE] THEN
  ASM_SIMP_TAC[]);;

let NS_PF_CYCLE_EVENTUALLY_MONO = prove
 (`!(g:ns69geo) P Q. (!g'. P g' ==> Q g') /\ ns_eventually_g g P ==> ns_eventually_g g Q`,
  REWRITE_TAC[ns_eventually_g] THEN MESON_TAC[]);;

let NS_PF_CYCLE_EVENTUALLY_RAISE = prove
 (`!(g:ns69geo) P n. ns_eventually_g g P ==> ns_eventually_g (ns69g_with_n0 g n) P`,
  REWRITE_TAC[ns_eventually_g; NS_PF_CYCLE_WITH_N0_TWICE]);;

let NS_PF_CYCLE_GEO_MEAN_WITH_N0 = prove
 (`!(c:ns69ctx) (g:ns69geo) n1. ns_geo_mean c (ns69g_with_n0 g n1) <=> ns_geo_mean c g`,
  REWRITE_TAC[FORALL_PAIR_THM; ns69g_with_n0; ns_geo_mean] THEN REWRITE_TAC ns69geo_accessors);;

let NS_PF_CYCLE_SETUP_MONO = prove
 (`!(c:ns69ctx) (g:ns69geo) us n1.
     ns69_setup c g us /\ ns69g_n0 g <= n1 ==> ns69_setup c (ns69g_with_n0 g n1) us`,
  REWRITE_TAC[ns69_setup] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[NS_PF_LABELS_GEO_BASE_MONO; NS_PF_LABELS_SLOT_MONO]);;

(* ------------------------------------------------------------------------- *)
(* NS_PROP_9_5_PRIMARY.                                                       *)
(* ------------------------------------------------------------------------- *)

let NS_PROP_9_5_PRIMARY = prove
 (`!c:ns69ctx. ns69_fixed c
    ==> ?(g:ns69geo) us. ns69_setup c g us /\
          (!n1. ns69g_n0 g <= n1
                ==> ?w0. ns69_cyclable c (ns69g_with_n0 g n1) us w0)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CYCLE_SETUP_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `N0:num`))) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cen:num#(int#int#int)#bool->real^2`
    (X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `g0 = ns_pf_cycle_geo c N0 cen r0` THEN
  SUBGOAL_THEN `ns69g_n0 g0 = N0` ASSUME_TAC THENL
   [EXPAND_TAC "g0" THEN REWRITE_TAC[NS_PF_CYCLE_GEO_ACC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g0:ns69geo`; `&1`] (CONJUNCT1 NS_PROP_7_2)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g0:ns69geo`; `&1`] (CONJUNCT1 NS_PROP_7_5)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g0:ns69geo`; `&1`] (CONJUNCT2 NS_PROP_7_5)) THEN
  ASM_REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `N3:num` (LABEL_TAC "prim")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "cov")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "pulse")) THEN
  MAP_EVERY EXISTS_TAC [`ns69g_with_n0 g0 (MAX N0 (MAX N1 (MAX N2 N3)))`; `&1`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CYCLE_SETUP_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_CYCLE_WITH_N0_TWICE; NS_PF_LABELS_WITH_N0; NS_PF_CYCLE_MAX_LE] THEN
  X_GEN_TAC `n1:num` THEN STRIP_TAC THEN
  USE_THEN "prim" (MP_TAC o C MATCH_MP (ASSUME `(N3:num) <= n1`) o SPEC `n1:num`) THEN
  DISCH_THEN(X_CHOOSE_TAC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`) THEN
  EXISTS_TAC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
  REWRITE_TAC[ns69_cyclable] THEN ASM_REWRITE_TAC[NS_PF_CYCLE_GEO_MEAN_WITH_N0] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CYCLE_SETUP_MONO THEN ASM_REWRITE_TAC[];
    USE_THEN "pulse" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "cov" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_CYCLE_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: runs of correction states and the reduction of              *)
(* NS_PROP_9_5_RUN to the cycle core (initial state + one cycle) for good    *)
(* primary data: the explicit W0 of Proposition 7.5 built from homogeneous  *)
(* pulses (ns_pf_cov_w0, ns_pf_cov_H of ns_pf_cov_defs.ml).                  *)
(* ========================================================================= *)

(* Dependent choice along the stages (copy of NS_RUN_EXISTS of              *)
(* ns_sec69_asm.ml, which this unit cannot load).                            *)
let NS_PF_CYCLE_RUN_EXISTS = prove
 (`!(S:num->A->bool) (R:num->A->A->bool) a0.
     S 0 a0 /\ (!j a. S j a ==> ?b. S (SUC j) b /\ R j a b)
     ==> ?f. f 0 = a0 /\ (!j. S j (f j)) /\ (!j. R j (f j) (f (SUC j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_TAC `nx:num->A->A`) THEN
  MP_TAC(ISPECL [`a0:A`; `\(b:A) (j:num). (nx:num->A->A) j b`] num_RECURSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:num->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!j. (S:num->A->bool) j (f j)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

new_type_abbrev("ns_pf_cycle_st",
 `:(int->bool)#(num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)#
   (num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)#
   (real^(3,2)finite_sum->real^1)#(real^(3,2)finite_sum->real^1)#(real^(3,2)finite_sum->real^1)`);;

(* The run of states from an initial state and the one-cycle property.      *)
let NS_PF_CYCLE_STATE_RUN = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
    (?Hs wpot wpr Psi vth pm. ns_cstate c g us w0 0 Hs wpot wpr Psi vth pm) /\
    (!j Hs wpot wpr Psi vth pm.
       ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
       ==> ?Hs' wpot' wpr' Psi' vth' pm'.
             ns_cstate c g us w0 (SUC j) Hs' wpot' wpr' Psi' vth' pm' /\
             ns_cstep c g us j Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm')
    ==> ?(Hs:num->int->bool) (wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
         (wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
         (Psi:num->real^(3,2)finite_sum->real^1) (vth:num->real^(3,2)finite_sum->real^1)
         (pm:num->real^(3,2)finite_sum->real^1).
          (!j. ns_cstate c g us w0 j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j)) /\
          (!j. ns_cstep c g us j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j)
                        (Hs (SUC j)) (wpot (SUC j)) (wpr (SUC j)) (Psi (SUC j)) (vth (SUC j))
                        (pm (SUC j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `Hs0:int->bool`
   (X_CHOOSE_THEN `wpot0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
   (X_CHOOSE_THEN `wpr0:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`
   (X_CHOOSE_THEN `Psi0:real^(3,2)finite_sum->real^1`
   (X_CHOOSE_THEN `vth0:real^(3,2)finite_sum->real^1`
   (X_CHOOSE_TAC `pm0:real^(3,2)finite_sum->real^1`)))))) ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\j (st:ns_pf_cycle_st). ns_cstate c g us w0 j (FST st) (FST(SND st)) (FST(SND(SND st)))
                       (FST(SND(SND(SND st)))) (FST(SND(SND(SND(SND st))))) (SND(SND(SND(SND(SND st)))))`;
    `\j (st:ns_pf_cycle_st) (st':ns_pf_cycle_st).
       ns_cstep c g us j (FST st) (FST(SND st)) (FST(SND(SND st)))
                (FST(SND(SND(SND st)))) (FST(SND(SND(SND(SND st))))) (SND(SND(SND(SND(SND st)))))
                (FST st') (FST(SND st')) (FST(SND(SND st')))
                (FST(SND(SND(SND st')))) (FST(SND(SND(SND(SND st'))))) (SND(SND(SND(SND(SND st')))))`;
    `(Hs0,wpot0,wpr0,Psi0,vth0,pm0):ns_pf_cycle_st`] NS_PF_CYCLE_RUN_EXISTS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`j:num`; `st:ns_pf_cycle_st`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`j:num`; `FST(st:ns_pf_cycle_st)`; `FST(SND(st:ns_pf_cycle_st))`;
      `FST(SND(SND(st:ns_pf_cycle_st)))`; `FST(SND(SND(SND(st:ns_pf_cycle_st))))`;
      `FST(SND(SND(SND(SND(st:ns_pf_cycle_st)))))`; `SND(SND(SND(SND(SND(st:ns_pf_cycle_st)))))`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Hs':int->bool`
     (X_CHOOSE_THEN `wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
     (X_CHOOSE_THEN `wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`
     (X_CHOOSE_THEN `Psi':real^(3,2)finite_sum->real^1`
     (X_CHOOSE_THEN `vth':real^(3,2)finite_sum->real^1`
     (X_CHOOSE_THEN `pm':real^(3,2)finite_sum->real^1` STRIP_ASSUME_TAC)))))) THEN
    EXISTS_TAC `(Hs',wpot',wpr',Psi',vth',pm'):ns_pf_cycle_st` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:num->ns_pf_cycle_st` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`\j. FST((f:num->ns_pf_cycle_st) j)`; `\j. FST(SND((f:num->ns_pf_cycle_st) j))`;
      `\j. FST(SND(SND((f:num->ns_pf_cycle_st) j)))`; `\j. FST(SND(SND(SND((f:num->ns_pf_cycle_st) j))))`;
      `\j. FST(SND(SND(SND(SND((f:num->ns_pf_cycle_st) j)))))`;
      `\j. SND(SND(SND(SND(SND((f:num->ns_pf_cycle_st) j)))))`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Good primary data.                                                        *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cycle_good = new_definition
 `ns_pf_cycle_good (c:ns69ctx) (g:ns69geo) us
                   (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) <=>
    ns69_cyclable c g us w0 /\ ns_pf_cov_ucone c g us /\
    ?C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3).
       &0 < c1 /\ ns_pf_cov_hpulse c g us C c1 th /\
       ns_covmat_ok c g (ns_pf_cov_H c g th) /\ w0 = ns_pf_cov_w0 c g th`;;

let NS_PF_CYCLE_GOOD_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us /\ ns_geo_mean c g /\ ns_eventually_g g (\g'. ns_pf_cov_ucone c g' us)
     ==> ns_eventually_g g (\g'. ?w0. ns_pf_cycle_good c g' us w0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_HPULSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`]
    NS_PF_COV_PROP_7_5_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Ne:num` (LABEL_TAC "expl")) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] (CONJUNCT1 NS_PROP_7_2)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_eventually_g g (\g'. ?th. ns_pf_cov_hpulse c g' us C c1 th)` THEN
  UNDISCH_TAC `ns_eventually_g g (\g'. ns_pf_cov_ucone c g' us)` THEN
  REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `Nu:num` (LABEL_TAC "ucone")) THEN
  DISCH_THEN(X_CHOOSE_THEN `Nh:num` (LABEL_TAC "hpulse")) THEN
  DISCH_THEN(X_CHOOSE_THEN `Np:num` (LABEL_TAC "pulse")) THEN
  EXISTS_TAC `MAX (ns69g_n0 g) (MAX Ne (MAX Nu (MAX Nh Np)))` THEN
  REWRITE_TAC[NS_PF_CYCLE_MAX_LE] THEN X_GEN_TAC `n1:num` THEN STRIP_TAC THEN
  USE_THEN "hpulse" (MP_TAC o C MATCH_MP (ASSUME `(Nh:num) <= n1`) o SPEC `n1:num`) THEN
  DISCH_THEN(X_CHOOSE_TAC `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`) THEN
  USE_THEN "expl" (MP_TAC o SPECL [`n1:num`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC `ns_pf_cov_w0 c (ns69g_with_n0 g n1) th` THEN
  REWRITE_TAC[ns_pf_cycle_good; ns69_cyclable] THEN
  ASM_REWRITE_TAC[NS_PF_CYCLE_GEO_MEAN_WITH_N0] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CYCLE_SETUP_MONO THEN ASM_REWRITE_TAC[];
    USE_THEN "pulse" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ns_pf_cov_H c (ns69g_with_n0 g n1) th` THEN ASM_REWRITE_TAC[];
    USE_THEN "ucone" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`;
                          `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The cycle core (Proposition 9.5, state part, and Proposition 9.6) at a    *)
(* geometry, for every good primary data, and the reduction of              *)
(* NS_PROP_9_5_RUN to it.                                                    *)
(* ------------------------------------------------------------------------- *)

let ns_pf_cycle_core = new_definition
 `ns_pf_cycle_core (c:ns69ctx) (g:ns69geo) us <=>
    !w0. ns_pf_cycle_good c g us w0
         ==> (?Hs wpot wpr Psi vth pm. ns_cstate c g us w0 0 Hs wpot wpr Psi vth pm) /\
             (!j Hs wpot wpr Psi vth pm.
                ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
                ==> ?Hs' wpot' wpr' Psi' vth' pm'.
                      ns_cstate c g us w0 (SUC j) Hs' wpot' wpr' Psi' vth' pm' /\
                      ns_cstep c g us j Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm')`;;

let NS_PF_CYCLE_SETUP_US = prove
 (`!(c:ns69ctx) (g:ns69geo) us us'. ns69_setup c g us /\ &0 < us' ==> ns69_setup c g us'`,
  SIMP_TAC[ns69_setup]);;

let NS_PF_CYCLE_RUN_FROM_CORE = prove
 (`(!(c:ns69ctx) (g:ns69geo) us.
      ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
      ==> ns_eventually_g g (\g'. ns_pf_cycle_core c g' us))
   ==> !c:ns69ctx. ns69_fixed c
         ==> ?(g:ns69geo) us. ns69_setup c g us /\
               ns_eventually_g g
                (\g'. ?w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
                        ns69_cyclable c g' us w0 /\
                        ?(Hs:num->int->bool) (wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                         (wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
                         (Psi:num->real^(3,2)finite_sum->real^1) (vth:num->real^(3,2)finite_sum->real^1)
                         (pm:num->real^(3,2)finite_sum->real^1).
                          (!j. ns_cstate c g' us w0 j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j)) /\
                          (!j. ns_cstep c g' us j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j)
                                 (Hs (SUC j)) (wpot (SUC j)) (wpr (SUC j)) (Psi (SUC j)) (vth (SUC j)) (pm (SUC j))))`,
  DISCH_TAC THEN X_GEN_TAC `c:ns69ctx` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CYCLE_SETUP_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `N0:num`))) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cen:num#(int#int#int)#bool->real^2`
    (X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `g0 = ns_pf_cycle_geo c N0 cen r0` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g0:ns69geo`; `&1`] NS_PF_COV_UCONE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:real` (MP_TAC o SPEC `max (&1) u0`)) THEN
  REWRITE_TAC[REAL_ARITH `u0 <= max (&1) u0`] THEN DISCH_TAC THEN
  ABBREV_TAC `us = max (&1) u0` THEN
  SUBGOAL_THEN `ns69_setup c g0 us` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CYCLE_SETUP_US THEN EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "us" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`g0:ns69geo`; `us:real`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g0:ns69geo`; `us:real`] NS_PF_CYCLE_GOOD_EVENTUALLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:ns69ctx`; `g0:ns69geo`; `us:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_CYCLE_EVENTUALLY_MONO THEN
  EXISTS_TAC `\g':ns69geo. (?w0. ns_pf_cycle_good c g' us w0) /\ ns_pf_cycle_core c g' us` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g':ns69geo` THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_TAC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`)
      MP_TAC) THEN
    REWRITE_TAC[ns_pf_cycle_core] THEN
    DISCH_THEN(MP_TAC o SPEC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ns_pf_cycle_good]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CYCLE_STATE_RUN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`g0:ns69geo`;
        `\g':ns69geo. ?w0. ns_pf_cycle_good c g' us w0`;
        `\g':ns69geo. ns_pf_cycle_core c g' us`] NS_PF_CYCLE_EVENTUALLY_AND)) THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

print_string "NS_PF_CYCLE_F5_LOADED\n";;

