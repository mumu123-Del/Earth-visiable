(* ========================================================================= *)
(* File ns_t46_p410b_core2.ml: fragment f20 of the proof of Propositions     *)
(* B.3-B.6 (p410b_nh, p410b_ce, SEG_IN, BARRIER), on top of                  *)
(* ns_t46_p410b_core.ml (fragments f0-f19: the App B construction and the    *)
(* first-collar cone).  The remaining fragments f21-f25 are in               *)
(* ns_t46_p410b.ml.                                                          *)
(* ========================================================================= *)

needs "src/ns_t46_p410b_core.ml";;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f20: the interface used by the pieces CE, LATE and P3            *)
(* (ns_t46_p410ce.ml, ns_t46_p410late.ml, ns_t46_p410p3.ml).                 *)
(*  - p410b_nh: estimates of the natural parts on [0, b0] (provided by the   *)
(*    natural-estimate lemmas of ns_t46_p410b.ml);                           *)
(*  - p410b_ce: closeness of a profile pair (Fp, U) to the reference         *)
(*    (U = 4 eta + j0, F_eta / F = Lam zeta, Pi = Pi0) on [0, Xm];           *)
(*  - the generic barrier lemma for ps1m (paper Lemma B.4 comparison).      *)
(* ========================================================================= *)

let p410b_nh = new_definition
 `p410b_nh h j0 sg Lam (Fn:real^2->real^1) (Un:real^2->real^1) b0 dU Q Fmax D1 <=>
    !s eta. &0 <= s /\ s <= b0 /\ abs eta <= &1
      ==> &0 < ns_pv Fn s eta /\ ns_pv Fn s eta <= Fmax /\
          abs(ns_peta Fn s eta / ns_pv Fn s eta - Lam * p410_zeta h j0 sg eta) <= Q /\
          &0 <= ns_profa Fn s eta /\
          ns_profa Fn s eta <= &11 * p410_chi h j0 sg eta + &1 / &100 /\
          abs(ns_pv Un s eta - p410_Us j0 eta) <= dU /\
          abs(ns_peta Un s eta - &4) <= dU /\
          abs(s * ns_pX Un s eta) <= dU /\
          abs(s * drop(iterated_partial [2;1] Un (vector[s; eta]))) <= dU /\
          abs(s * drop(iterated_partial [2;1] Fn (vector[s; eta]))) <= D1`;;

let p410b_ce = new_definition
 `p410b_ce h (Pi0:real->real) j0 sg Lam (Fp:real^2->real^1) (U:real^2->real^1) Xm dU Q Fmax <=>
    !X eta. &0 <= X /\ X <= Xm /\ abs eta <= &1
      ==> &0 < ns_pv Fp X eta /\ ns_pv Fp X eta <= Fmax /\
          abs(ns_peta Fp X eta / ns_pv Fp X eta - Lam * p410_zeta h j0 sg eta) <= Q /\
          abs(ns_pv U X eta - p410_Us j0 eta) <= dU /\
          abs(ns_peta U X eta - &4) <= dU /\
          abs(X * ns_pX U X eta) <= dU /\
          abs(ns_avg U X eta - p410_Us j0 eta) <= dU /\
          abs(ns_avg_eta U X eta - &4) <= dU /\
          abs(ns_pv (p410_press Pi0 Fp) X eta - Pi0 eta) <= dU /\
          abs(ns_peta (p410_press Pi0 Fp) X eta - real_derivative Pi0 eta) <= dU /\
          abs(X * ns_pX (p410_press Pi0 Fp) X eta) <= dU`;;

(* The barrier: if F > 0 is non-increasing in X and Sq >= s >= 0 on [X1, X], *)
(* then ps1m(X) >= ps1m(X1) X1 / X + s (X^2 - X1^2) / (2 L X).               *)
let NS_T46P410B_SEG_IN = prove
 (`!V X eta x. ns_bp_star V /\ vector[X;eta]:real^2 IN V /\ &0 < X /\ &0 <= x /\ x <= X
               ==> vector[x;eta]:real^2 IN V`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[X;eta]:real^2`; `x / X`] o REWRITE_RULE[ns_bp_star]) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL; VECTOR_2] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `x / X * X = x` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD]);;

let NS_T46P410B_BARRIER = prove
 (`!h (Pi0:real->real) V (Fp:real^2->real^1) (U:real^2->real^1) X1 X eta s.
     &0 <= h /\ h < &1 / &2 /\ abs eta <= &1 /\ open V /\ ns_bp_star V /\
     smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V (\w:real^2. lift(Pi0(w$2))) /\
     &0 <= X1 /\ X1 <= X /\ &0 < X /\ vector[X;eta]:real^2 IN V /\
     (!w:real^2. w IN V ==> &0 < drop(Fp w)) /\
     (!x. &0 <= x /\ x <= X ==> ns_pX Fp x eta <= &0) /\
     (&0 < X1 ==> &0 <= ns_bp_ps1m h Fp U X1 eta) /\
     &0 <= s /\ (!x. X1 <= x /\ x <= X ==> s <= ns_profSq h Fp U x eta)
     ==> ns_bp_ps1m h Fp U X1 eta * X1 / X + s * (X pow 2 - X1 pow 2) / (&2 * ns_Lh h eta * X)
         <= ns_bp_ps1m h Fp U X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> vector[x;eta]:real^2 IN V` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410B_SEG_IN THEN EXISTS_TAC `X:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `L = ns_Lh h eta` THEN
  ABBREV_TAC `g = \x. ns_profH Fp x eta * ns_profSq h Fp U x eta` THEN
  SUBGOAL_THEN `g real_continuous_on real_interval[&0,X]` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                   `Fp:real^2->real^1`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN ASM_SIMP_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`V:real^2->bool`;
      `\w:real^2. lift(ns_profH Fp (w$1) (w$2) * ns_profSq h Fp U (w$1) (w$2))`;
      `eta:real`; `real_interval[&0,X]`] NSMF_PV_CONT) THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; ns_pv; VECTOR_2; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC `Fv = ns_pv Fp X eta` THEN
  SUBGOAL_THEN `&0 < Fv` ASSUME_TAC THENL
   [EXPAND_TAC "Fv" THEN REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ x <= X ==> Fv <= ns_pv Fp x eta` ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN EXPAND_TAC "Fv" THEN
    MP_TAC(ISPECL [`\t. --(ns_pv (Fp:real^2->real^1) t eta)`; `\t. --(ns_pX (Fp:real^2->real^1) t eta)`;
                   `x:real`; `X:real`] NS_T46P410B_MONO_DERIV) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `t:real` THEN STRIP_TAC THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN MATCH_MP_TAC NSMF_PV_DERIV_X THEN
        EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `x <= &0 ==> &0 <= --x`) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `X:real`; `eta:real`] NS_T46P410B_INT_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN REWRITE_TAC[ns_pv] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[ns_profH] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `g real_integrable_on real_interval[&0,X]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * L * X1 * Fv * ns_bp_ps1m h Fp U X1 eta <= real_integral (real_interval[&0,X1]) g`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `X1 = &0` THENL
     [ASM_SIMP_TAC[REAL_INTEGRAL_NULL; REAL_LE_REFL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                   `X1:real`; `eta:real`] NS_T46P410B_INT_FORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN REWRITE_TAC[ns_pv] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[ns_profH] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < ns_pv Fp X1 eta /\ Fv <= ns_pv Fp X1 eta` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[REAL_LTE_TRANS]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `real_integral (real_interval[&0,X1]) g =
                  ns_bp_ps1m h Fp U X1 eta * (L * &2 * X1 * ns_pv Fp X1 eta)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `ns_bp_ps1m h Fp U X1 eta`)) (lhs(concl th)))) THEN
      MATCH_MP_TAC(REAL_FIELD `~(d = &0) ==> a = a / d * d`) THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN NS_T46P410B_POS_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `&0 < X1`)) (concl th) &&
      is_imp(concl th))) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `(L * &2 * X1) * p * Fv <= (L * &2 * X1) * p * F1
                             ==> &2 * L * X1 * Fv * p <= p * (L * &2 * X1 * F1)`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [NS_T46P410B_POS_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s * Fv * (X pow 2 - X1 pow 2) <= real_integral (real_interval[X1,X]) g` ASSUME_TAC THENL
   [SUBGOAL_THEN `((\x. s * Fv * (&2 * x)) has_real_integral (s * Fv * (X pow 2 - X1 pow 2)))
                  (real_interval[X1,X])` ASSUME_TAC THENL
     [SUBGOAL_THEN `s * Fv * (X pow 2 - X1 pow 2) = (\x. s * Fv * x pow 2) X - (\x. s * Fv * x pow 2) X1`
      SUBST1_TAC THENL [REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    MATCH_MP_TAC REAL_INTEGRAL_LE THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC `s * Fv * (X pow 2 - X1 pow 2)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN MAP_EVERY EXISTS_TAC [`&0`; `X:real`] THEN
      ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      EXPAND_TAC "g" THEN REWRITE_TAC[ns_profH] THEN
      SUBGOAL_THEN `Fv <= ns_pv Fp x eta /\ s <= ns_profSq h Fp U x eta` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `(&2 * x) * Fv * s <= (&2 * x) * ns_pv Fp x eta * q
                               ==> s * Fv * (&2 * x) <= (&2 * x * ns_pv Fp x eta) * q`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `X:real`; `X1:real`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `&0 < L * &2 * X * Fv` ASSUME_TAC THENL [NS_T46P410B_POS_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `(ns_bp_ps1m h Fp U X1 eta * X1 / X + s * (X pow 2 - X1 pow 2) / (&2 * L * X)) *
                (L * &2 * X * Fv) =
                &2 * L * X1 * Fv * ns_bp_ps1m h Fp U X1 eta + s * Fv * (X pow 2 - X1 pow 2)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < X` THEN UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

