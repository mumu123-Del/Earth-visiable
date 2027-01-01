(* ========================================================================= *)
(* File ns_t46_p410ce.ml: NS_T46P410B_CE, a piece of the proof of            *)
(* Propositions B.3-B.6: closeness of the natural parts (p410b_nh on         *)
(* [0, psi_max]) implies closeness (p410b_ce) of the composite profile       *)
(* (p410b_cF, p410b_cU) on [0, 110].  Base: ns_t46_p410b_core2.ml (which     *)
(* needs ns_t46_p410b_core.ml).                                              *)
(*                                                                           *)
(* Fragment f0: generic tools.  A derivative rule for the eta-lines of the    *)
(* shear term, the integral of a function vanishing outside [a, c] with      *)
(* |x g(x)| <= A (bounded by A log(c / a)), radial averages of bounded       *)
(* profiles, and Ax >= 0.                                                     *)
(* ========================================================================= *)

needs "src/ns_t46_p410b_core2.ml";;

prioritize_real();;

type_invention_error := true;;

(* Derivative of e |-> -(C1 p1(e)) + C2 p2(e) p3(e) z(e).                     *)
let NS_T46P410CE_DERIV4 = prove
 (`!(p1:real->real) p2 p3 z d1 d2 d3 dz C1 C2 eta.
     (p1 has_real_derivative d1) (atreal eta) /\ (p2 has_real_derivative d2) (atreal eta) /\
     (p3 has_real_derivative d3) (atreal eta) /\ (z has_real_derivative dz) (atreal eta)
     ==> ((\e. --(C1 * p1 e) + C2 * p2 e * p3 e * z e) has_real_derivative
          --(C1 * d1) + C2 * (d2 * p3 eta * z eta + p2 eta * d3 * z eta + p2 eta * p3 eta * dz))
         (atreal eta)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\e. p3 e * z e) has_real_derivative p3 eta * dz + d3 * z eta) (atreal eta)`
  ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `((\e. p2 e * (\e. p3 e * z e) e) has_real_derivative
                 p2 eta * (p3 eta * dz + d3 * z eta) + d2 * (\e. p3 e * z e) eta) (atreal eta)`
  MP_TAC THENL [MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\e. --(C1 * p1 e) + C2 * (\e. p2 e * p3 e * z e) e) has_real_derivative
                 --(C1 * d1) + C2 * (p2 eta * (p3 eta * dz + d3 * z eta) + d2 * (p3 eta * z eta)))
                (atreal eta)` MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC REAL_RING]);;

(* |int_a^m g| <= A (log m - log a) when |x g(x)| <= A on [a, m], a > 0.      *)
let NS_T46P410CE_LOG_INT0 = prove
 (`!(g:real->real) a m A.
     &0 < a /\ a <= m /\ &0 <= A /\ g real_integrable_on real_interval[a,m] /\
     (!x. a <= x /\ x <= m ==> abs(x * g x) <= A)
     ==> abs(real_integral (real_interval[a,m]) g) <= A * (log m - log a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\x. A * inv x) has_real_integral (A * log m - A * log a)) (real_interval[a,m])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x. A * log x`; `\x. A * inv x`; `a:real`; `m:real`]
                  REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[a,m]) (\x. A * inv x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC `A * log m - A * log a` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN REAL_ARITH_TAC];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN REAL_ARITH_TAC]);;

(* A continuous g on [0, X] vanishing on [0, a] and on [c, X], with           *)
(* |x g(x)| <= A on [a, c]: |int_0^X g| <= A (log c - log a).                 *)
let NS_T46P410CE_LOG_INT = prove
 (`!(g:real->real) a c X A.
     &0 < a /\ a <= c /\ &0 <= X /\ &0 <= A /\
     g real_continuous_on real_interval[&0,X] /\
     (!x. &0 <= x /\ x <= X /\ x <= a ==> g x = &0) /\
     (!x. c <= x /\ x <= X ==> g x = &0) /\
     (!x. a <= x /\ x <= c /\ x <= X ==> abs(x * g x) <= A)
     ==> abs(real_integral (real_interval[&0,X]) g) <= A * (log c - log a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "Z1") (CONJUNCTS_THEN2 (LABEL_TAC "Z2") (LABEL_TAC "BD")))))))) THEN
  SUBGOAL_THEN `&0 <= log c - log a` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= y ==> &0 <= y - x`) THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:real->real) real_integrable_on real_interval[&0,X]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `X <= a` THENL
   [SUBGOAL_THEN `real_integral (real_interval[&0,X]) (g:real->real) =
                  real_integral (real_interval[&0,X]) (\x:real. &0)` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      USE_THEN "Z1" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_INTEGRAL_0; REAL_ABS_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `a <= X /\ a <= min X c /\ min X c <= X /\ &0 < min X c /\ min X c <= c`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(g:real->real) real_integrable_on real_interval[a,X]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN MAP_EVERY EXISTS_TAC [`&0`; `X:real`] THEN
    ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,X]) (g:real->real) =
                real_integral (real_interval[a,min X c]) g` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`g:real->real`; `&0`; `X:real`; `a:real`] REAL_INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `real_integral (real_interval[&0,a]) (g:real->real) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[&0,a]) (\x:real. &0)` THEN
      CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      USE_THEN "Z1" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LID] THEN
    MP_TAC(ISPECL [`g:real->real`; `a:real`; `X:real`; `min X c`] REAL_INTEGRAL_COMBINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC(REAL_ARITH `y = &0 ==> x + y = x`) THEN
    ASM_CASES_TAC `X <= c` THENL
     [MATCH_MP_TAC REAL_INTEGRAL_NULL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `real_integral (real_interval[min X c,X]) (\x:real. &0)` THEN
      CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
      MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      USE_THEN "Z2" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A * (log(min X c) - log a)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410CE_LOG_INT0 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN MAP_EVERY EXISTS_TAC [`&0`; `X:real`] THEN
      ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN USE_THEN "BD" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> x - z <= y - z`) THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[]]);;

(* Radial averages of bounded profiles.                                       *)
let NS_T46P410CE_SEG = prove
 (`!V X eta. ns_bp_star V /\ vector[X;eta]:real^2 IN V /\ &0 <= X
             ==> !x. &0 <= x /\ x <= X ==> vector[x;eta]:real^2 IN V`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:real = X` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410B_SEG_IN THEN EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410CE_AVG_BD = prove
 (`!V (U:real^2->real^1) X eta c B.
     open V /\ ns_bp_star V /\ smooth_map_on V U /\ vector[X;eta]:real^2 IN V /\ &0 <= X /\
     (!x. &0 <= x /\ x <= X ==> abs(ns_pv U x eta - c) <= B)
     ==> abs(ns_avg U X eta - c) <= B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "BD")))))) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `X:real`; `eta:real`] NS_T46P410CE_SEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `X = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[ns_avg; REAL_MUL_RZERO] THEN
    SIMP_TAC[REAL_INTEGRAL_CONST; REAL_POS; REAL_SUB_RZERO; REAL_MUL_RID] THEN
    USE_THEN "BD" MATCH_MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. ns_pv (U:real^2->real^1) x eta) real_integrable_on real_interval[&0,X]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC NSMF_PV_CONT THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `X:real`; `eta:real`] NS_T46P410B_AVG_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "AI" o CONJUNCT1) THEN
  SUBGOAL_THEN `abs(real_integral (real_interval[&0,X]) (\x. ns_pv (U:real^2->real^1) x eta - c))
                <= B * (X - &0)` MP_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_INT_SPLIT_BOUND0 THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST];
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,X]) (\x. ns_pv (U:real^2->real^1) x eta - c) =
                X * (ns_avg U X eta - c)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\x. ns_pv (U:real^2->real^1) x eta`; `\x:real. (c:real)`; `real_interval[&0,X]`]
                  REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[REAL_INTEGRAL_CONST; ASSUME `&0 <= X`] THEN
    USE_THEN "AI" (fun th -> REWRITE_TAC[GSYM th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_SUB_RZERO] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < X ==> abs X = X`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `X * abs(ns_avg (U:real^2->real^1) X eta - c) <= X * B` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

let NS_T46P410CE_AVGE_BD = prove
 (`!V (U:real^2->real^1) X eta c B.
     open V /\ ns_bp_star V /\ smooth_map_on V U /\ vector[X;eta]:real^2 IN V /\ &0 <= X /\
     (!x. &0 <= x /\ x <= X ==> abs(ns_peta U x eta - c) <= B)
     ==> abs(ns_avg_eta U X eta - c) <= B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "BD")))))) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `X:real`; `eta:real`] NS_T46P410CE_SEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `X = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[ns_avg_eta; REAL_MUL_RZERO] THEN
    SIMP_TAC[REAL_INTEGRAL_CONST; REAL_POS; REAL_SUB_RZERO; REAL_MUL_RID] THEN
    USE_THEN "BD" MATCH_MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. ns_peta (U:real^2->real^1) x eta) real_integrable_on real_interval[&0,X]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC NSMF_PETA_CONT THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `X:real`; `eta:real`] NS_T46P410B_AVG_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "AI" o CONJUNCT2) THEN
  SUBGOAL_THEN `abs(real_integral (real_interval[&0,X]) (\x. ns_peta (U:real^2->real^1) x eta - c))
                <= B * (X - &0)` MP_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_INT_SPLIT_BOUND0 THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST];
      REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,X]) (\x. ns_peta (U:real^2->real^1) x eta - c) =
                X * (ns_avg_eta U X eta - c)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\x. ns_peta (U:real^2->real^1) x eta`; `\x:real. (c:real)`; `real_interval[&0,X]`]
                  REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[REAL_INTEGRAL_CONST; ASSUME `&0 <= X`] THEN
    USE_THEN "AI" (fun th -> REWRITE_TAC[GSYM th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_SUB_RZERO] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < X ==> abs X = X`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `X * abs(ns_avg_eta (U:real^2->real^1) X eta - c) <= X * B` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

(* The late shear integral Ax (in lg form) is nonnegative.                    *)
let NS_T46P410CE_AX_NONNEG = prove
 (`!Lam X. &1 < &3 * Lam ==> &0 <= p410b_lg Lam (p410b_Ax Lam) X`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `Lam:real` NS_T46P410B_AX_PROPS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[p410b_lg] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
  ABBREV_TAC `y = log(X * Lam / &4)` THEN
  ASM_CASES_TAC `y <= log(&3 * Lam)` THENL [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. --(p410b_Ax Lam u)`; `\u. --(&2 / &5 * p410b_st(u - log(&3 * Lam)))`;
                 `log(&3 * Lam)`; `y:real`; `&0`] NS_T46P410B_DERIV_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN ASM_REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= a ==> --a <= &0`) THEN
      ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC]);;


(* ========================================================================= *)
(* Fragment f1: the construction near the late cutoff.  psi maps [0, inf)   *)
(* into [0, psi_max]; c1 = theta kappa / X and c2 = theta kappa (1-theta2)/X *)
(* with 0 <= theta kappa <= k0; the shear term vm vanishes for X >= 12 e;    *)
(* the logarithmic length of [4 e^t1 / Lam, 12 e].                          *)
(* ========================================================================= *)

let NS_T46P410CE_EA_GE = prove
 (`!t1 k0 Lam y.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\ t1 <= y
     ==> &1 - k0 <= p410b_ea t1 k0 Lam y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "MONO") (CONJUNCTS_THEN2 (LABEL_TAC "MID") (K ALL_TAC)))))) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `p410b_ea t1 k0 Lam t1` THEN CONJ_TAC THENL
   [USE_THEN "MID" (MP_TAC o SPEC `t1:real`) THEN
    REWRITE_TAC[REAL_LE_REFL; ASSUME `t1 <= log(&3 * Lam)`] THEN REAL_ARITH_TAC;
    USE_THEN "MONO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410CE_PSI_RANGE = prove
 (`!t1 k0 Lam x.
     &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\ &0 <= x
     ==> &0 <= p410b_psi t1 k0 Lam x /\
         p410b_psi t1 k0 Lam x <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p410b_psi t1 k0 Lam x /\ p410b_psi t1 k0 Lam x <= x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&4 / Lam <= x` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam` THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(&0)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_0; REAL_LE_REFL]; REWRITE_TAC[REAL_EXP_MONO_LE]] THEN
  SUBGOAL_THEN `&0 <= k0 * (log(&3 * Lam) + &1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_T46P410CE_LOG_GAP = prove
 (`!Lam t1. &0 < Lam
     ==> log(&12 * exp(&1)) - log(&4 / Lam * exp t1) = log(&3 * Lam) + &1 - t1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&12) = log(&3) + log(&4)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&3`; `&4`] LOG_MUL) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP; LOG_DIV;
               REAL_ARITH `&0 < &12 /\ &0 < &3 /\ &0 < &4`] THEN
  REAL_ARITH_TAC);;

let NS_T46P410CE_THK = prove
 (`!t1 k0 tau Lam x.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < x
     ==> ?th m. x * p410b_c1 t1 k0 tau Lam x = th /\ x * p410b_c2 t1 k0 tau Lam x = th * m /\
                &0 <= th /\ th <= k0 /\ &0 <= m /\ m <= &1 /\
                (log(&3 * Lam) + &1 <= log(x * Lam / &4) ==> th = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`] NS_T46P410B_C12_PROPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  SPEC_TAC(`log(x * Lam / &4)`, `y:real`) THEN X_GEN_TAC `y:real` THEN
  MAP_EVERY EXISTS_TAC [`p410b_st((y - t1) / tau) * (&1 - p410b_ea t1 k0 Lam y)`;
                        `&1 - p410b_st(y - log Lam)`] THEN
  SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_MUL_ASSOC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `(y - t1) / tau` NS_T46P410B_ST_BOUNDS) THEN
  MP_TAC(SPEC `y - log Lam` NS_T46P410B_ST_BOUNDS) THEN
  SUBGOAL_THEN `&0 <= p410b_ea t1 k0 Lam y /\ p410b_ea t1 k0 Lam y <= &1` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ASM_CASES_TAC `y <= t1` THENL
     [SUBGOAL_THEN `p410b_st((y - t1) / tau) = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC NS_T46P410B_ST_0 THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LZERO] THEN
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `y:real`] NS_T46P410CE_EA_GE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a * b <= &1 * k ==> a * b <= k`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC]);;

let NS_T46P410CE_VM_ZERO2 = prove
 (`!t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) w.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &12 * exp(&1) <= w$1
     ==> p410b_vm t1 k0 tau Lam K Zs Fn Un w = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam /\ &0 < (w:real^2)$1` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `(w:real^2)$1`] NS_T46P410CE_THK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `log(&3 * Lam) + &1 <= log((w:real^2)$1 * Lam / &4)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(exp(log(&3 * Lam) + &1))` THEN CONJ_TAC THENL
     [REWRITE_TAC[LOG_EXP; REAL_LE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG; REAL_ARITH `&1 < &3 * Lam ==> &0 < &3 * Lam`] THEN
    SUBGOAL_THEN `(&3 * Lam) * exp(&1) = (&12 * exp(&1)) * (Lam / &4)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `th = &0` SUBST_ALL_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_c1 t1 k0 tau Lam ((w:real^2)$1) = &0 /\
                p410b_c2 t1 k0 tau Lam ((w:real^2)$1) = &0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(REAL_FIELD `!x c. &0 < x /\ x * c = &0 ==> c = &0`) THEN
    EXISTS_TAC `(w:real^2)$1` THEN ASM_REWRITE_TAC[REAL_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[p410b_vm] THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0; REAL_ADD_LID; LIFT_NUM]);;


(* ========================================================================= *)
(* Fragment f2: the shear term vm.  Its eta-derivative, the pointwise bounds *)
(* |X vm| <= k0 M1 and |X vm_eta| <= k0 M2 (with M1 = dU + 12 K Z Fmax^2,   *)
(* M2 = dU + 2 K Z (D1 Fmax + 6 Fmax^2 (1 + Lam/sg + Q))), and the integrals *)
(* |int_0^X vm| <= k0 M1 (log(3 Lam) + 1), |int_0^X vm_eta| <= k0 M2 (...).  *)
(* ========================================================================= *)

let NS_T46P410CE_VM_PETA = prove
 (`!t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b x eta.
     &0 < t1 /\ &0 < tau /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam) /\
     &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
     smooth_map_on (p410b_H e) (\w:real^2. lift(Zs(w$2))) /\
     vector[x;eta]:real^2 IN p410b_H e
     ==> ns_peta (p410b_vm t1 k0 tau Lam K Zs Fn Un) x eta =
         --(p410b_c1 t1 k0 tau Lam x * p410b_psi t1 k0 Lam x *
            drop(iterated_partial [2;1] Un (vector[p410b_psi t1 k0 Lam x; eta]))) +
         &2 * K * p410b_c2 t1 k0 tau Lam x * p410b_psi t1 k0 Lam x *
         (drop(iterated_partial [2;1] Fn (vector[p410b_psi t1 k0 Lam x; eta])) *
          ns_pv Fn (p410b_psi t1 k0 Lam x) eta * Zs eta +
          ns_pX Fn (p410b_psi t1 k0 Lam x) eta * ns_peta Fn (p410b_psi t1 k0 Lam x) eta * Zs eta +
          ns_pX Fn (p410b_psi t1 k0 Lam x) eta * ns_pv Fn (p410b_psi t1 k0 Lam x) eta *
          real_derivative Zs eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vector[p410b_psi t1 k0 Lam x;eta]:real^2 IN ns_bp_box (--e) b (&1 + e)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`] NS_T46P410B_PSI_IN_BOX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
    ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  ABBREV_TAC `s = p410b_psi t1 k0 Lam x` THEN
  MP_TAC(ISPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                 `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
                NS_T46P410B_CONS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410B_PETA_BY_LINE THEN EXISTS_TAC `p410b_H e` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\e'. ns_pv (partial_derivative 1 (Un:real^2->real^1)) s e'`;
                 `\e'. ns_pv (partial_derivative 1 (Fn:real^2->real^1)) s e'`;
                 `\e'. ns_pv (Fn:real^2->real^1) s e'`; `Zs:real->real`;
                 `ns_peta (partial_derivative 1 (Un:real^2->real^1)) s eta`;
                 `ns_peta (partial_derivative 1 (Fn:real^2->real^1)) s eta`;
                 `ns_peta (Fn:real^2->real^1) s eta`; `real_derivative Zs eta`;
                 `p410b_c1 t1 k0 tau Lam x * s`; `&2 * K * p410b_c2 t1 k0 tau Lam x * s`;
                 `eta:real`] NS_T46P410CE_DERIV4) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `ns_bp_box (--e) b (&1 + e)` THEN
      ASM_SIMP_TAC[NS_T46P410_BOX_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `ns_bp_box (--e) b (&1 + e)` THEN
      ASM_SIMP_TAC[NS_T46P410_BOX_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `ns_bp_box (--e) b (&1 + e)` THEN
      ASM_SIMP_TAC[NS_T46P410_BOX_OPEN];
      MP_TAC(ISPECL [`p410b_H e`; `\w:real^2. lift(Zs(w$2))`; `x:real`; `eta:real`]
                    NSMF_PV_DERIV_ETA) THEN
      ASM_REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN REWRITE_TAC[ETA_AX] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP HAS_REAL_DERIVATIVE_DERIVATIVE th] THEN
                           ACCEPT_TAC th)];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `e':real` THEN
    REWRITE_TAC[p410b_vm; ns_pv; VECTOR_2; LIFT_DROP] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    REWRITE_TAC[ns_peta; ns_pX; ns_pv; iterated_partial] THEN CONV_TAC REAL_RING]);;

let NS_T46P410CE_ABS_MUL3 = prove
 (`!a b c A B C. abs a <= A /\ abs b <= B /\ abs c <= C ==> abs(a * b * c) <= A * B * C`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LE_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* The pure algebra of the two pointwise bounds.                              *)
let NS_T46P410CE_VM_ALG = prove
 (`!th m K Z k0 dU D1 Fmax Fv PF RF UX UXE FXE zs dzs SG Q.
     &0 <= th /\ th <= k0 /\ &0 <= m /\ m <= &1 /\ &0 <= K /\
     abs UX <= dU /\ abs UXE <= dU /\ abs FXE <= D1 /\ abs Fv <= Fmax /\
     abs PF <= &6 * Fmax pow 2 /\ abs RF <= SG + Q /\ abs zs <= Z /\ abs dzs <= Z
     ==> abs(--(th * UX) + (&2 * K) * (th * m) * (PF * zs)) <=
           k0 * (dU + &12 * K * Z * Fmax pow 2) /\
         abs(--(th * UXE) + (&2 * K) * (th * m) * (FXE * Fv * zs + PF * RF * zs + PF * dzs)) <=
           k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(&2 * K) <= &2 * K /\ abs(th * m) <= k0 /\ abs th <= k0` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ABS_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH `a * b <= k * &1 ==> a * b <= k`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(th * UX) <= k0 * dU /\ abs(th * UXE) <= k0 * dU` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `k0 * dU + (&2 * K) * k0 * ((&6 * Fmax pow 2) * Z)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `!a b A B. abs a <= A /\ abs b <= B ==> abs(--a + b) <= A + B`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410CE_ABS_MUL3 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `k0 * dU + (&2 * K) * k0 *
              (D1 * Fmax * Z + (&6 * Fmax pow 2) * (SG + Q) * Z + (&6 * Fmax pow 2) * Z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `!a b A B. abs a <= A /\ abs b <= B ==> abs(--a + b) <= A + B`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410CE_ABS_MUL3 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `!a b c A B C. abs a <= A /\ abs b <= B /\ abs c <= C
                                           ==> abs(a + b + c) <= A + B + C`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410CE_ABS_MUL3 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410CE_ABS_MUL3 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410B_ABS_MUL_LE THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]);;

(* Signs of the constants of p410b_nh.                                       *)
let NS_T46P410CE_CONSTS = prove
 (`!h j0 sg Lam (Fn:real^2->real^1) (Un:real^2->real^1) b0 dU Q Fmax D1 (Zs:real->real) Z.
     &0 <= b0 /\ p410b_nh h j0 sg Lam Fn Un b0 dU Q Fmax D1 /\
     (!eta. abs eta <= &1 ==> abs(Zs eta) <= Z /\ abs(real_derivative Zs eta) <= Z)
     ==> &0 <= dU /\ &0 <= Q /\ &0 < Fmax /\ &0 <= D1 /\ &0 <= Z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410b_nh] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `&0`]) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_0; REAL_POS] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS; REAL_LTE_TRANS]);;

let NS_T46P410CE_A_LE_C = prove
 (`!Lam t1. &1 < &3 * Lam /\ t1 <= log(&3 * Lam)
            ==> &0 < &4 / Lam * exp t1 /\ &4 / Lam * exp t1 <= &12 * exp(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp t1 <= &3 * Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(log(&3 * Lam))` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_EXP_MONO_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&12` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&4 / Lam * exp t1 <= &4 / Lam * (&3 * Lam)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&4 / Lam * (&3 * Lam) = &12` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; REWRITE_TAC[]]];
    MP_TAC(SPEC `&1` REAL_EXP_LE_X) THEN REAL_ARITH_TAC]);;

(* Pointwise bounds |x vm| <= k0 M1 and |x vm_eta| <= k0 M2 for x > 0.        *)
let NS_T46P410CE_VM_PT = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax D1 Z x eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 <= K /\ &0 < sg /\
     p410b_nh h j0 sg Lam Fn Un (&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))) dU Q Fmax D1 /\
     (!eta. abs eta <= &1 ==> abs(Zs eta) <= Z /\ abs(real_derivative Zs eta) <= Z) /\
     &0 < x /\ abs eta <= &1
     ==> abs(x * ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) x eta) <=
           k0 * (dU + &12 * K * Z * Fmax pow 2) /\
         abs(x * ns_peta (p410b_vm t1 k0 tau Lam K Zs Fn Un) x eta) <=
           k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set])
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "NH")
    (CONJUNCTS_THEN2 (LABEL_TAC "ZB") (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vector[x;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < x`; `abs eta <= &1`; `&0 < e`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `x:real`] NS_T46P410CE_PSI_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                 `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`; `x:real`; `eta:real`]
                NS_T46P410CE_VM_PETA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "VP")] THEN
  ABBREV_TAC `s = p410b_psi t1 k0 Lam x` THEN
  USE_THEN "NH" (MP_TAC o SPECL [`s:real`; `eta:real`] o REWRITE_RULE[p410b_nh]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `x:real`] NS_T46P410CE_THK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&0 < h`; `h < &1 / &100`] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  USE_THEN "ZB" (MP_TAC o SPEC `eta:real`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abs(ns_pv (Fn:real^2->real^1) s eta) <= Fmax` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < ns_pv (Fn:real^2->real^1) s eta`; `ns_pv (Fn:real^2->real^1) s eta <= Fmax`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(s * ns_pX (Fn:real^2->real^1) s eta * ns_pv Fn s eta) <= &6 * Fmax pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `s * ns_pX (Fn:real^2->real^1) s eta * ns_pv Fn s eta =
                  --(ns_profa Fn s eta * ns_pv Fn s eta pow 2) / &2` SUBST1_TAC THENL
     [REWRITE_TAC[ns_profa] THEN UNDISCH_TAC `&0 < ns_pv (Fn:real^2->real^1) s eta` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= ns_profa (Fn:real^2->real^1) s eta * ns_pv Fn s eta pow 2 /\
                  ns_profa Fn s eta * ns_pv Fn s eta pow 2 <= &12 * Fmax pow 2` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN CONJ_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [`ns_profa (Fn:real^2->real^1) s eta <= &11 * p410_chi h j0 sg eta + &1 / &100`;
            `p410_chi h j0 sg eta < &1`] THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(Lam * p410_zeta h j0 sg eta) <= Lam / sg` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Lam * (&1 / sg)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[real_div; REAL_MUL_LID; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_peta (Fn:real^2->real^1) s eta / ns_pv Fn s eta) <= Lam / sg + Q`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`abs(Lam * p410_zeta h j0 sg eta) <= Lam / sg`;
      `abs(ns_peta (Fn:real^2->real^1) s eta / ns_pv Fn s eta - Lam * p410_zeta h j0 sg eta) <= Q`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x * ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) x eta =
    --((x * p410b_c1 t1 k0 tau Lam x) * (s * ns_pX Un s eta)) +
    (&2 * K) * (x * p410b_c2 t1 k0 tau Lam x) *
    ((s * ns_pX Fn s eta * ns_pv Fn s eta) * Zs eta)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pv; ns_pX; p410b_vm; VECTOR_2; LIFT_DROP] THEN
    REWRITE_TAC[ASSUME `p410b_psi t1 k0 Lam x = s`] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x * ns_peta (p410b_vm t1 k0 tau Lam K Zs Fn Un) x eta =
    --((x * p410b_c1 t1 k0 tau Lam x) * (s * drop(iterated_partial [2;1] Un (vector[s; eta])))) +
    (&2 * K) * (x * p410b_c2 t1 k0 tau Lam x) *
    ((s * drop(iterated_partial [2;1] Fn (vector[s; eta]))) * ns_pv Fn s eta * Zs eta +
     (s * ns_pX Fn s eta * ns_pv Fn s eta) * (ns_peta Fn s eta / ns_pv Fn s eta) * Zs eta +
     (s * ns_pX Fn s eta * ns_pv Fn s eta) * real_derivative Zs eta)` SUBST1_TAC THENL
   [USE_THEN "VP" SUBST1_TAC THEN UNDISCH_TAC `&0 < ns_pv (Fn:real^2->real^1) s eta` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410CE_VM_ALG THEN ASM_REWRITE_TAC[]);;


(* ========================================================================= *)
(* Fragment f3: the integrals of vm and vm_eta, and the clauses of p410b_ce  *)
(* at a point: F (positivity, Fmax, eta-slope), U (value, eta-slope, X U_X)  *)
(* and the pressure (value, eta-slope, X Pi_X).                              *)
(* ========================================================================= *)

let NS_T46P410CE_ZETA_BD = prove
 (`!h j0 sg Lam eta. &0 < sg /\ &0 < Lam /\ &0 <= h /\ h < &1 / &2 /\ abs eta <= &1
                     ==> abs(Lam * p410_zeta h j0 sg eta) <= Lam / sg`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410B_CHI_ZETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Lam * (&1 / sg)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REWRITE_TAC[real_div; REAL_MUL_LID; REAL_LE_REFL]]);;

let NS_T46P410CE_M_NN = prove
 (`!k0 dU K Z D1 Fmax SG Q.
     &0 <= k0 /\ &0 <= dU /\ &0 <= K /\ &0 <= Z /\ &0 <= D1 /\ &0 <= Fmax /\ &0 <= SG /\ &0 <= Q
     ==> &0 <= k0 * (dU + &12 * K * Z * Fmax pow 2) /\
         &0 <= k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410CE_VM_INT = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax D1 Z X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 <= K /\ &0 < sg /\
     p410b_nh h j0 sg Lam Fn Un (&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))) dU Q Fmax D1 /\
     (!eta. abs eta <= &1 ==> abs(Zs eta) <= Z /\ abs(real_derivative Zs eta) <= Z) /\
     &0 <= X /\ abs eta <= &1
     ==> abs(real_integral (real_interval[&0,X])
               (\x. ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) x eta)) <=
           k0 * (dU + &12 * K * Z * Fmax pow 2) * (log(&3 * Lam) + &1) /\
         abs(real_integral (real_interval[&0,X])
               (\x. ns_peta (p410b_vm t1 k0 tau Lam K Zs Fn Un) x eta)) <=
           k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q))) *
           (log(&3 * Lam) + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[p410b_set] (ASSUME `p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))`;
                 `dU:real`; `Q:real`; `Fmax:real`; `D1:real`; `Zs:real->real`; `Z:real`]
                NS_T46P410CE_CONSTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_EXP_POS_LE; REAL_POS];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                 `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
                NS_T46P410B_CONS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= x ==> vector[x;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= x`; `abs eta <= &1`; `&0 < e`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Lam:real`; `t1:real`] NS_T46P410CE_A_LE_C) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x e'. x <= &4 / Lam * exp t1 \/ &12 * exp(&1) <= x
                       ==> ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) x e' = &0`
  (LABEL_TAC "Z0") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THENL
     [MP_TAC(ISPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                     `Fn:real^2->real^1`; `Un:real^2->real^1`; `vector[x;e']:real^2`]
                    NS_T46P410B_VM_ZERO);
      MP_TAC(ISPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                     `Fn:real^2->real^1`; `Un:real^2->real^1`; `vector[x;e']:real^2`]
                    NS_T46P410CE_VM_ZERO2)] THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN SIMP_TAC[DROP_VEC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= x /\ (x <= &4 / Lam * exp t1 \/ &12 * exp(&1) <= x)
                    ==> ns_peta (p410b_vm t1 k0 tau Lam K Zs Fn Un) x eta = &0`
  (LABEL_TAC "Z1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410B_PETA_BY_LINE THEN
    EXISTS_TAC `p410b_H e` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `(\e'. ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) x e') = (\e'. &0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `e':real` THEN USE_THEN "Z0" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `(\e'. ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) x e') = (\e'. &0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `e':real` THEN USE_THEN "Z0" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= k0 * (dU + &12 * K * Z * Fmax pow 2) /\
                &0 <= k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410CE_M_NN THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&12 * exp(&1)) - log(&4 / Lam * exp t1) <= log(&3 * Lam) + &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410CE_LOG_GAP] THEN UNDISCH_TAC `&0 < t1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(k0 * (dU + &12 * K * Z * Fmax pow 2)) *
                (log(&12 * exp(&1)) - log(&4 / Lam * exp t1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410CE_LOG_INT THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NSMF_PV_CONT THEN EXISTS_TAC `p410b_H e` THEN
        ASM_SIMP_TAC[IN_REAL_INTERVAL];
        REPEAT STRIP_TAC THEN USE_THEN "Z0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "Z0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                       `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                       `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                       `D1:real`; `Z:real`; `x:real`; `eta:real`] NS_T46P410CE_VM_PT) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MAP_EVERY UNDISCH_TAC [`&0 < &4 / Lam * exp t1`; `&4 / Lam * exp t1 <= x`] THEN
          REAL_ARITH_TAC;
          SIMP_TAC[]]];
      MP_TAC(MATCH_MP REAL_LE_LMUL (CONJ
        (ASSUME `&0 <= k0 * (dU + &12 * K * Z * Fmax pow 2)`)
        (ASSUME `log(&12 * exp(&1)) - log(&4 / Lam * exp t1) <= log(&3 * Lam) + &1`))) THEN
      REWRITE_TAC[REAL_MUL_ASSOC]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q)))) *
                (log(&12 * exp(&1)) - log(&4 / Lam * exp t1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410CE_LOG_INT THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NSMF_PETA_CONT THEN EXISTS_TAC `p410b_H e` THEN
        ASM_SIMP_TAC[IN_REAL_INTERVAL];
        REPEAT STRIP_TAC THEN USE_THEN "Z1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "Z1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC [`&0 < &4 / Lam * exp t1`; `&4 / Lam * exp t1 <= &12 * exp(&1)`;
                               `&12 * exp(&1) <= x`] THEN REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                       `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                       `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                       `D1:real`; `Z:real`; `x:real`; `eta:real`] NS_T46P410CE_VM_PT) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MAP_EVERY UNDISCH_TAC [`&0 < &4 / Lam * exp t1`; `&4 / Lam * exp t1 <= x`] THEN
          REAL_ARITH_TAC;
          SIMP_TAC[]]];
      MP_TAC(MATCH_MP REAL_LE_LMUL (CONJ
        (ASSUME `&0 <= k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q)))`)
        (ASSUME `log(&12 * exp(&1)) - log(&4 / Lam * exp t1) <= log(&3 * Lam) + &1`))) THEN
      REWRITE_TAC[REAL_MUL_ASSOC]]]);;

(* The F clauses: 0 < F <= Fmax and the eta-slope, at X >= 0.                 *)
let NS_T46P410CE_F_CL = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax D1 X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     p410b_nh h j0 sg Lam Fn Un (&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))) dU Q Fmax D1 /\
     &0 <= X /\ abs eta <= &1
     ==> &0 < ns_pv (p410b_cF t1 k0 Lam Fn) X eta /\ ns_pv (p410b_cF t1 k0 Lam Fn) X eta <= Fmax /\
         abs(ns_peta (p410b_cF t1 k0 Lam Fn) X eta / ns_pv (p410b_cF t1 k0 Lam Fn) X eta -
             Lam * p410_zeta h j0 sg eta) <= Q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[p410b_set])
    (CONJUNCTS_THEN2 (LABEL_TAC "NH") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `Fn:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_CF_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[X;eta]:real^2`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= X`; `abs eta <= &1`; `&0 < e`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pv; ns_peta] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `X:real`] NS_T46P410CE_PSI_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "NH" (MP_TAC o SPECL [`p410b_psi t1 k0 Lam X`; `eta:real`] o REWRITE_RULE[p410b_nh]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ns_pv; ns_peta] THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`Lam:real`; `X:real`] NS_T46P410CE_AX_NONNEG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `p410b_lg Lam (p410b_Ax Lam) X` NS_T46P410B_EXP_NEG_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `drop((Fn:real^2->real^1)(vector[p410b_psi t1 k0 Lam X; eta])) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[REAL_MUL_RID]];
    SUBGOAL_THEN `!a b E. &0 < E ==> (a * E) / (b * E) = a / b` (fun th -> ASM_SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC `&0 < E` THEN CONV_TAC REAL_FIELD]);;

(* The U clauses at X >= 0: value, eta-slope and X U_X.                       *)
let NS_T46P410CE_U_CL = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax D1 Z X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 <= K /\ &0 < sg /\
     p410b_nh h j0 sg Lam Fn Un (&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))) dU Q Fmax D1 /\
     (!eta. abs eta <= &1 ==> abs(Zs eta) <= Z /\ abs(real_derivative Zs eta) <= Z) /\
     &0 <= X /\ abs eta <= &1
     ==> abs(ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta - p410_Us j0 eta) <=
           dU + k0 * (dU + &12 * K * Z * Fmax pow 2) * (log(&3 * Lam) + &1) /\
         abs(ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta - &4) <=
           dU + k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q))) *
                (log(&3 * Lam) + &1) /\
         abs(X * ns_pX (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta) <=
           dU + k0 * (dU + &12 * K * Z * Fmax pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[p410b_set] (ASSUME `p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))`;
                 `dU:real`; `Q:real`; `Fmax:real`; `D1:real`; `Zs:real->real`; `Z:real`]
                NS_T46P410CE_CONSTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_EXP_POS_LE; REAL_POS];
    STRIP_TAC] THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= X`; `abs eta <= &1`; `&0 < e`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                 `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
                NS_T46P410B_CONS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46P410B_H_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`;
                 `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] NS_T46P410B_CU_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[X;eta]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p410b_H e`; `p410b_vm t1 k0 tau Lam K Zs Fn Un`; `X:real`; `eta:real`]
                NS_T46P410B_AVG_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                 `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                 `D1:real`; `Z:real`; `X:real`; `eta:real`] NS_T46P410CE_VM_INT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `X:real`] NS_T46P410CE_PSI_RANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`p410b_psi t1 k0 Lam X`; `eta:real`]
    (REWRITE_RULE[p410b_nh]
      (ASSUME `p410b_nh h j0 sg Lam Fn Un (&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)))
                        dU Q Fmax D1`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta =
    ns_pv Un (p410b_psi t1 k0 Lam X) eta + X * ns_avg (p410b_vm t1 k0 tau Lam K Zs Fn Un) X eta /\
    ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta =
    ns_peta Un (p410b_psi t1 k0 Lam X) eta +
    X * ns_avg_eta (p410b_vm t1 k0 tau Lam K Zs Fn Un) X eta /\
    ns_pX (p410b_cU t1 k0 tau Lam K Zs Fn Un) X eta =
    p410b_psid t1 k0 Lam X * ns_pX Un (p410b_psi t1 k0 Lam X) eta +
    ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) X eta` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_pv; ns_peta; ns_pX] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `!u I c A B. abs(u - c) <= A /\ abs I <= B ==> abs((u + I) - c) <= A + B`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_ARITH `!u I c A B. abs(u - c) <= A /\ abs I <= B ==> abs((u + I) - c) <= A + B`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X * (p410b_psid t1 k0 Lam X * ns_pX (Un:real^2->real^1) (p410b_psi t1 k0 Lam X) eta +
         ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) X eta) =
    (&1 - p410b_lg Lam (p410b_ea t1 k0 Lam) X) *
    (p410b_psi t1 k0 Lam X * ns_pX Un (p410b_psi t1 k0 Lam X) eta) +
    X * ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) X eta` SUBST1_TAC THENL
   [MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `X:real` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) X /\
                p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p410b_lg] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(X * ns_pv (p410b_vm t1 k0 tau Lam K Zs Fn Un) X eta) <=
                k0 * (dU + &12 * K * Z * Fmax pow 2)` ASSUME_TAC THENL
   [ASM_CASES_TAC `X = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ABS_0] THEN
      MP_TAC(SPECL [`k0:real`; `dU:real`; `K:real`; `Z:real`; `D1:real`; `Fmax:real`;
                    `Lam / sg`; `Q:real`] NS_T46P410CE_M_NN) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV]; SIMP_TAC[]];
      MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                     `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                     `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                     `D1:real`; `Z:real`; `X:real`; `eta:real`] NS_T46P410CE_VM_PT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&0 <= X`; `~(X = &0)`] THEN REAL_ARITH_TAC;
        SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `!a b A B. abs a <= A /\ abs b <= B ==> abs(a + b) <= A + B`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * dU` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 <= p410b_lg Lam (p410b_ea t1 k0 Lam) X`;
                             `p410b_lg Lam (p410b_ea t1 k0 Lam) X <= &1`] THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[GSYM REAL_ABS_MUL; REAL_ABS_POS]];
    REAL_ARITH_TAC]);;

(* The pressure clauses at 0 <= X <= 110.                                     *)
let NS_T46P410CE_P_CL = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax D1 X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < sg /\
     p410b_nh h j0 sg Lam Fn Un (&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))) dU Q Fmax D1 /\
     &0 <= X /\ X <= &110 /\ abs eta <= &1
     ==> abs(ns_pv (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta - Pi0 eta) <=
           &110 * Fmax pow 2 /\
         abs(ns_peta (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta - real_derivative Pi0 eta) <=
           &220 * Fmax pow 2 * (Lam / sg + Q) /\
         abs(X * ns_pX (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta) <= &110 * Fmax pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[p410b_set] (ASSUME `p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `&0`;
                 `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
                NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 <= x ==> vector[x;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= x`; `abs eta <= &1`; `&0 < e`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `eta:real`] NS_T46P410CE_ZETA_BD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&0 < h`; `h < &1 / &100`] THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= x ==> &0 < ns_pv (p410b_cF t1 k0 Lam Fn) x eta /\
                    ns_pv (p410b_cF t1 k0 Lam Fn) x eta <= Fmax /\
                    abs(ns_peta (p410b_cF t1 k0 Lam Fn) x eta / ns_pv (p410b_cF t1 k0 Lam Fn) x eta -
                        Lam * p410_zeta h j0 sg eta) <= Q` (LABEL_TAC "FC") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                   `tau:real`; `Lam:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                   `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `D1:real`; `x:real`;
                   `eta:real`] NS_T46P410CE_F_CL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "FC" (MP_TAC o SPEC `X:real`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= Q` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(ns_peta (p410b_cF t1 k0 Lam Fn) X eta / ns_pv (p410b_cF t1 k0 Lam Fn) X eta -
                    Lam * p410_zeta h j0 sg eta)` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ns_pv (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) X eta =
                  Pi0 eta + X * ns_avg (p410_sq (p410b_cF t1 k0 Lam Fn)) X eta` SUBST1_TAC THENL
     [REWRITE_TAC[ns_pv; p410_press; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
    SUBGOAL_THEN `abs(ns_avg (p410_sq (p410b_cF t1 k0 Lam Fn)) X eta - &0) <= Fmax pow 2` MP_TAC THENL
     [MATCH_MP_TAC NS_T46P410CE_AVG_BD THEN EXISTS_TAC `p410b_H e` THEN
      ASM_SIMP_TAC[NS_T46P410_SQ_SMOOTH] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_pv (p410_sq (p410b_cF t1 k0 Lam Fn)) x eta =
                    ns_pv (p410b_cF t1 k0 Lam Fn) x eta pow 2` SUBST1_TAC THENL
       [REWRITE_TAC[ns_pv; p410_sq; LIFT_DROP]; ALL_TAC] THEN
      USE_THEN "FC" (MP_TAC o SPEC `x:real`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[REAL_SUB_RZERO; REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      MAP_EVERY UNDISCH_TAC [`&0 < ns_pv (p410b_cF t1 k0 Lam Fn) x eta`;
                             `ns_pv (p410b_cF t1 k0 Lam Fn) x eta <= Fmax`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `!p a c. abs a <= c ==> abs((p + a) - p) <= c`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= X`; `X <= &110`] THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`Pi0:real->real`; `p410b_cF t1 k0 Lam Fn`; `p410b_H e`; `X:real`; `eta:real`]
                  NS_T46P410B_PRESS_PETA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `abs(real_integral (real_interval[&0,X])
        (\s. &2 * ns_pv (p410b_cF t1 k0 Lam Fn) s eta * ns_peta (p410b_cF t1 k0 Lam Fn) s eta))
      <= (&2 * Fmax pow 2 * (Lam / sg + Q)) * (X - &0)` MP_TAC THENL
     [MATCH_MP_TAC NS_T46P410B_INT_SPLIT_BOUND0 THEN REWRITE_TAC[REAL_LE_REFL] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
        CONJ_TAC THENL [MATCH_MP_TAC NSMF_PV_CONT; MATCH_MP_TAC NSMF_PETA_CONT] THEN
        EXISTS_TAC `p410b_H e` THEN ASM_SIMP_TAC[IN_REAL_INTERVAL];
        REPEAT STRIP_TAC THEN MAP_EVERY UNDISCH_TAC [`&0 < t`; `t <= &0`] THEN REAL_ARITH_TAC;
        X_GEN_TAC `t:real` THEN STRIP_TAC THEN
        USE_THEN "FC" (MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        SUBGOAL_THEN
         `&2 * ns_pv (p410b_cF t1 k0 Lam Fn) t eta * ns_peta (p410b_cF t1 k0 Lam Fn) t eta =
          &2 * ns_pv (p410b_cF t1 k0 Lam Fn) t eta pow 2 *
          (ns_peta (p410b_cF t1 k0 Lam Fn) t eta / ns_pv (p410b_cF t1 k0 Lam Fn) t eta)`
        SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < ns_pv (p410b_cF t1 k0 Lam Fn) t eta` THEN CONV_TAC REAL_FIELD;
          ALL_TAC] THEN
        MATCH_MP_TAC NS_T46P410CE_ABS_MUL3 THEN REPEAT CONJ_TAC THENL
         [REAL_ARITH_TAC;
          REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
          MAP_EVERY UNDISCH_TAC [`&0 < ns_pv (p410b_cF t1 k0 Lam Fn) t eta`;
                                 `ns_pv (p410b_cF t1 k0 Lam Fn) t eta <= Fmax`] THEN
          REAL_ARITH_TAC;
          MAP_EVERY UNDISCH_TAC
           [`abs(Lam * p410_zeta h j0 sg eta) <= Lam / sg`;
            `abs(ns_peta (p410b_cF t1 k0 Lam Fn) t eta / ns_pv (p410b_cF t1 k0 Lam Fn) t eta -
                 Lam * p410_zeta h j0 sg eta) <= Q`] THEN
          REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&2 * Fmax pow 2 * (Lam / sg + Q)) * (X - &0) <=
                  &220 * Fmax pow 2 * (Lam / sg + Q)` MP_TAC THENL
     [SUBGOAL_THEN `&220 * Fmax pow 2 * (Lam / sg + Q) = (&2 * Fmax pow 2 * (Lam / sg + Q)) * &110`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN
        MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
          ASM_REWRITE_TAC[]];
        MAP_EVERY UNDISCH_TAC [`X <= &110`] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL [`Pi0:real->real`; `p410b_cF t1 k0 Lam Fn`; `p410b_H e`] NS_T46P410B_PRESS_PX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[X;eta]:real^2` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 <= X`; `X <= &110`] THEN REAL_ARITH_TAC;
      CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN
      MAP_EVERY UNDISCH_TAC [`&0 < ns_pv (p410b_cF t1 k0 Lam Fn) X eta`;
                             `ns_pv (p410b_cF t1 k0 Lam Fn) X eta <= Fmax`] THEN
      REAL_ARITH_TAC]]);;


(* ========================================================================= *)
(* Fragment f4: comparison of the constants and the assembly of              *)
(* NS_T46P410B_CE.                                                           *)
(* ========================================================================= *)

let NS_T46P410CE_CMP = prove
 (`!k0 L dU K Z D1 Fmax SG Q.
     &0 <= k0 /\ &0 <= L /\ &0 <= dU /\ &0 <= K /\ &0 <= Z /\ &0 <= D1 /\ &0 <= Fmax /\
     &0 <= SG /\ &0 <= Q
     ==> dU + k0 * (dU + &12 * K * Z * Fmax pow 2) * (L + &1) <=
           dU + k0 * (L + &2) * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q))) +
           &220 * Fmax pow 2 * (&1 + SG + Q) /\
         dU + k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q))) * (L + &1) <=
           dU + k0 * (L + &2) * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q))) +
           &220 * Fmax pow 2 * (&1 + SG + Q) /\
         dU + k0 * (dU + &12 * K * Z * Fmax pow 2) <=
           dU + k0 * (L + &2) * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q))) +
           &220 * Fmax pow 2 * (&1 + SG + Q) /\
         &110 * Fmax pow 2 <=
           dU + k0 * (L + &2) * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q))) +
           &220 * Fmax pow 2 * (&1 + SG + Q) /\
         &220 * Fmax pow 2 * (SG + Q) <=
           dU + k0 * (L + &2) * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q))) +
           &220 * Fmax pow 2 * (&1 + SG + Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k0:real`; `dU:real`; `K:real`; `Z:real`; `D1:real`; `Fmax:real`; `SG:real`;
                `Q:real`] NS_T46P410CE_M_NN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= dU + &12 * K * Z * Fmax pow 2 /\
                dU + &12 * K * Z * Fmax pow 2 <=
                dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
      MATCH_MP_TAC(REAL_ARITH `!a b d. a <= b ==> d + a <= d + b`) THEN
      SUBGOAL_THEN `&12 * K * Z * Fmax pow 2 = (&2 * K * Z) * (&6 * Fmax pow 2)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q)) =
                    (&2 * K * Z) * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q))` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS];
        SUBGOAL_THEN `&0 <= D1 * Fmax /\ &0 <= Fmax pow 2 * (SG + Q)` MP_TAC THENL
         [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
          ASM_REAL_ARITH_TAC;
          REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Fmax pow 2 * (SG + Q)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `Fmax:real` REAL_LE_POW_2) THEN DISCH_TAC THEN
  ABBREV_TAC `M1 = dU + &12 * K * Z * Fmax pow 2` THEN
  ABBREV_TAC `M2 = dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + SG + Q))` THEN
  SUBGOAL_THEN `k0 * M1 * (L + &1) <= k0 * (L + &2) * M2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `k0 * M1 <= k0 * M2 /\ &0 <= k0 * M2 * L` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410B_CE = prove
 (`!h (Pi0:real->real) j0 sg t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b dU Q Fmax D1 Z.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 < &1 /\ &0 <= K /\ &0 < sg /\
     p410b_nh h j0 sg Lam Fn Un (&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))) dU Q Fmax D1 /\
     (!eta. abs eta <= &1 ==> abs(Zs eta) <= Z /\ abs(real_derivative Zs eta) <= Z)
     ==> p410b_ce h Pi0 j0 sg Lam (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&110)
           (dU + k0 * (log(&3 * Lam) + &2) *
                 (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q))) +
            &220 * Fmax pow 2 * (&1 + Lam / sg + Q))
           Q Fmax`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[p410b_set] (ASSUME `p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))`;
                 `dU:real`; `Q:real`; `Fmax:real`; `D1:real`; `Zs:real->real`; `Z:real`]
                NS_T46P410CE_CONSTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_EXP_POS_LE; REAL_POS];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                 `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
                NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k0:real`; `log(&3 * Lam)`; `dU:real`; `K:real`; `Z:real`; `D1:real`;
                `Fmax:real`; `Lam / sg`; `Q:real`] NS_T46P410CE_CMP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < t1`; `t1 <= log(&3 * Lam)`] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  REWRITE_TAC[p410b_ce] THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[X;eta]:real^2 IN p410b_H e` ASSUME_TAC THENL
   [REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= X`; `abs eta <= &1`; `&0 < e`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                 `tau:real`; `Lam:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `D1:real`; `X:real`;
                 `eta:real`] NS_T46P410CE_F_CL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                 `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                 `D1:real`; `Z:real`; `X:real`; `eta:real`] NS_T46P410CE_U_CL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                 `tau:real`; `Lam:real`; `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`; `D1:real`; `X:real`;
                 `eta:real`] NS_T46P410CE_P_CL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `dU + k0 * (dU + &12 * K * Z * Fmax pow 2) * (log(&3 * Lam) + &1)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `dU + k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q))) *
                     (log(&3 * Lam) + &1)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `dU + k0 * (dU + &12 * K * Z * Fmax pow 2)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `dU + k0 * (dU + &12 * K * Z * Fmax pow 2) * (log(&3 * Lam) + &1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410CE_AVG_BD THEN EXISTS_TAC `p410b_H e` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                   `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                   `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                   `D1:real`; `Z:real`; `x:real`; `eta:real`] NS_T46P410CE_U_CL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `dU + k0 * (dU + &2 * K * Z * (D1 * Fmax + &6 * Fmax pow 2 * (&1 + Lam / sg + Q))) *
                     (log(&3 * Lam) + &1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410CE_AVGE_BD THEN EXISTS_TAC `p410b_H e` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `j0:real`; `sg:real`; `t1:real`; `k0:real`;
                   `tau:real`; `Lam:real`; `K:real`; `Zs:real->real`; `Fn:real^2->real^1`;
                   `Un:real^2->real^1`; `e:real`; `b:real`; `dU:real`; `Q:real`; `Fmax:real`;
                   `D1:real`; `Z:real`; `x:real`; `eta:real`] NS_T46P410CE_U_CL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&110 * Fmax pow 2` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&220 * Fmax pow 2 * (Lam / sg + Q)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&110 * Fmax pow 2` THEN ASM_REWRITE_TAC[]]);;

