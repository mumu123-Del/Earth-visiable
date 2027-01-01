(* ========================================================================= *)
(* Unit ns_pf_leadext (part of the Sections 6-9 layer).                     *)
(*                                                                           *)
(* The theorem NS_LEAD_EXT_PRESSURE: beyond X_b the leading pressure,        *)
(* normalized at radial infinity by (4.25), is minus the radial integral     *)
(* from r to infinity of K(rho,tau)^2 / rho, where K is the heat swirl       *)
(* rho^(-1-2h) Hext(tau / rho^2) with Hext(s) = 2^A c_oo H(4 s), A = 1/2 + h *)
(* (paper (3.5), (4.25), (4.29); Prop 9.9 Step 4).  Route: the substitution  *)
(* x = rho^2 / (2 q) in the integral of (4.25), with Fp^2 = E^2 / (2 x) and  *)
(* the heat exterior (4.29).                                                 *)
(*                                                                           *)
(* Fragment f0: the generic core, the substitution x = rho^2 / c on a        *)
(* half-line for a nonnegative integrand (from the 1D change of variables    *)
(* HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT of realanalysis.ml).      *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* The image of the half-line [a, oo) under rho |-> rho^2 / c.              *)
let NS_PF_LEADEXT_IMAGE_SQ = prove
 (`!c a. &0 < c /\ &0 <= a
         ==> IMAGE (\x:real^1. lift(drop x pow 2 / c)) (IMAGE lift {rho | a <= rho}) =
             IMAGE lift {x | a pow 2 / c <= x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF; LIFT_DROP] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:real^1` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `rho:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `rho pow 2 / c` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 <= c * x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `a pow 2 / c` THEN
        ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2; REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    EXISTS_TAC `sqrt(c * x)` THEN ASM_SIMP_TAC[SQRT_POW_2] THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_RSQRT THEN
      UNDISCH_TAC `a pow 2 / c <= x` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      REAL_ARITH_TAC]]);;

(* The substitution x = rho^2 / c on half-lines (generic core).            *)
let NS_PF_LEADEXT_SQ_SUBST = prove
 (`!(f:real->real) c a i.
     &0 < c /\ &0 <= a /\
     (!x. a pow 2 / c <= x ==> &0 <= f x) /\
     (f has_real_integral i) {x | a pow 2 / c <= x}
     ==> ((\rho. &2 * rho / c * f(rho pow 2 / c)) has_real_integral i)
         {rho | a <= rho}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(lift o (f:real->real) o drop) absolutely_integrable_on
      IMAGE lift {x | a pow 2 / c <= x} /\
    integral (IMAGE lift {x | a pow 2 / c <= x}) (lift o (f:real->real) o drop) =
      lift i`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_ON] THEN
      MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE THEN
      ASM_SIMP_TAC[IN_ELIM_THM] THEN
      ASM_MESON_TAC[HAS_REAL_INTEGRAL_INTEGRABLE];
      MATCH_MP_TAC INTEGRAL_UNIQUE THEN
      ASM_REWRITE_TAC[GSYM has_real_integral]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lift o (f:real->real) o drop`; `\x:real^1. lift(drop x pow 2 / c)`;
                 `\rho. &2 * rho / c`; `IMAGE lift {rho | a <= rho}`; `lift i`]
         HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT) THEN
  ASM_SIMP_TAC[NS_PF_LEADEXT_IMAGE_SQ] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
      REWRITE_TAC[GSYM REAL_CLOSED] THEN
      MP_TAC(SPEC `a:real` REAL_CLOSED_HALFSPACE_GE) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC)
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `v:real` STRIP_ASSUME_TAC) MP_TAC)) THEN
      ASM_REWRITE_TAC[LIFT_DROP; LIFT_EQ] THEN DISCH_TAC THEN
      MATCH_MP_TAC(SPEC `2` REAL_POW_EQ) THEN
      REPEAT CONJ_TAC THENL
       [ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `u pow 2 / c = v pow 2 / c` THEN
        UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD];
      REWRITE_TAC[o_DEF; LIFT_DROP] THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MP_TAC(REAL_DIFF_CONV
        `((\x. x pow 2 / c) has_real_derivative f) (atreal x)`) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[has_real_integral] THEN
  MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
  EXISTS_TAC `\x:real^1. abs(&2 * drop x / c) %
                         (lift o (f:real->real) o drop) (lift(drop x pow 2 / c))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; o_THM; LIFT_DROP] THEN
    X_GEN_TAC `rho:real` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN
    SUBGOAL_THEN `abs(&2 * rho / c) = &2 * rho / c` SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x = x`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ASM_MESON_TAC[HAS_INTEGRAL_INTEGRAL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]]);;

(* ========================================================================= *)
(* Fragment f1: the data of the theorem.  The clauses of Theorem 4.6 used   *)
(* (positivity, the normalization (4.25) and the heat exterior (4.29)), the *)
(* similarity form of the leading pressure, the identity tau = d(eta) q,    *)
(* and the pointwise identity of the integrands under x = rho^2 / (2 q).    *)
(* ========================================================================= *)

(* The clauses of ns_leading_profiles used here.                           *)
let NS_PF_LEADEXT_PROFILE_FACTS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1).
    ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
    ==> &0 < h /\ h < &1 / &2 /\ &0 < Xb /\
        (!X eta. &0 <= X /\ abs eta < &1
                 ==> (\x. ns_pv Fp x eta pow 2) real_integrable_on {x | X <= x} /\
                     ns_pv Pi X eta =
                     --(real_integral {x | X <= x} (\x. ns_pv Fp x eta pow 2))) /\
        (!X eta. Xb <= X /\ abs eta < &1
                 ==> ns_profE Fp X eta =
                     cinf * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The leading pressure in similarity variables (cf. NS_P42_CYL_COORDS of   *)
(* ns_prop42.ml, which is not loaded here).                                 *)
let NS_PF_LEADEXT_PRESSURE_SIM = prove
 (`!h (Pi:real^2->real^1) (z:real^(3,1)finite_sum).
     ns_lead_pressure h Pi z =
     lift(ns_qq h z rpow (--(&1 + &2 * h)) * ns_pv Pi (ns_XX h z) (ns_eta h z))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_w_q h (ns_cyl_map z) = ns_qq h z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_w_q; ns_qq; NS_CYL_MAP_COMPONENTS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_lead_pressure; ns_lead_pr; ns_w_prof; ns_pv; ns_w_X; ns_w_eta;
                  ns_XX; ns_eta; ns_rr2; NS_CYL_MAP_COMPONENTS]);;

(* tau = d(eta) q, with d(eta) = 1 - eta^2.                                  *)
let NS_PF_LEADEXT_DD_QQ = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> ns_dd (ns_eta h z) * ns_qq h z = &1 - drop(sndcart z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_dd] THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_SQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns_qq h z`; `&2 * h`] NS_SIM_RPOW_SUC) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_qq h z - fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h) =
               &1 - drop(sndcart z)` THEN
  CONV_TAC REAL_RING);;

(* A field identity behind the pointwise identity (atoms S = sqrt(2x),      *)
(* P = rho^A, T2 = 2^A, Qa = q^A).                                          *)
let NS_PF_LEADEXT_FIELD = prove
 (`!q rho cinf Fv Hv S P T2 Qa.
     &0 < q /\ &0 < rho /\ &0 < S /\ &0 < P /\ &0 < T2 /\ &0 < Qa /\
     S pow 2 = rho pow 2 / q /\
     S * Fv = cinf * ((T2 * Qa) / (P * P)) * Hv
     ==> (inv(P * P) * (T2 * cinf * Hv)) pow 2 / rho =
         inv(Qa * Qa) * (&2 * rho / (&2 * q) * Fv pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Fv = (cinf * ((T2 * Qa) / (P * P)) * Hv) / S` SUBST1_TAC THENL
   [UNDISCH_TAC `S * Fv = cinf * ((T2 * Qa) / (P * P)) * Hv` THEN
    UNDISCH_TAC `&0 < S` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < q` THEN UNDISCH_TAC `&0 < rho` THEN UNDISCH_TAC `&0 < P` THEN
  UNDISCH_TAC `&0 < T2` THEN UNDISCH_TAC `&0 < Qa` THEN CONV_TAC REAL_FIELD);;

(* The pointwise identity: with x = rho^2 / (2 q) and E(x) = sqrt(2 x) Fv =  *)
(* c_oo x^(-A) Hv, the transformed integrand (rho / q) Fv^2 is               *)
(* q^(1+2h) K^2 / rho, K = rho^(-1-2h) 2^A c_oo Hv.                          *)
let NS_PF_LEADEXT_POINT = prove
 (`!h q rho cinf Fv Hv.
     &0 < q /\ &0 < rho /\
     sqrt(&2 * (rho pow 2 / (&2 * q))) * Fv =
     cinf * (rho pow 2 / (&2 * q)) rpow (--(&1 / &2 + h)) * Hv
     ==> (rho rpow (--(&1 + &2 * h)) * (&2 rpow (&1 / &2 + h) * cinf * Hv)) pow 2 / rho =
         q rpow (--(&1 + &2 * h)) * (&2 * rho / (&2 * q) * Fv pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y. &0 < y ==> y rpow (--(&1 + &2 * h)) =
                               inv(y rpow (&1 / &2 + h) * y rpow (&1 / &2 + h))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(rho pow 2 / (&2 * q)) rpow (--(&1 / &2 + h)) =
                (&2 rpow (&1 / &2 + h) * q rpow (&1 / &2 + h)) /
                (rho rpow (&1 / &2 + h) * rho rpow (&1 / &2 + h))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[RPOW_NEG; RPOW_DIV; RPOW_MUL; REAL_POW_2] THEN
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC NS_PF_LEADEXT_FIELD THEN
  EXISTS_TAC `sqrt(&2 * (rho pow 2 / (&2 * q)))` THEN
  ASM_SIMP_TAC[RPOW_POS_LT; REAL_ARITH `&0 < &2`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 <= &2 * (rho pow 2 / (&2 * q))` (fun th -> SIMP_TAC[th; SQRT_POW_2]) THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD]]);;

(* ========================================================================= *)
(* Fragment f2: the radial integral and the theorem NS_LEAD_EXT_PRESSURE.   *)
(* ========================================================================= *)

(* The core: if Fp^2 is integrable on [X, oo), X = r^2 / (2 q) >= Xb, and    *)
(* sqrt(2 x) f(x) = c_oo x^(-A) H(2 d / x) for x >= Xb with d q = tau, then  *)
(* K(rho,tau)^2 / rho has integral q^(-1-2h) times the integral of f^2.      *)
let NS_PF_LEADEXT_CORE = prove
 (`!h cinf Xb (f:real->real) q r d tau.
     &0 < q /\ &0 < r /\ d * q = tau /\ Xb <= r pow 2 / (&2 * q) /\
     (\x. f x pow 2) real_integrable_on {x | r pow 2 / (&2 * q) <= x} /\
     (!x. Xb <= x
          ==> sqrt(&2 * x) * f x =
              cinf * x rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * d / x))
     ==> ((\rho. ns_heat_swirl h (\s. &2 rpow (&1 / &2 + h) * cinf * ns_heat_H h (&4 * s))
                   rho tau pow 2 / rho)
          has_real_integral
          (q rpow (--(&1 + &2 * h)) *
           real_integral {x | r pow 2 / (&2 * q) <= x} (\x. f x pow 2)))
         {rho | r <= rho}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (f:real->real) x pow 2`; `&2 * q`; `r:real`;
                 `real_integral {x | r pow 2 / (&2 * q) <= x} (\x. (f:real->real) x pow 2)`]
         NS_PF_LEADEXT_SQ_SUBST) THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL; REAL_LE_POW_2; REAL_LT_IMP_LE;
               REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN
  DISCH_THEN(MP_TAC o SPEC `q rpow (--(&1 + &2 * h))` o
             MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC `\rho. q rpow (--(&1 + &2 * h)) *
                    (&2 * rho / (&2 * q) * (f:real->real)(rho pow 2 / (&2 * q)) pow 2)` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `rho:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_heat_swirl] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_LEADEXT_POINT THEN
  REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rho pow 2 / (&2 * q)`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r pow 2 / (&2 * q)` THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `d * q = tau` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `&0 < rho` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD);;

(* NS_LEAD_EXT_PRESSURE (Prop 9.9 Step 4, from (4.25) and (4.29)).          *)
let NS_LEAD_EXT_PRESSURE = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) (z:real^(3,1)finite_sum).
    ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
    drop(sndcart z) < &1 /\ Xb <= ns_XX h z
    ==> (\rho. ns_heat_swirl h (\s. &2 rpow (&1 / &2 + h) * cinf * ns_heat_H h (&4 * s)) rho
                 (&1 - drop(sndcart z)) pow 2 / rho)
          real_integrable_on {rho | sqrt(ns_rr2 z) <= rho} /\
        ns_lead_pressure h Pi z =
        lift(--(real_integral {rho | sqrt(ns_rr2 z) <= rho}
                  (\rho. ns_heat_swirl h (\s. &2 rpow (&1 / &2 + h) * cinf * ns_heat_H h (&4 * s)) rho
                           (&1 - drop(sndcart z)) pow 2 / rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_PF_LEADEXT_PROFILE_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "norm") (LABEL_TAC "heat"))))) THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_PF_LEADEXT_DD_QQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ns_rr2 z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_rr2] THEN MATCH_MP_TAC REAL_LE_ADD THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(ns_rr2 z) pow 2 / (&2 * ns_qq h z) = ns_XX h z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; ns_XX]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_rr2 z)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `Xb <= ns_XX h z` THEN ASM_REWRITE_TAC[ns_XX; real_div; REAL_MUL_LZERO] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `cinf:real`; `Xb:real`;
                 `\x. ns_pv (Fp:real^2->real^1) x (ns_eta h z)`; `ns_qq h z`;
                 `sqrt(ns_rr2 z)`; `ns_dd(ns_eta h z)`;
                 `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_PF_LEADEXT_CORE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "norm" (MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      USE_THEN "heat" (MP_TAC o SPECL [`x:real`; `ns_eta h z`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ns_profE]]];
    ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_REAL_INTEGRAL_INTEGRABLE); ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[NS_PF_LEADEXT_PRESSURE_SIM] THEN AP_TERM_TAC THEN
  USE_THEN "norm" (MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[REAL_MUL_RNEG]);;

