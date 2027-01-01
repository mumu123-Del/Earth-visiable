(* ========================================================================= *)
(* File ns_t46_a4d.ml: part (d) of the proof of Proposition A.4,             *)
(*   NS_T46L49R_CONE_B, the normalized cone on the axial pulse               *)
(*   [e^yps, xv] (paper Section A.5, The pulse, (A.28)-(A.30)).              *)
(* Route (first order): on the pulse E = P(x) f(eta), P = cpatch             *)
(* x^(-1/2-lam), U = E Rb; with the weighted averages u = W(Rb),             *)
(* v = W(Rb_t) (weight x^(beta-1), beta = 1/2 - lam) one has                 *)
(* beta u + v = Rb exactly, Nm / E = -Rb + (D + c) u + small and             *)
(* Qm = (lam - h + c)/(1 - lam) + small, so w >= 2 Rb - 2.402 - small.       *)
(*   f0: header (the shape lemmas NS_T46A4A_ of ns_t46_a4a.ml and the A.4    *)
(*   tools NS_T46A4T_ of ns_t46_a4tools.ml are used); f3: derivatives of     *)
(*   the shapes; f4: the pulse ratio Rb and its t-derivative; f5-f20: below. *)
(* ========================================================================= *)

needs "src/ns_t46_l49r_base.ml";;
needs "src/ns_t46_mfode.ml";;
needs "src/ns_t46_a4a.ml";;
needs "src/ns_t46_a4b.ml";;
needs "src/ns_t46_a4tools.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f3: derivatives of the shapes.  sigma is nondecreasing with a    *)
(* bounded nonnegative derivative; R0' <= 1 and R0' is bounded; the bump has *)
(* a bounded derivative.                                                     *)
(* ========================================================================= *)

(* REAL_DIFF_TAC with extra derivative facts !t. (g has_real_derivative     *)
(* g' t) (atreal t), used through the chain rule; the facts themselves are   *)
(* rewritten away from the side conditions.                                   *)
let NS_T46A4D_DIFF_TAC ths : tactic = fun g ->
  let chains = map (fun th -> CONJUNCT2(SPEC_ALL(MATCH_MP HAS_REAL_DERIVATIVE_CHAIN_UNIV th))) ths in
  let save = !real_differentiation_theorems in
  real_differentiation_theorems := chains @ save;
  let res = try (REAL_DIFF_TAC THEN REWRITE_TAC ths) g
            with e -> (real_differentiation_theorems := save; raise e) in
  real_differentiation_theorems := save; res;;

(* Copied from ns_t46_asm.ml (NS_BP_PD1_REAL, NS_BP_SMOOTH1_DERIV), renamed. *)
let NS_T46A4D_PD1_REAL = prove
 (`!g g' t. (g has_real_derivative g') (atreal t)
            ==> partial_derivative 1 (\x:real^1. lift(g(drop x))) (lift t) = lift g'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[HAS_REAL_FRECHET_DERIVATIVE_AT]) THEN
  REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_BASIS] THEN
  REAL_ARITH_TAC);;

let NS_T46A4D_SMOOTH1_DERIV = prove
 (`!f. smooth_map_on (:real^1) (\x. lift(f(drop x)))
       ==> ?f'. (!x. (f has_real_derivative f' x) (atreal x)) /\
                smooth_map_on (:real^1) (\x. lift(f'(drop x)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x. drop(partial_derivative 1 (\x:real^1. lift(f(drop x))) (lift x))` THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN
    SUBGOAL_THEN `f real_differentiable (atreal x)` MP_TAC THENL
     [REWRITE_TAC[REAL_DIFFERENTIABLE_AT; o_DEF] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[real_differentiable] THEN DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP NS_T46A4D_PD1_REAL) THEN ASM_REWRITE_TAC[LIFT_DROP];
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV]]);;

(* A derivative at a point of an open interval where g is constant is 0.     *)
let NS_T46A4D_DERIV_LOCAL_CONST = prove
 (`!g g' a b c t. a < t /\ t < b /\ (!s. a < s /\ s < b ==> g s = c) /\
                  (g has_real_derivative g') (atreal t) ==> g' = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`g:real->real`; `t:real`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\s:real. c:real`; `min (t - a) (b - t)`] THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* A function continuous on [a,b] and zero outside is bounded.               *)
let NS_T46A4D_BOUNDED_COMPACT_SUPPORT = prove
 (`!g a b. g real_continuous_on real_interval[a,b] /\
           (!t. t < a \/ b < t ==> g t = &0)
           ==> ?K. &0 < K /\ !t. abs(g t) <= K`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `real_interval[a,b]`] REAL_COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[REAL_COMPACT_INTERVAL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `abs B + &1` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `t:real` THEN
  ASM_CASES_TAC `t < a \/ b < t` THENL
   [ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

let NS_T46A4D_DIV_LE_DIV = prove
 (`!a b c d. &0 < b /\ &0 < d /\ a * d <= c * b ==> a / b <= c / d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a / b = (a * d) * inv(b * d) /\ c / d = (c * b) * inv(b * d)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < b` THEN UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

let NS_T46A4D_FLATW_MONO = prove
 (`!s t. s <= t ==> ns_bp_flatw (&1) s <= ns_bp_flatw (&1) t`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s <= &0` THENL
   [ASM_SIMP_TAC[NS_T46A4A_FLATW_BASIC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < s /\ &0 < t` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46A4A_FLATW_BASIC; REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
  REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4D_SIG_MONO = prove
 (`!s t. s <= t ==> ns_l49_sig s <= ns_l49_sig t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49_sig] THEN
  MATCH_MP_TAC NS_T46A4D_DIV_LE_DIV THEN REWRITE_TAC[NS_T46A4A_SIG_DEN_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `a * d <= c * b ==> a * (c + d) <= c * (a + b)`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NS_T46A4A_FLATW_BASIC] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_FLATW_MONO THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4D_SIG_DERIV = prove
 (`?sg. (!t. (ns_l49_sig has_real_derivative sg t) (atreal t)) /\
        (!t. &0 <= sg t) /\ (!t. t < &0 \/ &1 < t ==> sg t = &0) /\
        (?K. &0 < K /\ !t. sg t <= K)`,
  MP_TAC(ISPEC `ns_l49_sig` NS_T46A4D_SMOOTH1_DERIV) THEN
  ANTS_TAC THENL [MP_TAC NS_T46A4A_SIG_SMOOTH THEN REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sg:real->real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!t. &0 <= (sg:real->real) t` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_l49_sig`; `sg:real->real`; `(:real)`]
                  HAS_REAL_DERIVATIVE_INCREASING) THEN
    ASM_REWRITE_TAC[IS_REALINTERVAL_UNIV; WITHINREAL_UNIV; IN_UNIV] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NOT_EXISTS_THM; EXTENSION; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `a:real` THEN DISCH_THEN(MP_TAC o SPEC `a + &1`) THEN REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NS_T46A4D_SIG_MONO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. t < &0 \/ &1 < t ==> (sg:real->real) t = &0` ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46A4D_DERIV_LOCAL_CONST THENL
     [MAP_EVERY EXISTS_TAC [`ns_l49_sig`; `t - &1`; `&0`; `&0`; `t:real`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1(SPEC_ALL NS_T46A4A_SIG_BASIC)) THEN
      ASM_REAL_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`ns_l49_sig`; `&1`; `t + &1`; `&1`; `t:real`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC_ALL NS_T46A4A_SIG_BASIC))) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`sg:real->real`; `&0`; `&1`] NS_T46A4D_BOUNDED_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MP_TAC(ISPECL [`sg:real->real`; `(:real)`; `&0`] NS_T46A4A_SMOOTH1_CONT) THEN
    ASM_REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[REAL_ABS_LE; REAL_LE_TRANS]]);;

(* Continuity of sigma(50 v).                                                 *)
let NS_T46A4D_SIG50_CONT = prove
 (`(!s. (\v. ns_l49_sig(&50 * v)) real_continuous_on s) /\
   (!x. (\v. ns_l49_sig(&50 * v)) real_continuous (atreal x))`,
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o (\v. ns_l49_sig(&50 * v)) o drop)`
  ASSUME_TAC THENL [REWRITE_TAC[o_DEF; NS_T46A4A_SIG50_SMOOTH]; ALL_TAC] THEN
  ASM_MESON_TAC[NS_T46A4A_SMOOTH1_CONT]);;

let NS_T46A4D_RAMP_BOUNDS = prove
 (`!z. &0 <= ns_l49r_ramp z /\ (&0 <= z ==> ns_l49r_ramp z <= z)`,
  GEN_TAC THEN ASM_CASES_TAC `z <= &0` THENL
   [ASM_SIMP_TAC[NS_T46A4A_RAMP; REAL_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(\v. ns_l49_sig(&50 * v)) real_integrable_on real_interval[&0,z]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[NS_T46A4D_SIG50_CONT];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_ramp] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[NS_T46A4A_SIG_BASIC];
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,z]) (\x:real. &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_LE THEN
      ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST; NS_T46A4A_SIG_BASIC];
      ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC]]);;

let NS_T46A4D_R0_BOUNDS = prove
 (`!z. &0 <= ns_l49r_R0 z /\ ns_l49r_R0 z <= &11`,
  GEN_TAC THEN ASM_CASES_TAC `&11 <= z` THENL
   [ASM_SIMP_TAC[NS_T46A4A_R0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `z <= &0` THENL
   [ASM_SIMP_TAC[NS_T46A4A_R0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_R0] THEN
  MP_TAC(SPEC `z:real` NS_T46A4D_RAMP_BOUNDS) THEN
  MP_TAC(SPEC `z - &10` NS_T46A4A_SIG_BASIC) THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ns_l49r_ramp z * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REAL_ARITH_TAC]]);;

let NS_T46A4D_R0_DERIV = prove
 (`?r0d. (!z. (ns_l49r_R0 has_real_derivative r0d z) (atreal z)) /\
         (!z. r0d z <= &1) /\ (?K. &0 < K /\ !z. abs(r0d z) <= K)`,
  X_CHOOSE_THEN `sg:real->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "sgd")
     (CONJUNCTS_THEN2 (LABEL_TAC "sgpos")
       (CONJUNCTS_THEN2 (LABEL_TAC "sgz")
          (X_CHOOSE_THEN `Ks:real` (CONJUNCTS_THEN2 (LABEL_TAC "Kpos") (LABEL_TAC "Kb"))))))
   NS_T46A4D_SIG_DERIV THEN
  EXISTS_TAC `\z. ns_l49_sig(&50 * z) * (&1 - ns_l49_sig(z - &10)) -
                  ns_l49r_ramp z * (sg:real->real)(z - &10)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:real` THEN
    SUBGOAL_THEN `ns_l49r_R0 = \z. ns_l49r_ramp z * (&1 - ns_l49_sig(z - &10))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_R0]; ALL_TAC] THEN
    NS_T46A4D_DIFF_TAC [NS_T46A4A_RAMP_DERIV;
                        ASSUME `!t. (ns_l49_sig has_real_derivative (sg:real->real) t) (atreal t)`] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `z:real` THEN
    MP_TAC(SPEC `z:real` NS_T46A4D_RAMP_BOUNDS) THEN
    MP_TAC(SPEC `z - &10` NS_T46A4A_SIG_BASIC) THEN
    MP_TAC(SPEC `&50 * z` NS_T46A4A_SIG_BASIC) THEN
    USE_THEN "sgpos" (MP_TAC o SPEC `z - &10`) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= ns_l49r_ramp z * (sg:real->real)(z - &10) /\
                  ns_l49_sig(&50 * z) * (&1 - ns_l49_sig(z - &10)) <= &1`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN
        CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
      REAL_ARITH_TAC];
    EXISTS_TAC `&1 + &11 * Ks` THEN CONJ_TAC THENL
     [USE_THEN "Kpos" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:real` THEN
    MP_TAC(SPEC `z:real` NS_T46A4D_RAMP_BOUNDS) THEN
    MP_TAC(SPEC `z - &10` NS_T46A4A_SIG_BASIC) THEN
    MP_TAC(SPEC `&50 * z` NS_T46A4A_SIG_BASIC) THEN
    USE_THEN "sgpos" (MP_TAC o SPEC `z - &10`) THEN
    USE_THEN "Kb" (MP_TAC o SPEC `z - &10`) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `abs(ns_l49r_ramp z * (sg:real->real)(z - &10)) <= &11 * Ks /\
                  abs(ns_l49_sig(&50 * z) * (&1 - ns_l49_sig(z - &10))) <= &1`
    MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_CASES_TAC `&11 < z` THENL
         [USE_THEN "sgz" (MP_TAC o SPEC `z - &10`) THEN ANTS_TAC THENL
           [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_ABS_0] THEN
          USE_THEN "Kpos" MP_TAC THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        ASM_CASES_TAC `z <= &0` THENL
         [ASM_SIMP_TAC[NS_T46A4A_RAMP; REAL_MUL_LZERO; REAL_ABS_0] THEN
          USE_THEN "Kpos" MP_TAC THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        REWRITE_TAC[REAL_ABS_POS] THEN
        UNDISCH_TAC `&0 <= z ==> ns_l49r_ramp z <= z` THEN
        UNDISCH_TAC `&0 <= ns_l49r_ramp z` THEN UNDISCH_TAC `~(z <= &0)` THEN
        UNDISCH_TAC `~(&11 < z)` THEN UNDISCH_TAC `&0 <= (sg:real->real)(z - &10)` THEN
        UNDISCH_TAC `(sg:real->real)(z - &10) <= Ks` THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ABS_MUL] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN
        CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
      REAL_ARITH_TAC]]);;

let NS_T46A4D_BUMP_DERIV = prove
 (`?bd. (!t. (ns_l49r_bump has_real_derivative bd t) (atreal t)) /\
        (?K. &0 < K /\ !t. abs(bd t) <= K)`,
  MP_TAC(ISPEC `ns_l49r_bump` NS_T46A4D_SMOOTH1_DERIV) THEN
  ANTS_TAC THENL [MP_TAC(CONJUNCT1 NS_T46A4A_BUMP) THEN REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `bd:real->real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46A4D_BOUNDED_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC [`&0`; `&1`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MP_TAC(ISPECL [`bd:real->real`; `(:real)`; `&0`] NS_T46A4A_SMOOTH1_CONT) THEN
    ASM_REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46A4D_DERIV_LOCAL_CONST THENL
     [MAP_EVERY EXISTS_TAC [`ns_l49r_bump`; `t - &1`; `&0`; `&0`; `t:real`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1(SPEC_ALL(CONJUNCT2 NS_T46A4A_BUMP))) THEN
      ASM_REAL_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`ns_l49r_bump`; `&1`; `t + &1`; `&0`; `t:real`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1(SPEC_ALL(CONJUNCT2 NS_T46A4A_BUMP))) THEN
      ASM_REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Fragment f4: the pulse ratio Rb as a function of t = y - yps at fixed     *)
(* eta: its t-derivative rbt and the bounds used by the cone (Amp in         *)
(* [0, 6/5], |c_i| <= d): -2d <= Rb <= 14, rbt <= (6/5) lam + 7 K d,          *)
(* |rbt| <= (6/5) K lam + 7 K d, Rb = 0 for t <= 0.  K is a shape constant   *)
(* bounding the derivatives of R0 and of the bump.                           *)
(* ========================================================================= *)

let ns_a4d_Kshape = new_definition
 `ns_a4d_Kshape K <=>
    &1 <= K /\ (!z. abs(real_derivative ns_l49r_R0 z) <= K) /\
    (!t. abs(real_derivative ns_l49r_bump t) <= K)`;;

let NS_T46A4D_R0_RDERIV = prove
 (`(!z. (ns_l49r_R0 has_real_derivative real_derivative ns_l49r_R0 z) (atreal z)) /\
   (!z. real_derivative ns_l49r_R0 z <= &1)`,
  X_CHOOSE_THEN `r0d:real->real` STRIP_ASSUME_TAC NS_T46A4D_R0_DERIV THEN
  SUBGOAL_THEN `!z. real_derivative ns_l49r_R0 z = (r0d:real->real) z` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let NS_T46A4D_BUMP_RDERIV = prove
 (`!t. (ns_l49r_bump has_real_derivative real_derivative ns_l49r_bump t) (atreal t)`,
  X_CHOOSE_THEN `bd:real->real` STRIP_ASSUME_TAC NS_T46A4D_BUMP_DERIV THEN
  GEN_TAC THEN
  SUBGOAL_THEN `real_derivative ns_l49r_bump t = (bd:real->real) t` SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let NS_T46A4D_KSHAPE_EXISTS = prove
 (`?K. ns_a4d_Kshape K`,
  X_CHOOSE_THEN `r0d:real->real` STRIP_ASSUME_TAC NS_T46A4D_R0_DERIV THEN
  X_CHOOSE_THEN `bd:real->real` STRIP_ASSUME_TAC NS_T46A4D_BUMP_DERIV THEN
  SUBGOAL_THEN `(!z. real_derivative ns_l49r_R0 z = (r0d:real->real) z) /\
                (!t. real_derivative ns_l49r_bump t = (bd:real->real) t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_DERIVATIVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `max (&1) (max K K')` THEN ASM_REWRITE_TAC[ns_a4d_Kshape] THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `a <= k ==> a <= max (&1) (max k k')`) THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `a <= k' ==> a <= max (&1) (max k k')`) THEN
    ASM_REWRITE_TAC[]]);;

(* The t-derivative of the pulse ratio at fixed eta.                          *)
let ns_a4d_rbt = new_definition
 `ns_a4d_rbt lam (Amp:real->real) (c1:real->real) (c2:real->real) t eta =
    Amp eta * (lam * real_derivative ns_l49r_R0 (lam * t)) +
    c1 eta * (real_derivative ns_l49r_bump ((t - (&13 / lam - &3)) / (&3 / &10) + &1 / &2) /
              (&3 / &10)) +
    c2 eta * (real_derivative ns_l49r_bump ((t - (&13 / lam - &1)) / (&3 / &10) + &1 / &2) /
              (&3 / &10))`;;

let NS_T46A4D_RB_DERIV = prove
 (`!lam (Amp:real->real) (c1:real->real) (c2:real->real) eta t.
     ((\t. ns_l49r_Rb lam Amp c1 c2 t eta) has_real_derivative
      ns_a4d_rbt lam Amp c1 c2 t eta) (atreal t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_l49r_Rb; ns_l49r_b1; ns_l49r_b2; ns_l49r_bumpc; ns_a4d_rbt] THEN
  NS_T46A4D_DIFF_TAC [CONJUNCT1 NS_T46A4D_R0_RDERIV; NS_T46A4D_BUMP_RDERIV] THEN
  REAL_ARITH_TAC);;

(* Product bounds used repeatedly.                                            *)
let NS_T46A4D_ABS_MUL_LE = prove
 (`!a b A B. abs a <= A /\ abs b <= B ==> abs(a * b) <= A * B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_T46A4D_RB_BOUNDS = prove
 (`!K lam (Amp:real->real) (c1:real->real) (c2:real->real) eta d.
     ns_a4d_Kshape K /\ &0 < lam /\ lam < &1 / &1000 /\ &0 <= Amp eta /\ Amp eta <= &6 / &5 /\
     &0 <= d /\ d <= &1 / &10 /\ abs(c1 eta) <= d /\ abs(c2 eta) <= d
     ==> !t. --(&2 * d) <= ns_l49r_Rb lam Amp c1 c2 t eta /\
             ns_l49r_Rb lam Amp c1 c2 t eta <= &14 /\
             ns_a4d_rbt lam Amp c1 c2 t eta <= &6 / &5 * lam + &7 * K * d /\
             abs(ns_a4d_rbt lam Amp c1 c2 t eta) <= &6 / &5 * K * lam + &7 * K * d /\
             (t <= &0 ==> ns_l49r_Rb lam Amp c1 c2 t eta = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4d_Kshape] THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(SPECL [`&13 / lam - &3`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
  MP_TAC(SPECL [`&13 / lam - &1`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
  REWRITE_TAC[REAL_ARITH `&0 < &3 / &10`; GSYM ns_l49r_b1; GSYM ns_l49r_b2] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[FUN_EQ_THM] ns_l49r_b1); GSYM(REWRITE_RULE[FUN_EQ_THM] ns_l49r_b2)] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o SPEC `t:real` o CONJUNCT2) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o SPEC `t:real` o CONJUNCT2) THEN
  MP_TAC(SPEC `lam * t` NS_T46A4D_R0_BOUNDS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `real_derivative ns_l49r_R0 (lam * t) <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46A4D_R0_RDERIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(real_derivative ns_l49r_bump ((t - (&13 / lam - &3)) / (&3 / &10) + &1 / &2) /
        (&3 / &10)) <= K * &10 / &3 /\
    abs(real_derivative ns_l49r_bump ((t - (&13 / lam - &1)) / (&3 / &10) + &1 / &2) /
        (&3 / &10)) <= K * &10 / &3`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV; REAL_ARITH `abs(&3 / &10) = &3 / &10`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &3 / &10`] THEN
    CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `x <= K ==> x <= (K * &10 / &3) * &3 / &10`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d * K` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((c1:real->real) eta * ns_l49r_b1 lam t) <= d * &1 /\
    abs((c2:real->real) eta * ns_l49r_b2 lam t) <= d * &1 /\
    abs((c1:real->real) eta *
        (real_derivative ns_l49r_bump ((t - (&13 / lam - &3)) / (&3 / &10) + &1 / &2) /
         (&3 / &10))) <= d * (K * &10 / &3) /\
    abs((c2:real->real) eta *
        (real_derivative ns_l49r_bump ((t - (&13 / lam - &1)) / (&3 / &10) + &1 / &2) /
         (&3 / &10))) <= d * (K * &10 / &3)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ab1") (CONJUNCTS_THEN2 (LABEL_TAC "ab2")
     (CONJUNCTS_THEN2 (LABEL_TAC "ab3") (LABEL_TAC "ab4")))) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_l49r_Rb] THEN
    SUBGOAL_THEN `&0 <= (Amp:real->real) eta * ns_l49r_R0 (lam * t)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_l49r_Rb] THEN
    SUBGOAL_THEN `(Amp:real->real) eta * ns_l49r_R0 (lam * t) <= &6 / &5 * &11` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_a4d_rbt] THEN
    SUBGOAL_THEN `(Amp:real->real) eta * (lam * real_derivative ns_l49r_R0 (lam * t)) <=
                  &6 / &5 * lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(Amp:real->real) eta * (lam * &1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    USE_THEN "ab3" MP_TAC THEN USE_THEN "ab4" MP_TAC THEN
    UNDISCH_TAC `&0 <= d * K` THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_a4d_rbt] THEN
    MP_TAC(SPECL [`(Amp:real->real) eta`; `lam * real_derivative ns_l49r_R0 (lam * t)`;
                  `&6 / &5`; `lam * K`] NS_T46A4D_ABS_MUL_LE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 <= a /\ a <= b ==> abs a <= b`] THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < lam ==> abs lam = lam`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "ab3" MP_TAC THEN USE_THEN "ab4" MP_TAC THEN
    UNDISCH_TAC `&0 <= d * K` THEN REAL_ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC NS_T46A4A_RB_ZERO THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f5: the slope l0 and the base amplitude A on the stages used by  *)
(* the pulse cone: bounds before the hold, the exact power law on the hold   *)
(* and pulse [Td+2, yrel], the decay l0 <= -h beyond Td+2; the template E   *)
(* and U up to yend (E = A f, U = k eta + A f Rb).                           *)
(* ========================================================================= *)

(* Mean value bounds from a derivative bound.                                 *)
let NS_T46A4D_DERIV_UB = prove
 (`!g g' a b m. a <= b /\ (!y. (g has_real_derivative g' y) (atreal y)) /\
                (!y. a <= y /\ y <= b ==> g' y <= m)
                ==> g b - g a <= m * (b - a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y. m * y - (g:real->real) y`; `\y. m - (g':real->real) y`;
                 `real_interval[a,b]`; `a:real`; `b:real`]
                HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_REFL; REAL_SUB_LE] THEN X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    FIRST_ASSUM(fun th -> NS_T46A4D_DIFF_TAC [th]) THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_T46A4D_DERIV_LB = prove
 (`!g g' a b m. a <= b /\ (!y. (g has_real_derivative g' y) (atreal y)) /\
                (!y. a <= y /\ y <= b ==> m <= g' y)
                ==> m * (b - a) <= g b - g a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y. --((g:real->real) y)`; `\y. --((g':real->real) y)`;
                 `a:real`; `b:real`; `--m`] NS_T46A4D_DERIV_UB) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_NEG; REAL_LE_NEG2] THEN REAL_ARITH_TAC);;

(* Orders of the stage coordinates used below.                               *)
let NS_T46A4D_STAGE_ORDER = prove
 (`!Md lam h. &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
              ==> &13 <= ns_l49r_Td Md + &2 /\
                  ns_l49r_Td Md + &2 + &60 <= ns_l49r_yps Md lam /\
                  ns_l49r_yps Md lam + &13000 <= ns_l49r_yend Md lam /\
                  ns_l49r_yend Md lam + &200 <= ns_l49r_yrel Md lam /\
                  &0 < ns_l49r_Tl h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4A_STAGES) THEN REAL_ARITH_TAC);;

let NS_T46A4D_L0_BOUNDS = prove
 (`!Md lam h. &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
              ==> (!y. y <= ns_l49r_Td Md + &2
                       ==> --lam <= ns_l49r_l0 Md lam h y /\ ns_l49r_l0 Md lam h y <= &3 / &5) /\
                  (!y. ns_l49r_Td Md + &2 <= y ==> ns_l49r_l0 Md lam h y <= --h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_l49r_l0] THENL
   [SUBGOAL_THEN `ns_l49_sig(y - ns_l49r_yrel Md lam) = &0 /\
                  ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG0 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `y:real` NS_T46A4A_SIG_BASIC) THEN
    MP_TAC(SPEC `y - (ns_l49r_Td Md + &1)` NS_T46A4A_SIG_BASIC) THEN
    SPEC_TAC(`ns_l49_sig(y - (ns_l49r_Td Md + &1))`, `s:real`) THEN
    SPEC_TAC(`ns_l49_sig y`, `s0:real`) THEN
    REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 <= lam * s /\ lam * s <= lam` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC(REAL_ARITH
        `lam * s <= lam * &1 ==> lam * s <= lam`) THEN MATCH_MP_TAC REAL_LE_LMUL] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49_sig y = &1 /\ ns_l49_sig(y - (ns_l49r_Td Md + &1)) = &1`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &0` THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `y - ns_l49r_yrel Md lam` NS_T46A4A_SIG_BASIC) THEN
      SPEC_TAC(`ns_l49_sig(y - ns_l49r_yrel Md lam)`, `s1:real`) THEN
      GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
      SUBGOAL_THEN `&0 <= (&1 - lam) * s1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
      UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49_sig(y - ns_l49r_yrel Md lam) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_T46A4A_SIG1 THEN
      SUBGOAL_THEN `&0 < y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
        UNDISCH_TAC `~(ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &0)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4A_SIG0 THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPEC `y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)` NS_T46A4A_SIG_BASIC) THEN
    UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `&2 * h < lam` THEN
    UNDISCH_TAC `lam < &1 / &1000` THEN
    SPEC_TAC(`ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h))`, `s:real`) THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(&1 - h) * s <= &1 - h` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

let NS_T46A4D_A_FACTS = prove
 (`!Md Pstar lam h.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> (!y. &0 < ns_l49r_A Md Pstar lam h y) /\
         (!y. y <= ns_l49r_Td Md + &2
              ==> ns_l49r_A Md Pstar lam h y <= Pstar * exp((ns_l49r_Td Md + &2) / &10)) /\
         Pstar * exp(--(ns_l49r_Td Md + &2)) <= ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &2) /\
         (!y t. ns_l49r_Td Md + &2 <= y /\ y <= t
                ==> ns_l49r_A Md Pstar lam h t <=
                    ns_l49r_A Md Pstar lam h y * exp(--(&1 / &2 + h) * (t - y))) /\
         (!y. ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yrel Md lam
              ==> ns_l49r_A Md Pstar lam h y =
                  ns_l49r_cpatch Md Pstar lam h * exp(--(&1 / &2 + lam) * y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_L0_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l0b") (LABEL_TAC "l0t")) THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_L0_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "l0hold" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `!y. (ns_l49r_LA Md lam h has_real_derivative
                     (\y. ns_l49r_l0 Md lam h y - &1 / &2) y) (atreal y)`
  (LABEL_TAC "dLA") THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46A4A_LA_DERIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_LA Md lam h (&0) = &0` ASSUME_TAC THENL
   [SIMP_TAC[NS_T46A4A_LA_IDEAL; REAL_LE_REFL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_l49r_A] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_l49r_A] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_CASES_TAC `y <= &0` THENL
     [ASM_SIMP_TAC[NS_T46A4A_LA_IDEAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`ns_l49r_LA Md lam h`; `\y. ns_l49r_l0 Md lam h y - &1 / &2`;
                   `&0`; `y:real`; `&1 / &10`] NS_T46A4D_DERIV_UB) THEN
    ANTS_TAC THENL
     [USE_THEN "dLA" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `z:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "l0b" (MP_TAC o SPEC `z:real`) THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[ns_l49r_A] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MP_TAC(ISPECL [`ns_l49r_LA Md lam h`; `\y. ns_l49r_l0 Md lam h y - &1 / &2`;
                   `&0`; `ns_l49r_Td Md + &2`; `--lam - &1 / &2`] NS_T46A4D_DERIV_LB) THEN
    ANTS_TAC THENL
     [USE_THEN "dLA" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `z:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "l0b" (MP_TAC o SPEC `z:real`) THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= lam * (ns_l49r_Td Md + &2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `lam * (ns_l49r_Td Md + &2) <= (ns_l49r_Td Md + &2) / &2` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `lam * x <= (&1 / &2) * x ==> lam * x <= x / &2`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`y:real`; `t:real`] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_l49r_A; GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MP_TAC(ISPECL [`ns_l49r_LA Md lam h`; `\y. ns_l49r_l0 Md lam h y - &1 / &2`;
                   `y:real`; `t:real`; `--h - &1 / &2`] NS_T46A4D_DERIV_UB) THEN
    ANTS_TAC THENL
     [USE_THEN "dLA" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "l0t" (MP_TAC o SPEC `z:real`) THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      REAL_ARITH_TAC];
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_l49r_cpatch; ns_l49r_A] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_Td Md + &2`; `y:real`; `--lam`]
                 NS_T46A4A_LA_AFFINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN USE_THEN "l0hold" MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `exp(ns_l49r_LA Md lam h (ns_l49r_Td Md + &2) +
                      (--lam - &1 / &2) * (y - (ns_l49r_Td Md + &2))) =
                  exp(ns_l49r_LA Md lam h (ns_l49r_Td Md + &2)) *
                  exp((&1 / &2 + lam) * (ns_l49r_Td Md + &2)) *
                  exp(--(&1 / &2 + lam) * y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

(* The template profile up to the pulse end: E = A f, U = k eta + A f Rb.    *)
let NS_T46A4D_ET_UT_BEFORE = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real).
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &4 <= ns_l49r_T7 lam h
     ==> (!y eta. y <= ns_l49r_yend Md lam
                  ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
                      ns_l49r_A Md Pstar lam h y * ns_l49r_f eta) /\
         (!y eta. y <= ns_l49r_yend Md lam
                  ==> ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta =
                      ns_l49r_k Md y * eta +
                      ns_l49r_A Md Pstar lam h y * ns_l49r_f eta *
                      ns_l49r_Rb lam Amp c1 c2 (y - ns_l49r_yps Md lam) eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "bz" o CONJUNCT1) THEN
  SUBGOAL_THEN `ns_l49r_yend Md lam <= ns_l49r_ytail Md lam h` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_ytail; ns_l49r_yre] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!y eta. y <= ns_l49r_yend Md lam
                        ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
                            ns_l49r_A Md Pstar lam h y * ns_l49r_f eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_l49r_Sh] THEN
    USE_THEN "bz" (MP_TAC o SPEC `y:real`) THEN ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4A_TM_VALUES) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[ns_l49r_Ut] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f6: weighted pulse integrals W q a c g x = int_a^x t^q g(log t - *)
(* c) dt (a > 0): integrability, linearity, the integration by parts         *)
(* identity q W_(q-1)(g) + W_(q-1)(g') = x^q g(log x - c) - a^q g(log a - c) *)
(* and bounds.                                                                *)
(* ========================================================================= *)

let ns_a4d_W = new_definition
 `ns_a4d_W q a c (g:real->real) x =
    real_integral (real_interval[a,x]) (\t. t rpow q * g(log t - c))`;;

let NS_T46A4D_CONT_ON_ANY = prove
 (`!(g:real->real) s. (!z. g real_continuous (atreal z)) ==> g real_continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `(:real)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV]);;

let NS_T46A4D_W_CONT = prove
 (`!q a c (g:real->real) x.
     &0 < a /\ (!z. g real_continuous (atreal z))
     ==> (\t. t rpow q * g(log t - c)) real_continuous_on real_interval[a,x]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `(\t. (g:real->real)(log t - c)) = g o (\t. log t - c)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4D_CONT_ON_ANY THEN ASM_REWRITE_TAC[]]]);;

let NS_T46A4D_W_INTEGRABLE = prove
 (`!q a c (g:real->real) x.
     &0 < a /\ (!z. g real_continuous (atreal z))
     ==> (\t. t rpow q * g(log t - c)) real_integrable_on real_interval[a,x]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC NS_T46A4D_W_CONT THEN ASM_REWRITE_TAC[]);;

(* Linearity for three terms with constant coefficients.                     *)
let NS_T46A4D_W_LINEAR3 = prove
 (`!q a c (g1:real->real) (g2:real->real) (g3:real->real) b1 b2 b3 x.
     &0 < a /\ (!z. g1 real_continuous (atreal z)) /\
     (!z. g2 real_continuous (atreal z)) /\ (!z. g3 real_continuous (atreal z))
     ==> ns_a4d_W q a c (\t. b1 * g1 t + b2 * g2 t + b3 * g3 t) x =
         b1 * ns_a4d_W q a c g1 x + b2 * ns_a4d_W q a c g2 x + b3 * ns_a4d_W q a c g3 x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4d_W] THEN
  SUBGOAL_THEN
   `(\t. t rpow q * (b1 * (g1:real->real)(log t - c) + b2 * (g2:real->real)(log t - c) +
                     b3 * (g3:real->real)(log t - c))) =
    (\t. b1 * (t rpow q * g1(log t - c)) +
         (b2 * (t rpow q * g2(log t - c)) + b3 * (t rpow q * g3(log t - c))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:real`; `a:real`; `c:real`; `g1:real->real`; `x:real`]
                NS_T46A4D_W_INTEGRABLE) THEN
  MP_TAC(ISPECL [`q:real`; `a:real`; `c:real`; `g2:real->real`; `x:real`]
                NS_T46A4D_W_INTEGRABLE) THEN
  MP_TAC(ISPECL [`q:real`; `a:real`; `c:real`; `g3:real->real`; `x:real`]
                NS_T46A4D_W_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_ADD;
               REAL_INTEGRABLE_LMUL]);;

let NS_T46A4D_RPOW_STEP = prove
 (`!t q. &0 < t ==> t rpow q = t * t rpow (q - &1)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [REAL_ARITH `q = &1 + (q - &1)`] THEN
  ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1]);;

let NS_T46A4D_W_DERIV = prove
 (`!q c (g:real->real) g' t. &0 < t /\ (!z. (g has_real_derivative g' z) (atreal z))
     ==> ((\t. t rpow q * g(log t - c)) has_real_derivative
          t rpow (q - &1) * (q * g(log t - c) + g'(log t - c))) (atreal t)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(fun th -> NS_T46A4D_DIFF_TAC [th]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV)
                          [MATCH_MP NS_T46A4D_RPOW_STEP th]) THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

let NS_T46A4D_W_IBP = prove
 (`!q a c (g:real->real) g' x.
     &0 < a /\ a <= x /\ (!z. (g has_real_derivative g' z) (atreal z))
     ==> (\t. t rpow (q - &1) * g'(log t - c)) real_integrable_on real_interval[a,x] /\
         q * ns_a4d_W (q - &1) a c g x + ns_a4d_W (q - &1) a c g' x =
         x rpow q * g(log x - c) - a rpow q * g(log a - c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. (g:real->real) real_continuous (atreal z)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
    EXISTS_TAC `(g':real->real) z` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. t rpow q * (g:real->real)(log t - c)`;
                 `\t. t rpow (q - &1) * (q * (g:real->real)(log t - c) + g'(log t - c))`;
                 `a:real`; `x:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NS_T46A4D_W_DERIV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q - &1`; `a:real`; `c:real`; `g:real->real`; `x:real`]
                NS_T46A4D_W_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[ns_a4d_W] THEN
  SUBGOAL_THEN `(\t. t rpow (q - &1) * (g':real->real)(log t - c)) =
                (\t. t rpow (q - &1) * (q * (g:real->real)(log t - c) + g'(log t - c)) -
                     q * (t rpow (q - &1) * g(log t - c)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. t rpow (q - &1) * (q * (g:real->real)(log t - c) + g'(log t - c))) real_integrable_on
    real_interval[a,x]` ASSUME_TAC THENL
   [REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_SUB; REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_SUB;
               REAL_INTEGRAL_LMUL] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN REAL_ARITH_TAC);;

let NS_T46A4D_POW_INT = prove
 (`!q a x. &0 < a /\ a <= x /\ ~(q = -- &1)
           ==> (\t. t rpow q) real_integrable_on real_interval[a,x] /\
               real_integral (real_interval[a,x]) (\t. t rpow q) =
               (x rpow (q + &1) - a rpow (q + &1)) / (q + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. t rpow (q + &1) / (q + &1)`; `\t:real. t rpow q`;
                 `a:real`; `x:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN `&0 < x'` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`x':real`; `q + &1`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(q + &1)` o MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
    REWRITE_TAC[GSYM real_div; REAL_ARITH `(q + &1) - &1 = q`] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(q = -- &1)` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[];
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN REAL_ARITH_TAC]]);;

let NS_T46A4D_W_LE = prove
 (`!q a c (g:real->real) x G.
     &0 < a /\ a <= x /\
     (\t. t rpow q * g(log t - c)) real_integrable_on real_interval[a,x] /\
     (\t. t rpow q) real_integrable_on real_interval[a,x] /\ (!z. g z <= G)
     ==> ns_a4d_W q a c g x <= G * real_integral (real_interval[a,x]) (\t. t rpow q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4d_W] THEN
  ASM_SIMP_TAC[GSYM REAL_INTEGRAL_LMUL] THEN MATCH_MP_TAC REAL_INTEGRAL_LE THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4D_W_GE = prove
 (`!q a c (g:real->real) x G.
     &0 < a /\ a <= x /\
     (\t. t rpow q * g(log t - c)) real_integrable_on real_interval[a,x] /\
     (\t. t rpow q) real_integrable_on real_interval[a,x] /\ (!z. G <= g z)
     ==> G * real_integral (real_interval[a,x]) (\t. t rpow q) <= ns_a4d_W q a c g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4d_W] THEN
  ASM_SIMP_TAC[GSYM REAL_INTEGRAL_LMUL] THEN MATCH_MP_TAC REAL_INTEGRAL_LE THEN
  ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4D_W_ABS = prove
 (`!q a c (g:real->real) x G.
     &0 < a /\ a <= x /\
     (\t. t rpow q * g(log t - c)) real_integrable_on real_interval[a,x] /\
     (\t. t rpow q) real_integrable_on real_interval[a,x] /\ (!z. abs(g z) <= G)
     ==> abs(ns_a4d_W q a c g x) <= G * real_integral (real_interval[a,x]) (\t. t rpow q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_BOUNDS] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `--(G * i) <= w <=> --G * i <= w`] THEN
    MATCH_MP_TAC NS_T46A4D_W_GE THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:real`) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46A4D_W_LE THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:real`) THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f7: the template profile as maps of x up to xv = e^yend, the   *)
(* power law P(t) = cp t^(-1/2-lam) on [x2, xv] (x2 = e^(Td+2)), and the    *)
(* history integrals on [0, x2] (where U = s k, E = A f(s)): their eta-      *)
(* structure from SCHEDULE's integrability at eta = 0, 1 (spike at t = 0).  *)
(* ========================================================================= *)

let ns_a4d_x2 = new_definition
 `ns_a4d_x2 Md = exp(ns_l49r_Td Md + &2)`;;

(* A history integral is a combination of two others with the same support. *)
let NS_T46A4D_INT_COMB2 = prove
 (`!(Fg:real->real) G1 G2 b1 b2 a.
     G1 real_integrable_on real_interval[&0,a] /\ G2 real_integrable_on real_interval[&0,a] /\
     (!t. &0 < t /\ t <= a ==> Fg t = b1 * G1 t + b2 * G2 t)
     ==> real_integral (real_interval[&0,a]) Fg =
         b1 * real_integral (real_interval[&0,a]) G1 +
         b2 * real_integral (real_interval[&0,a]) G2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. b1 * (G1:real->real) t + b2 * (G2:real->real) t`; `Fg:real->real`;
                 `{&0}`; `real_interval[&0,a]`] REAL_INTEGRAL_SPIKE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL]);;

let NS_T46A4D_INTEGRABLE_COMB2 = prove
 (`!(Fg:real->real) G1 G2 b1 b2 a.
     G1 real_integrable_on real_interval[&0,a] /\ G2 real_integrable_on real_interval[&0,a] /\
     (!t. &0 < t /\ t <= a ==> Fg t = b1 * G1 t + b2 * G2 t)
     ==> Fg real_integrable_on real_interval[&0,a]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] REAL_INTEGRABLE_SPIKE) THEN
  MAP_EVERY EXISTS_TAC [`\t. b1 * (G1:real->real) t + b2 * (G2:real->real) t`; `{&0}`] THEN
  ASM_SIMP_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL;
               REAL_INTEGRABLE_ADD; REAL_INTEGRABLE_LMUL] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* Values of the template maps up to xv.                                    *)
let NS_T46A4D_TPL_VALUES = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) t s.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &4 <= ns_l49r_T7 lam h /\ &0 < t /\ t <= ns_l49r_xv Md lam
     ==> ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s =
         ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s / sqrt(&2 * t) /\
         ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t s =
         ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s /\
         ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t s =
         sqrt(&2 * t) * (ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s) /\
         ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t s =
         ns_l49r_k Md (log t) * s +
         ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s *
         ns_l49r_Rb lam Amp c1 c2 (log t - ns_l49r_yps Md lam) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `log t <= ns_l49r_yend Md lam` ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:real`; `ns_l49r_xv Md lam`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[ns_l49r_xv; LOG_EXP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`]
               NS_T46A4D_ET_UT_BEFORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ns_l49r_FT; ns_l49r_UT; NS_T46A4A_FMAP; NS_T46A4A_UMAP] THEN
  REAL_ARITH_TAC);;

(* The power law and k = 0 on [x2, xv]; Rb = 0 up to xps.                    *)
let NS_T46A4D_HOLD_POWER = prove
 (`!Md Pstar lam h t.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     ns_a4d_x2 Md <= t /\ t <= ns_l49r_xv Md lam
     ==> &0 < t /\ ns_l49r_Td Md + &2 <= log t /\ log t <= ns_l49r_yend Md lam /\
         ns_l49r_A Md Pstar lam h (log t) =
         ns_l49r_cpatch Md Pstar lam h * t rpow (--(&1 / &2 + lam)) /\
         ns_l49r_k Md (log t) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `ns_a4d_x2 Md` THEN
    ASM_REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Td Md + &2 <= log t /\ log t <= ns_l49r_yend Md lam`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`ns_a4d_x2 Md`; `t:real`] LOG_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[ns_a4d_x2; LOG_EXP; REAL_EXP_POS_LT];
      MP_TAC(SPECL [`t:real`; `ns_l49r_xv Md lam`] LOG_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[ns_l49r_xv; LOG_EXP]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4D_A_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `log t` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[rpow] THEN REWRITE_TAC[REAL_MUL_SYM];
    MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* The standing parameter conditions of the schedule.                         *)
let ns_a4d_basic = new_definition
 `ns_a4d_basic Md Pstar lam h <=>
    &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
    &4 <= ns_l49r_T7 lam h`;;

(* The main pulse shape as a function of t = y - yps.                        *)
let ns_a4d_g0 = new_definition
 `ns_a4d_g0 lam z = ns_l49r_R0(lam * z)`;;

let NS_T46A4D_RB_SPLIT = prove
 (`!lam (Amp:real->real) (c1:real->real) (c2:real->real) z s.
     ns_l49r_Rb lam Amp c1 c2 z s =
     Amp s * ns_a4d_g0 lam z + c1 s * ns_l49r_b1 lam z + c2 s * ns_l49r_b2 lam z`,
  REWRITE_TAC[ns_l49r_Rb; ns_a4d_g0]);;

let NS_T46A4D_G_DERIVS = prove
 (`!lam z. (ns_a4d_g0 lam has_real_derivative lam * real_derivative ns_l49r_R0 (lam * z))
           (atreal z) /\
           (ns_l49r_b1 lam has_real_derivative
            real_derivative ns_l49r_bump ((z - (&13 / lam - &3)) / (&3 / &10) + &1 / &2) /
            (&3 / &10)) (atreal z) /\
           (ns_l49r_b2 lam has_real_derivative
            real_derivative ns_l49r_bump ((z - (&13 / lam - &1)) / (&3 / &10) + &1 / &2) /
            (&3 / &10)) (atreal z)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_a4d_g0 lam = (\z. ns_l49r_R0(lam * z)) /\
                ns_l49r_b1 lam = (\z. ns_l49r_bump((z - (&13 / lam - &3)) / (&3 / &10) + &1 / &2)) /\
                ns_l49r_b2 lam = (\z. ns_l49r_bump((z - (&13 / lam - &1)) / (&3 / &10) + &1 / &2))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_a4d_g0; ns_l49r_b1; ns_l49r_b2; ns_l49r_bumpc]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  NS_T46A4D_DIFF_TAC [CONJUNCT1 NS_T46A4D_R0_RDERIV; NS_T46A4D_BUMP_RDERIV] THEN
  REAL_ARITH_TAC);;

let NS_T46A4D_G_CONT = prove
 (`!lam z. ns_a4d_g0 lam real_continuous (atreal z) /\
           ns_l49r_b1 lam real_continuous (atreal z) /\
           ns_l49r_b2 lam real_continuous (atreal z)`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
  MESON_TAC[NS_T46A4D_G_DERIVS]);;

(* ========================================================================= *)
(* Fragment f8: the five cumulative integrals of the template pair on       *)
(* [x2, xv] as history values at x2 (with their eta-structure) plus         *)
(* weighted pulse integrals ns_a4d_W with coefficient functions of eta.     *)
(* ========================================================================= *)

let NS_T46A4D_X2_FACTS = prove
 (`!Md Pstar lam h. ns_a4d_basic Md Pstar lam h
     ==> &1 <= ns_a4d_x2 Md /\ ns_a4d_x2 Md < exp(ns_l49r_yps Md lam) /\
         exp(ns_l49r_yps Md lam) <= ns_l49r_xv Md lam /\
         ns_a4d_x2 Md <= ns_l49r_xv Md lam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_a4d_x2; ns_l49r_xv] THEN
  REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE; REAL_EXP_MONO_LT] THEN
  ASM_REAL_ARITH_TAC);;

(* SCHEDULE's integrability for the template pair.                            *)
let NS_T46A4D_TPL_INTEG = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x s.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     &0 <= x /\ abs s < &1 + e
     ==> ns_l49r_integ (ns_l49r_FT Md Pstar lam h a1 a2)
                       (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46L49R_SCHEDULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* A cumulative integral on [0,x], split at a: history part as a combination *)
(* of two reference integrals, and an explicit integrand on [a,x].           *)
let NS_T46A4D_GEN_MOMENT = prove
 (`!(Fs:real->real) G1 G2 b1 b2 (Q:real->real) a x.
     &0 < a /\ a <= x /\ Fs real_integrable_on real_interval[&0,x] /\
     G1 real_integrable_on real_interval[&0,a] /\ G2 real_integrable_on real_interval[&0,a] /\
     (!t. &0 < t /\ t <= a ==> Fs t = b1 * G1 t + b2 * G2 t) /\
     (!t. a <= t /\ t <= x ==> Fs t = Q t)
     ==> real_integral (real_interval[&0,x]) Fs =
         b1 * real_integral (real_interval[&0,a]) G1 +
         b2 * real_integral (real_interval[&0,a]) G2 +
         real_integral (real_interval[a,x]) Q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Fs:real->real`; `&0`; `x:real`; `a:real`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`Fs:real->real`; `G1:real->real`; `G2:real->real`; `b1:real`; `b2:real`;
                 `a:real`] NS_T46A4D_INT_COMB2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `real_integral (real_interval[a,x]) Fs = real_integral (real_interval[a,x]) Q`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_SIMP_TAC[IN_REAL_INTERVAL];
    REAL_ARITH_TAC]);;

(* The combination of the three pulse shapes with coefficients at s.         *)
let NS_T46A4D_RBC_CONT = prove
 (`!lam b0 b1 b2 z. (\z. b0 * ns_a4d_g0 lam z + b1 * ns_l49r_b1 lam z + b2 * ns_l49r_b2 lam z)
                    real_continuous (atreal z)`,
  REPEAT GEN_TAC THEN
  REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC REAL_CONTINUOUS_LMUL) THEN
  REWRITE_TAC[ETA_AX; NS_T46A4D_G_CONT]);;

(* A pulse integral with weight cp t^q and coefficient functions.            *)
let NS_T46A4D_PULSE_INT = prove
 (`!q a c lam b0 b1 b2 K x.
     &0 < a /\ a <= x
     ==> real_integral (real_interval[a,x])
           (\t. K * (t rpow q * (b0 * ns_a4d_g0 lam (log t - c) + b1 * ns_l49r_b1 lam (log t - c) +
                                 b2 * ns_l49r_b2 lam (log t - c)))) =
         K * (b0 * ns_a4d_W q a c (ns_a4d_g0 lam) x + b1 * ns_a4d_W q a c (ns_l49r_b1 lam) x +
              b2 * ns_a4d_W q a c (ns_l49r_b2 lam) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:real`; `a:real`; `c:real`;
                 `\z. b0 * ns_a4d_g0 lam z + b1 * ns_l49r_b1 lam z + b2 * ns_l49r_b2 lam z`;
                 `x:real`] NS_T46A4D_W_INTEGRABLE) THEN
  ASM_REWRITE_TAC[NS_T46A4D_RBC_CONT] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`q:real`; `a:real`; `c:real`; `ns_a4d_g0 lam`; `ns_l49r_b1 lam`;
                 `ns_l49r_b2 lam`; `b0:real`; `b1:real`; `b2:real`; `x:real`]
                NS_T46A4D_W_LINEAR3) THEN
  ASM_REWRITE_TAC[NS_T46A4D_G_CONT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ns_a4d_W]);;

let NS_T46A4D_MOM_M = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x s.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs s < &1 + e
     ==> ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x s =
         s * ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) +
         ns_l49r_f s * ns_l49r_cpatch Md Pstar lam h *
         (Amp s * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                    (ns_a4d_g0 lam) x +
          c1 s * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                    (ns_l49r_b1 lam) x +
          c2 s * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                    (ns_l49r_b2 lam) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_l49r_ampreg]; ALL_TAC] THEN
  UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN
  REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t s`;
    `\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&1)`;
    `\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&1)`; `s:real`; `&0`;
    `\t. (ns_l49r_f s * ns_l49r_cpatch Md Pstar lam h) *
         (t rpow (--(&1 / &2 + lam)) *
          ((Amp:real->real) s * ns_a4d_g0 lam (log t - ns_l49r_yps Md lam) +
           (c1:real->real) s * ns_l49r_b1 lam (log t - ns_l49r_yps Md lam) +
           (c2:real->real) s * ns_l49r_b2 lam (log t - ns_l49r_yps Md lam)))`;
    `ns_a4d_x2 Md`; `x:real`] NS_T46A4D_GEN_MOMENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `x:real`; `s:real`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `ns_a4d_x2 Md`; `&1`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `ns_a4d_x2 Md`; `&1`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `!s'. ns_l49r_Rb lam Amp c1 c2 (log t - ns_l49r_yps Md lam) s' = &0`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC NS_T46A4A_RB_ZERO THEN ASM_REWRITE_TAC[] THEN
        DISJ1_TAC THEN
        MP_TAC(SPECL [`t:real`; `ns_a4d_x2 Md`] LOG_MONO_LE_IMP) THEN
        ASM_REWRITE_TAC[ns_a4d_x2; LOG_EXP] THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`]
                   NS_T46A4D_HOLD_POWER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[NS_T46A4D_RB_SPLIT] THEN REAL_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[GSYM ns_momM]) THEN
    SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4D_PULSE_INT] THEN REAL_ARITH_TAC]);;

(* Power identities on the hold and pulse.                                    *)
let NS_T46A4D_POW_FACTS = prove
 (`!t lam. &0 < t
           ==> sqrt(&2 * t) * t rpow (--(&1 / &2 + lam)) = sqrt(&2) * t rpow (--lam) /\
               sqrt(&2 * t) * t rpow (--(&1 / &2 + lam)) * t rpow (--(&1 / &2 + lam)) =
               sqrt(&2) * t rpow (--(&1 / &2 + &2 * lam)) /\
               t rpow (--(&1 / &2 + lam)) * t rpow (--(&1 / &2 + lam)) =
               t rpow (--(&1 + &2 * lam))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `sqrt(&2 * t) = sqrt(&2) * t rpow (&1 / &2)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[SQRT_MUL; REAL_POS; REAL_LT_IMP_LE; RPOW_SQRT]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
  REPEAT CONJ_TAC THEN REPEAT AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* Linearity of W for four terms.                                             *)
let NS_T46A4D_PULSE_INT4 = prove
 (`!q a c (h0:real->real) (h1:real->real) (h2:real->real) (h3:real->real)
    b0 b1 b2 b3 K x.
     &0 < a /\ a <= x /\ (!z. h0 real_continuous (atreal z)) /\
     (!z. h1 real_continuous (atreal z)) /\ (!z. h2 real_continuous (atreal z)) /\
     (!z. h3 real_continuous (atreal z))
     ==> real_integral (real_interval[a,x])
           (\t. K * (t rpow q * (b0 * h0 (log t - c) + b1 * h1 (log t - c) +
                                 b2 * h2 (log t - c) + b3 * h3 (log t - c)))) =
         K * (b0 * ns_a4d_W q a c h0 x + b1 * ns_a4d_W q a c h1 x +
              b2 * ns_a4d_W q a c h2 x + b3 * ns_a4d_W q a c h3 x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4d_W] THEN
  MAP_EVERY (fun h -> MP_TAC(ISPECL [`q:real`; `a:real`; `c:real`; h; `x:real`]
                                    NS_T46A4D_W_INTEGRABLE))
   [`h0:real->real`; `h1:real->real`; `h2:real->real`; `h3:real->real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t. K * (t rpow q * (b0 * (h0:real->real)(log t - c) + b1 * (h1:real->real)(log t - c) +
                         b2 * (h2:real->real)(log t - c) + b3 * (h3:real->real)(log t - c)))) =
    (\t. ((K * b0) * (t rpow q * h0(log t - c)) + (K * b1) * (t rpow q * h1(log t - c))) +
         ((K * b2) * (t rpow q * h2(log t - c)) + (K * b3) * (t rpow q * h3(log t - c))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_ADD;
               REAL_INTEGRABLE_LMUL] THEN
  REAL_ARITH_TAC);;

let NS_T46A4D_F_VALUES = prove
 (`ns_l49r_f (&0) = &1 /\ ns_l49r_f (&1) = &1 / &2`,
  REWRITE_TAC[ns_l49r_f] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let NS_T46A4D_MOM_I = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x s.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs s < &1 + e
     ==> ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) x s =
         ns_l49r_f s * ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) (ns_a4d_x2 Md) (&0) +
         ns_l49r_f s * (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h) *
         real_integral (real_interval[ns_a4d_x2 Md,x]) (\t. t rpow (--lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_l49r_ampreg]; ALL_TAC] THEN
  UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN
  REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t s`;
    `\t. ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t (&0)`;
    `\t. ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t (&0)`; `ns_l49r_f s`; `&0`;
    `\t. (ns_l49r_f s * (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h)) * t rpow (--lam)`;
    `ns_a4d_x2 Md`; `x:real`] NS_T46A4D_GEN_MOMENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `x:real`; `s:real`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `ns_a4d_x2 Md`; `&0`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `ns_a4d_x2 Md`; `&0`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[NS_T46A4D_F_VALUES] THEN REAL_ARITH_TAC;
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`]
                   NS_T46A4D_HOLD_POWER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(CONJUNCT1(MATCH_MP (SPECL [`t:real`; `lam:real`] NS_T46A4D_POW_FACTS)
                                (ASSUME `&0 < t`))) THEN
      CONV_TAC REAL_RING];
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[GSYM ns_momI]) THEN
    MP_TAC(SPECL [`--lam`; `ns_a4d_x2 Md`; `x:real`] NS_T46A4D_POW_INT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN REAL_ARITH_TAC]);;

let NS_T46A4D_MOM_J = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x s.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs s < &1 + e
     ==> ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 x s =
         (&2 * s * ns_l49r_f s) *
         ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 (ns_a4d_x2 Md) (&1) +
         (ns_l49r_f s pow 2 * (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h pow 2)) *
         (Amp s * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                    (ns_a4d_g0 lam) x +
          c1 s * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                    (ns_l49r_b1 lam) x +
          c2 s * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                    (ns_l49r_b2 lam) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_l49r_ampreg]; ALL_TAC] THEN
  UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN
  REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t s *
         ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t s`;
    `\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&1) *
         ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t (&1)`;
    `\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&1) *
         ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t (&1)`; `&2 * s * ns_l49r_f s`; `&0`;
    `\t. (ns_l49r_f s pow 2 * (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h pow 2)) *
         (t rpow (--(&1 / &2 + &2 * lam)) *
          ((Amp:real->real) s * ns_a4d_g0 lam (log t - ns_l49r_yps Md lam) +
           (c1:real->real) s * ns_l49r_b1 lam (log t - ns_l49r_yps Md lam) +
           (c2:real->real) s * ns_l49r_b2 lam (log t - ns_l49r_yps Md lam)))`;
    `ns_a4d_x2 Md`; `x:real`] NS_T46A4D_GEN_MOMENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `x:real`; `s:real`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `ns_a4d_x2 Md`; `&1`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `ns_a4d_x2 Md`; `&1`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `!s'. ns_l49r_Rb lam Amp c1 c2 (log t - ns_l49r_yps Md lam) s' = &0`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC NS_T46A4A_RB_ZERO THEN ASM_REWRITE_TAC[] THEN
        DISJ1_TAC THEN
        MP_TAC(SPECL [`t:real`; `ns_a4d_x2 Md`] LOG_MONO_LE_IMP) THEN
        ASM_REWRITE_TAC[ns_a4d_x2; LOG_EXP] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[NS_T46A4D_F_VALUES] THEN REAL_ARITH_TAC];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`]
                   NS_T46A4D_HOLD_POWER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[NS_T46A4D_RB_SPLIT] THEN
      MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP (SPECL [`t:real`; `lam:real`] NS_T46A4D_POW_FACTS)
                                (ASSUME `&0 < t`)))) THEN
      CONV_TAC REAL_RING];
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[GSYM ns_momJ]) THEN
    SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4D_PULSE_INT] THEN REAL_ARITH_TAC]);;

(* The three pulse shapes have disjoint supports.                            *)
let NS_T46A4D_SHAPES_DISJOINT = prove
 (`!lam z. &0 < lam /\ lam < &1 / &1000
           ==> ns_a4d_g0 lam z * ns_l49r_b1 lam z = &0 /\
               ns_a4d_g0 lam z * ns_l49r_b2 lam z = &0 /\
               ns_l49r_b1 lam z * ns_l49r_b2 lam z = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&13 / lam - &3`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
  MP_TAC(SPECL [`&13 / lam - &1`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
  REWRITE_TAC[REAL_ARITH `&0 < &3 / &10`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o SPEC `z:real` o CONJUNCT2) THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o SPEC `z:real` o CONJUNCT2) THEN DISCH_TAC THEN
  REWRITE_TAC[ns_a4d_g0; GSYM ns_l49r_b1; GSYM ns_l49r_b2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ns_l49r_b1; GSYM ns_l49r_b2]) THEN
  SUBGOAL_THEN `&13000 < &13 / lam` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&11 / lam <= &13 / lam - &4` ASSUME_TAC THENL
   [SUBGOAL_THEN `&4 <= &2 / lam /\ &13 / lam = &11 / lam + &2 / lam` MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `z <= &13 / lam - &3 - &3 / &10 / &2` THENL
   [ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO] THEN
    ASM_CASES_TAC `z <= &13 / lam - &1 - &3 / &10 / &2` THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_R0(lam * z) = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THENL
   [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 NS_T46A4A_R0)) THEN
    SUBGOAL_THEN `&11 / lam <= z` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&13 / lam - &3 + &3 / &10 / &2 <= z` THEN
  ASM_SIMP_TAC[REAL_MUL_LZERO] THEN
  SUBGOAL_THEN `z <= &13 / lam - &1 - &3 / &10 / &2` (fun th -> ASM_SIMP_TAC[th; REAL_MUL_RZERO]) THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46A4D_RB_SQ = prove
 (`!lam (Amp:real->real) (c1:real->real) (c2:real->real) z s.
     &0 < lam /\ lam < &1 / &1000
     ==> ns_l49r_Rb lam Amp c1 c2 z s pow 2 =
         Amp s pow 2 * ns_a4d_g0 lam z pow 2 + c1 s pow 2 * ns_l49r_b1 lam z pow 2 +
         c2 s pow 2 * ns_l49r_b2 lam z pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46A4D_RB_SPLIT] THEN
  MP_TAC(SPECL [`lam:real`; `z:real`] NS_T46A4D_SHAPES_DISJOINT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING);;

let NS_T46A4D_SQ_CONT = prove
 (`!lam z. (\z. ns_a4d_g0 lam z pow 2) real_continuous (atreal z) /\
           (\z. ns_l49r_b1 lam z pow 2) real_continuous (atreal z) /\
           (\z. ns_l49r_b2 lam z pow 2) real_continuous (atreal z) /\
           (\z:real. &1) real_continuous (atreal z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONST] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_POW THEN
  REWRITE_TAC[ETA_AX; NS_T46A4D_G_CONT]);;

let NS_T46A4D_MOM_S = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x s.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs s < &1 + e
     ==> ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 x s =
         s pow 2 *
         ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 (ns_a4d_x2 Md) (&1) +
         (ns_l49r_f s pow 2 - s pow 2 / &4) *
         ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 (ns_a4d_x2 Md) (&0) +
         (ns_l49r_f s pow 2 * ns_l49r_cpatch Md Pstar lam h pow 2) *
         (Amp s pow 2 * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                          (\z. ns_a4d_g0 lam z pow 2) x +
          c1 s pow 2 * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                          (\z. ns_l49r_b1 lam z pow 2) x +
          c2 s pow 2 * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                          (\z. ns_l49r_b2 lam z pow 2) x +
          --(&1 / &2) * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                          (\z. &1) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_l49r_ampreg]; ALL_TAC] THEN
  UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN
  REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t s pow 2 -
         ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2 / &2`;
    `\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&1) pow 2 -
         ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t (&1) pow 2 / &2`;
    `\t. ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&0) pow 2 -
         ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t (&0) pow 2 / &2`;
    `s pow 2`; `ns_l49r_f s pow 2 - s pow 2 / &4`;
    `\t. (ns_l49r_f s pow 2 * ns_l49r_cpatch Md Pstar lam h pow 2) *
         (t rpow (--(&1 + &2 * lam)) *
          ((Amp:real->real) s pow 2 * ns_a4d_g0 lam (log t - ns_l49r_yps Md lam) pow 2 +
           (c1:real->real) s pow 2 * ns_l49r_b1 lam (log t - ns_l49r_yps Md lam) pow 2 +
           (c2:real->real) s pow 2 * ns_l49r_b2 lam (log t - ns_l49r_yps Md lam) pow 2 +
           --(&1 / &2) * &1))`;
    `ns_a4d_x2 Md`; `x:real`] NS_T46A4D_GEN_MOMENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `x:real`; `s:real`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `ns_a4d_x2 Md`; `&1`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `ns_a4d_x2 Md`; `&0`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ; ns_a4d_basic] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `!s'. ns_l49r_Rb lam Amp c1 c2 (log t - ns_l49r_yps Md lam) s' = &0`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC NS_T46A4A_RB_ZERO THEN ASM_REWRITE_TAC[] THEN
        DISJ1_TAC THEN
        MP_TAC(SPECL [`t:real`; `ns_a4d_x2 Md`] LOG_MONO_LE_IMP) THEN
        ASM_REWRITE_TAC[ns_a4d_x2; LOG_EXP] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[NS_T46A4D_F_VALUES] THEN CONV_TAC REAL_RING];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`]
                   NS_T46A4D_HOLD_POWER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`lam:real`; `Amp:real->real`; `c1:real->real`; `c2:real->real`;
                    `log t - ns_l49r_yps Md lam`; `s:real`] NS_T46A4D_RB_SQ) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP (SPECL [`t:real`; `lam:real`] NS_T46A4D_POW_FACTS)
                                (ASSUME `&0 < t`)))) THEN
      CONV_TAC REAL_RING];
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[GSYM ns_momS]) THEN
    SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`--(&1 + &2 * lam)`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
       `\z. ns_a4d_g0 lam z pow 2`; `\z. ns_l49r_b1 lam z pow 2`;
       `\z. ns_l49r_b2 lam z pow 2`; `\z:real. &1`;
       `(Amp:real->real) s pow 2`; `(c1:real->real) s pow 2`; `(c2:real->real) s pow 2`;
       `--(&1 / &2)`; `ns_l49r_f s pow 2 * ns_l49r_cpatch Md Pstar lam h pow 2`; `x:real`]
      NS_T46A4D_PULSE_INT4)) THEN
    ASM_REWRITE_TAC[NS_T46A4D_SQ_CONT] THEN DISCH_THEN SUBST1_TAC THEN
    REAL_ARITH_TAC]);;

let NS_T46A4D_MOM_CP = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x s.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     &0 <= x /\ x <= ns_l49r_xv Md lam /\ abs s < &1 + e
     ==> ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x s =
         ns_l49r_f s pow 2 * ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_l49r_ampreg]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2`;
    `\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t (&0) pow 2`;
    `\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t (&0) pow 2`;
    `ns_l49r_f s pow 2`; `&0`; `x:real`] NS_T46A4D_INT_COMB2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `x:real`; `&0`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `x:real`; `&0`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN REWRITE_TAC[ns_a4d_basic] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[NS_T46A4D_F_VALUES] THEN REWRITE_TAC[real_div] THEN
      CONV_TAC REAL_RING];
    DISCH_THEN(SUBST1_TAC o REWRITE_RULE[GSYM ns_momCp]) THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f9: partial derivatives at a pulse point from explicit formulas: *)
(* eta-partials (formula valid near eta) and X-partials (formula valid on a *)
(* left neighbourhood [a, x]), for maps smooth on an open set.               *)
(* ========================================================================= *)

let NS_T46A4D_PETA_FROM = prove
 (`!V (G:real^2->real^1) x eta (g:real->real) D d.
     open V /\ smooth_map_on V G /\ vector[x;eta] IN V /\ &0 < d /\
     (!s. abs(s - eta) < d ==> ns_pv G x s = g s) /\ (g has_real_derivative D) (atreal eta)
     ==> ns_peta G x eta = D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`\s. ns_pv (G:real^2->real^1) x s`; `eta:real`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`g:real->real`; `d:real`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_T46A4D_DETA_FROM = prove
 (`!V (m:real->real->real) x eta (g:real->real) D d.
     open V /\ smooth_map_on V (ns_bp_mmap m) /\ vector[x;eta] IN V /\ &0 < d /\
     (!s. abs(s - eta) < d ==> m x s = g s) /\ (g has_real_derivative D) (atreal eta)
     ==> ns_bp_deta m x eta = D`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46MF_DETA_EQ] THEN
  MATCH_MP_TAC NS_T46A4D_PETA_FROM THEN
  MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `g:real->real`; `d:real`] THEN
  ASM_REWRITE_TAC[ns_pv; ns_bp_mmap; VECTOR_2; LIFT_DROP]);;

let NS_T46A4D_PX_FROM = prove
 (`!V (G:real^2->real^1) x eta (g:real->real) D a.
     open V /\ smooth_map_on V G /\ vector[x;eta] IN V /\ a < x /\
     (!t. a <= t /\ t <= x ==> ns_pv G t eta = g t) /\ (g has_real_derivative D) (atreal x)
     ==> ns_pX G x eta = D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_REAL_DERIVATIVE_UNIQUE_WITHIN THEN
  MAP_EVERY EXISTS_TAC [`\t. ns_pv (G:real^2->real^1) t eta`; `real_interval[a,x]`;
                        `x:real`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`real_interval[a,x]`; `x:real`] TRIVIAL_LIMIT_WITHIN_REALINTERVAL) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_REAL_INTERVAL; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `a:real`) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`g:real->real`; `&1`] THEN
    REWRITE_TAC[REAL_LT_01; IN_REAL_INTERVAL] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ASM_REWRITE_TAC[]]]);;

(* REAL_DIFF_TAC with extra derivative facts at the point of the goal (as   *)
(* (f has_real_derivative f') (atreal x)), used in eta-expanded form.        *)
let NS_T46A4D_ETA_DERIV th =
  let tm = concl th in
  let (rtor, net) = dest_comb tm in
  let (r2, f') = dest_comb rtor in
  let (hrd, f) = dest_comb r2 in
  let ty = fst(dest_fun_ty(type_of f)) in
  let v = variant (frees tm) (mk_var("x", ty)) in
  let ef = mk_abs(v, mk_comb(f, v)) in
  let eq = ETA_CONV ef in
  EQ_MP (SYM(AP_THM (AP_THM (AP_TERM hrd eq) f') net)) th;;

let NS_T46A4D_DIFF_TAC_PT ths : tactic = fun g ->
  let save = !real_differentiation_theorems in
  real_differentiation_theorems := (map NS_T46A4D_ETA_DERIV ths) @ save;
  let res = try (REAL_DIFF_TAC THEN REWRITE_TAC ths) g
            with e -> (real_differentiation_theorems := save; raise e) in
  real_differentiation_theorems := save; res;;

(* The eta-derivative of f is NS_T46A4T_F_DERIV of ns_t46_a4tools.ml.       *)

let NS_T46A4D_PI0_SMOOTH = prove
 (`!Md Pstar lam h. smooth_map_on (:real^1) (lift o ns_l49r_Pi0 Md Pstar lam h o drop)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[o_DEF; ns_l49r_Pi0] THEN
  REWRITE_TAC[real_div] THEN
  MATCH_MP_TAC NS_T46A4A_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
  MATCH_MP_TAC NS_T46A4A_SL_NEG THEN REWRITE_TAC[OPEN_UNIV] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(ns_l49r_f(drop x)))` ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1 NS_T46A4A_F) THEN REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC NS_T46A4A_SL_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC) THEN
  REPEAT(MATCH_MP_TAC NS_T46A4A_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
         TRY CONJ_TAC) THEN
  TRY(MATCH_MP_TAC NS_T46A4A_SL_POW THEN REWRITE_TAC[OPEN_UNIV]) THEN
  ASM_REWRITE_TAC[NS_T46A4A_SL_CONST]);;

let NS_T46A4D_PI0_DERIV = prove
 (`!Md Pstar lam h eta.
     (ns_l49r_Pi0 Md Pstar lam h has_real_derivative
      --((&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) *
         (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) +
         ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
         (--(&2 * eta) * ns_l49r_f eta pow 2)) / &2) (atreal eta)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_l49r_Pi0 Md Pstar lam h =
     (\s. --((&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) *
             ns_l49r_f s pow 2 +
             ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
             ns_l49r_f s +
             ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)) / &2)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_Pi0]; ALL_TAC] THEN
  NS_T46A4D_DIFF_TAC [NS_T46A4T_F_DERIV] THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC);;

let NS_T46A4D_TPL_SMOOTH = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2
     ==> open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} /\ &0 < e /\
         ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
           (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_T46A4A_OPEN_STRIPS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ns_l49r_ampreg]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46L49R_SCHEDULE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let NS_T46A4D_IN_STRIP = prove
 (`!x eta e. &0 < x /\ abs eta <= &1 /\ &0 < e
             ==> vector[x;eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`,
  REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC);;

let NS_T46A4D_DETA_M = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta Ad c1d c2d.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1 /\
     (Amp has_real_derivative Ad) (atreal eta) /\ (c1 has_real_derivative c1d) (atreal eta) /\
     (c2 has_real_derivative c2d) (atreal eta)
     ==> ns_bp_deta (ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)) x eta =
         ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) +
         (--(&2 * eta) * ns_l49r_f eta pow 2) * ns_l49r_cpatch Md Pstar lam h *
         (Amp eta * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                      (ns_a4d_g0 lam) x +
          c1 eta * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                      (ns_l49r_b1 lam) x +
          c2 eta * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                      (ns_l49r_b2 lam) x) +
         ns_l49r_f eta * ns_l49r_cpatch Md Pstar lam h *
         (Ad * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                 (ns_a4d_g0 lam) x +
          c1d * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                 (ns_l49r_b1 lam) x +
          c2d * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                 (ns_l49r_b2 lam) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46A4D_TPL_SMOOTH) THEN
  ASM_REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4D_DETA_FROM THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
  EXISTS_TAC `\s. s * ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) +
         ns_l49r_f s * ns_l49r_cpatch Md Pstar lam h *
         ((Amp:real->real) s * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                    (ns_a4d_g0 lam) x +
          (c1:real->real) s * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                    (ns_l49r_b1 lam) x +
          (c2:real->real) s * ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                    (ns_l49r_b2 lam) x)` THEN
  EXISTS_TAC `(&1 + e) - abs eta` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_IN_STRIP THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4D_MOM_M THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `eta:real` NS_T46A4T_F_DERIV) THEN DISCH_TAC THEN
    NS_T46A4D_DIFF_TAC_PT [ASSUME `((Amp:real->real) has_real_derivative Ad) (atreal eta)`;
                           ASSUME `((c1:real->real) has_real_derivative c1d) (atreal eta)`;
                           ASSUME `((c2:real->real) has_real_derivative c2d) (atreal eta)`;
                           ASSUME `(ns_l49r_f has_real_derivative
                                    --(&2 * eta) * ns_l49r_f eta pow 2) (atreal eta)`] THEN
    REAL_ARITH_TAC]);;

let NS_T46A4D_DETA_I = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta Ad c1d c2d.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1 /\
     (Amp has_real_derivative Ad) (atreal eta) /\ (c1 has_real_derivative c1d) (atreal eta) /\
     (c2 has_real_derivative c2d) (atreal eta)
     ==> ns_bp_deta (ns_momI (ns_l49r_FT Md Pstar lam h a1 a2)) x eta =
         (--(&2 * eta) * ns_l49r_f eta pow 2) * ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) (ns_a4d_x2 Md) (&0) + (--(&2 * eta) * ns_l49r_f eta pow 2) * (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h) * real_integral (real_interval[ns_a4d_x2 Md,x]) (\t. t rpow (--lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46A4D_TPL_SMOOTH) THEN
  ASM_REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4D_DETA_FROM THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
  EXISTS_TAC `\s. ns_l49r_f s * ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) (ns_a4d_x2 Md) (&0) + ns_l49r_f s * (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h) * real_integral (real_interval[ns_a4d_x2 Md,x]) (\t. t rpow (--lam))` THEN
  EXISTS_TAC `(&1 + e) - abs eta` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_IN_STRIP THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4D_MOM_I THEN
    MAP_EVERY EXISTS_TAC [`Amp:real->real`; `c1:real->real`; `c2:real->real`; `e:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `eta:real` NS_T46A4T_F_DERIV) THEN DISCH_TAC THEN
    NS_T46A4D_DIFF_TAC_PT [ASSUME `((Amp:real->real) has_real_derivative Ad) (atreal eta)`;
                           ASSUME `((c1:real->real) has_real_derivative c1d) (atreal eta)`;
                           ASSUME `((c2:real->real) has_real_derivative c2d) (atreal eta)`;
                           ASSUME `(ns_l49r_f has_real_derivative
                                    --(&2 * eta) * ns_l49r_f eta pow 2) (atreal eta)`] THEN
    CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN REWRITE_TAC[REAL_POW_1] THEN
    REAL_ARITH_TAC]);;

let NS_T46A4D_DETA_J = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta Ad c1d c2d.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1 /\
     (Amp has_real_derivative Ad) (atreal eta) /\ (c1 has_real_derivative c1d) (atreal eta) /\
     (c2 has_real_derivative c2d) (atreal eta)
     ==> ns_bp_deta (ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)) x eta =
         (&2 * ns_l49r_f eta + &2 * eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) * ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) +
         (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) * (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h pow 2) *
         (Amp eta * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_a4d_g0 lam) x + c1 eta * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_l49r_b1 lam) x + c2 eta * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_l49r_b2 lam) x) +
         ns_l49r_f eta pow 2 * (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h pow 2) *
         (Ad * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_a4d_g0 lam) x + c1d * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_l49r_b1 lam) x + c2d * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_l49r_b2 lam) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46A4D_TPL_SMOOTH) THEN
  ASM_REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4D_DETA_FROM THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
  EXISTS_TAC `\s. (&2 * s * ns_l49r_f s) * ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) + (ns_l49r_f s pow 2 * (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h pow 2)) * ((Amp:real->real) s * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_a4d_g0 lam) x + (c1:real->real) s * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_l49r_b1 lam) x + (c2:real->real) s * ns_a4d_W (--(&1 / &2 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_l49r_b2 lam) x)` THEN
  EXISTS_TAC `(&1 + e) - abs eta` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_IN_STRIP THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4D_MOM_J THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `eta:real` NS_T46A4T_F_DERIV) THEN DISCH_TAC THEN
    NS_T46A4D_DIFF_TAC_PT [ASSUME `((Amp:real->real) has_real_derivative Ad) (atreal eta)`;
                           ASSUME `((c1:real->real) has_real_derivative c1d) (atreal eta)`;
                           ASSUME `((c2:real->real) has_real_derivative c2d) (atreal eta)`;
                           ASSUME `(ns_l49r_f has_real_derivative
                                    --(&2 * eta) * ns_l49r_f eta pow 2) (atreal eta)`] THEN
    CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN REWRITE_TAC[REAL_POW_1] THEN
    REAL_ARITH_TAC]);;

let NS_T46A4D_DETA_S = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta Ad c1d c2d.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1 /\
     (Amp has_real_derivative Ad) (atreal eta) /\ (c1 has_real_derivative c1d) (atreal eta) /\
     (c2 has_real_derivative c2d) (atreal eta)
     ==> ns_bp_deta (ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)) x eta =
         (&2 * eta) * ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) +
         (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2) - eta / &2) * ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&0) +
         (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) * ns_l49r_cpatch Md Pstar lam h pow 2 *
         (Amp eta pow 2 * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_a4d_g0 lam z pow 2) x + c1 eta pow 2 * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_l49r_b1 lam z pow 2) x + c2 eta pow 2 * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_l49r_b2 lam z pow 2) x + --(&1 / &2) * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. &1) x) +
         ns_l49r_f eta pow 2 * ns_l49r_cpatch Md Pstar lam h pow 2 *
         (&2 * Amp eta * Ad * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_a4d_g0 lam z pow 2) x + &2 * c1 eta * c1d * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_l49r_b1 lam z pow 2) x + &2 * c2 eta * c2d * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_l49r_b2 lam z pow 2) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46A4D_TPL_SMOOTH) THEN
  ASM_REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4D_DETA_FROM THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
  EXISTS_TAC `\s. s pow 2 * ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) + (ns_l49r_f s pow 2 - s pow 2 / &4) * ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&0) + (ns_l49r_f s pow 2 * ns_l49r_cpatch Md Pstar lam h pow 2) * ((Amp:real->real) s pow 2 * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_a4d_g0 lam z pow 2) x + (c1:real->real) s pow 2 * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_l49r_b1 lam z pow 2) x + (c2:real->real) s pow 2 * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_l49r_b2 lam z pow 2) x + --(&1 / &2) * ns_a4d_W (--(&1 + &2 * lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. &1) x)` THEN
  EXISTS_TAC `(&1 + e) - abs eta` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_IN_STRIP THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4D_MOM_S THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `eta:real` NS_T46A4T_F_DERIV) THEN DISCH_TAC THEN
    NS_T46A4D_DIFF_TAC_PT [ASSUME `((Amp:real->real) has_real_derivative Ad) (atreal eta)`;
                           ASSUME `((c1:real->real) has_real_derivative c1d) (atreal eta)`;
                           ASSUME `((c2:real->real) has_real_derivative c2d) (atreal eta)`;
                           ASSUME `(ns_l49r_f has_real_derivative
                                    --(&2 * eta) * ns_l49r_f eta pow 2) (atreal eta)`] THEN
    CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN REWRITE_TAC[REAL_POW_1] THEN
    REAL_ARITH_TAC]);;

let NS_T46A4D_PRESS_PT = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     &0 < x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1
     ==> ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_FT Md Pstar lam h a1 a2)) x eta =
         ns_l49r_Pi0 Md Pstar lam h eta +
         ns_l49r_f eta pow 2 * ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x (&0) /\
         ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_FT Md Pstar lam h a1 a2)) x eta =
         --((&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) *
            (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) +
            ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
            (--(&2 * eta) * ns_l49r_f eta pow 2)) / &2 +
         (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) *
         ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46A4D_TPL_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. abs s < &1 + e
                    ==> ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                           (ns_l49r_FT Md Pstar lam h a1 a2)) x s =
                        ns_l49r_Pi0 Md Pstar lam h s +
                        ns_l49r_f s pow 2 * ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x (&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv; ns_bp_press; VECTOR_2; LIFT_DROP] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC NS_T46A4D_MOM_CP THEN
    MAP_EVERY EXISTS_TAC [`Amp:real->real`; `c1:real->real`; `c2:real->real`; `e:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4D_PETA_FROM THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
  EXISTS_TAC `\s. ns_l49r_Pi0 Md Pstar lam h s +
                  ns_l49r_f s pow 2 * ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x (&0)` THEN
  EXISTS_TAC `(&1 + e) - abs eta` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`;
                   `ns_l49r_FT Md Pstar lam h a1 a2`;
                   `ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2`;
                   `ns_l49r_Pi0 Md Pstar lam h`; `x:real`; `eta:real`] NS_T46MF_PRESS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SET_TAC[];
        MAP_EVERY X_GEN_TAC [`x':real`; `e':real`] THEN
        REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN STRIP_TAC THEN
        MATCH_MP_TAC NS_T46A4D_TPL_INTEG THEN EXISTS_TAC `e:real` THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_T46A4A_SL_COMPU THEN
        ASM_REWRITE_TAC[NS_T46A4D_PI0_SMOOTH] THEN
        MATCH_MP_TAC NS_T46A4A_SL_COORD THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_T46A4D_IN_STRIP THEN ASM_REAL_ARITH_TAC];
      SIMP_TAC[]];
    MATCH_MP_TAC NS_T46A4D_IN_STRIP THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`]
                 NS_T46A4D_PI0_DERIV) THEN DISCH_TAC THEN
    MP_TAC(SPEC `eta:real` NS_T46A4T_F_DERIV) THEN DISCH_TAC THEN
    NS_T46A4D_DIFF_TAC_PT
     [ASSUME `(ns_l49r_f has_real_derivative --(&2 * eta) * ns_l49r_f eta pow 2) (atreal eta)`;
      ASSUME `(ns_l49r_Pi0 Md Pstar lam h has_real_derivative
               --((&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) *
                  (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) +
                  ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
                  (--(&2 * eta) * ns_l49r_f eta pow 2)) / &2) (atreal eta)`] THEN
    CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN REWRITE_TAC[REAL_POW_1] THEN
    REAL_ARITH_TAC]);;

(* The template F on [x2, xv] as a power of t.                               *)
let NS_T46A4D_FT_POWER = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) t eta.
     ns_a4d_basic Md Pstar lam h /\ ns_a4d_x2 Md <= t /\ t <= ns_l49r_xv Md lam
     ==> ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t eta =
         (ns_l49r_cpatch Md Pstar lam h * ns_l49r_f eta / sqrt(&2)) * t rpow (--(&1 + lam))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`]
               NS_T46A4D_HOLD_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `(\z:real. &0)`;
                 `(\z:real. &0)`; `(\z:real. &0)`; `a1:real->real`; `a2:real->real`;
                 `t:real`] NS_T46A4D_TPL_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `sqrt(&2 * t) = sqrt(&2) * t rpow (&1 / &2)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[SQRT_MUL; REAL_POS; REAL_LT_IMP_LE; RPOW_SQRT]; ALL_TAC] THEN
  SUBGOAL_THEN `t rpow (--(&1 + lam)) = t rpow (--(&1 / &2 + lam)) / t rpow (&1 / &2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_SUB] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t rpow (&1 / &2) /\ &0 < sqrt(&2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; SQRT_POS_LT; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < t rpow (&1 / &2)` THEN UNDISCH_TAC `&0 < sqrt(&2)` THEN
  CONV_TAC REAL_FIELD);;

let NS_T46A4D_DERIV_EQ_IMP = prove
 (`!f f' g' net. (f has_real_derivative f') net ==> f' = g' ==> (f has_real_derivative g') net`,
  MESON_TAC[]);;

let NS_T46A4D_PX_PT = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md < x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1
     ==> ns_pX (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
         --(&1 + lam) * ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) x eta / x /\
         ns_pX (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta =
         (ns_l49r_cpatch Md Pstar lam h * ns_l49r_f eta) *
         (x rpow (--(&1 / &2 + lam) - &1) *
          (--(&1 / &2 + lam) * ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta +
           ns_a4d_rbt lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46A4D_TPL_SMOOTH) THEN
  ASM_REWRITE_TAC[ns_bp_msmooth] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vector[x;eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_IN_STRIP THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_PX_FROM THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
    EXISTS_TAC `\t. (ns_l49r_cpatch Md Pstar lam h * ns_l49r_f eta / sqrt(&2)) *
                    t rpow (--(&1 + lam))` THEN
    EXISTS_TAC `ns_a4d_x2 Md` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46A4D_FT_POWER THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                   `a2:real->real`; `x:real`; `eta:real`] NS_T46A4D_FT_POWER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`x:real`; `--(&1 + lam)`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ns_l49r_cpatch Md Pstar lam h * ns_l49r_f eta / sqrt(&2)` o
               MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46A4D_DERIV_EQ_IMP o BETA_RULE) THEN
    MP_TAC(SPECL [`x:real`; `--(&1 + lam)`] NS_T46A4D_RPOW_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC NS_T46A4D_PX_FROM THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN
    EXISTS_TAC `\t. (ns_l49r_cpatch Md Pstar lam h * ns_l49r_f eta) *
                    (t rpow (--(&1 / &2 + lam)) *
                     ns_l49r_Rb lam Amp c1 c2 (log t - ns_l49r_yps Md lam) eta)` THEN
    EXISTS_TAC `ns_a4d_x2 Md` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN REWRITE_TAC[ns_a4d_basic] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `t <= ns_l49r_xv Md lam` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`]
                   NS_T46A4D_HOLD_POWER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `t:real`] NS_T46A4D_TPL_VALUES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`--(&1 / &2 + lam)`; `ns_l49r_yps Md lam`;
                   `\z. ns_l49r_Rb lam Amp c1 c2 z eta`;
                   `\z. ns_a4d_rbt lam Amp c1 c2 z eta`; `x:real`] NS_T46A4D_W_DERIV) THEN
    ASM_REWRITE_TAC[NS_T46A4D_RB_DERIV] THEN
    DISCH_THEN(MP_TAC o SPEC `ns_l49r_cpatch Md Pstar lam h * ns_l49r_f eta` o
               MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP NS_T46A4D_DERIV_EQ_IMP o BETA_RULE) THEN REFL_TAC]);;

(* ========================================================================= *)
(* Fragment f10: the abstract cone arithmetic on the pulse (pure reals).    *)
(* With beta = 1/2 - lam, D = 1/2 - h, q = lam - h + c (c the geometric     *)
(* term 2 D eta^2 / (1 + eta^2) >= (49/100) eta^2):                          *)
(*   N = -Rb + (D + c) u + e1,  Q = q / (1 - lam) + e2,  beta u + v = Rb,   *)
(* v <= ((6/5) lam + lam^2) / beta, |v| <= K lam / beta, |rbt| <= K lam,    *)
(* rbt <= (6/5) lam + lam^2, -lam^2 <= Rb <= 14, |e1| <= eps (lam + eta^2), *)
(* |e2| <= eps lam give w = N / Q >= 2 Rb - 2.402 - eps W1 (Rb >= 0), and  *)
(* the two strict cone margins of (A.24) for a = 2 + 2 lam,                  *)
(* bs = -(1 + 2 lam) Rb + 2 rbt.                                             *)
(* ========================================================================= *)

let NS_T46A4D_ABS_Q = prove
 (`!lam h c eta e2 Q eps.
     &0 < lam /\ lam <= &1 / &1000000 /\ &0 < h /\ h <= lam pow 2 /\
     &0 <= c /\ c <= &1 / &2 /\ &49 / &100 * eta pow 2 <= c /\
     Q = (lam - h + c) / (&1 - lam) + e2 /\ abs e2 <= eps * lam /\
     &0 <= eps /\ eps <= &1 / &100
     ==> (lam - h + c) / &2 <= Q /\ lam / &4 <= Q /\
         &49 / &100 * (lam + eta pow 2) <= lam - h + c /\
         &999999 / &1000000 * lam <= lam - h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lam pow 2 <= lam / &1000000` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC(REAL_ARITH `lam * lam <= lam * (&1 / &1000000) ==> lam * lam <= lam / &1000000`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `lam - h + c <= (lam - h + c) / (&1 - lam)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `lam <= &1 / &1000000 ==> &0 < &1 - lam`] THEN
    SUBGOAL_THEN `&0 <= (lam - h + c) * lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `eps * lam <= lam / &100` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `eps * lam <= (&1 / &100) * lam ==> eps * lam <= lam / &100`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* The algebraic decomposition N = Q w0 + (e1 - e2 w0).                       *)
let NS_T46A4D_ABS_ID = prove
 (`!be q lam Rb u v N Q e1 e2 Dc.
     &0 < be /\ &0 < q /\ lam < &1 /\ be * u + v = Rb /\ Dc - be = q /\
     N = --Rb + Dc * u + e1 /\ Q = q / (&1 - lam) + e2
     ==> N = Q * ((&1 - lam) * (Rb / be - Dc * v / (be * q))) +
             (e1 - e2 * ((&1 - lam) * (Rb / be - Dc * v / (be * q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `u = (Rb - v) / be` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&0 < be` THEN UNDISCH_TAC `be * u + v = Rb` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `Dc = q + be` SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(be = &0) /\ ~(q = &0) /\ ~(&1 - lam = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

let NS_T46A4D_ABS_X = prove
 (`!lam h c v K.
     &0 < lam /\ lam <= &1 / &1000000 /\ &0 < h /\ h <= lam pow 2 /\
     &0 <= c /\ c <= &1 / &2 /\ &1 <= K /\
     v <= (&6 / &5 * lam + lam pow 2) / (&1 / &2 - lam) /\
     abs v <= K * lam / (&1 / &2 - lam)
     ==> (&1 / &2 - h + c) * v / ((&1 / &2 - lam) * (lam - h + c)) <= &24001 / &10000 /\
         abs((&1 / &2 - h + c) * v / ((&1 / &2 - lam) * (lam - h + c))) <= &5 * K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lam pow 2 <= lam / &1000000` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC(REAL_ARITH `lam * lam <= lam * (&1 / &1000000) ==> lam * lam <= lam / &1000000`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 / &2 - lam /\ &0 < lam - h + c /\ &999999 / &1000000 * lam <= lam - h`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `be = &1 / &2 - lam` THEN
  SUBGOAL_THEN `&249999 / &1000000 <= be * be /\ be <= &1 / &2 /\ &499999 / &1000000 <= be`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(b /\ c) /\ (b /\ c ==> a) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [EXPAND_TAC "be" THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&499999 / &1000000) * (&499999 / &1000000)` THEN
    CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < be * (lam - h + c)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a * v / z = (a * v) / z`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    ASM_CASES_TAC `v <= &0` THENL
     [SUBGOAL_THEN `(&1 / &2 - h + c) * v <= &0` MP_TAC THENL
       [REWRITE_TAC[REAL_ARITH `a * v <= &0 <=> &0 <= a * --v`] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= &24001 / &10000 * be * (lam - h + c)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 / &2 - h + c) * v <=
                  ((&1 / &2 - h + c) * (&6 / &5 * lam + lam pow 2)) / be` MP_TAC THENL
     [REWRITE_TAC[GSYM(REAL_ARITH `a * v / z = (a * v) / z`)] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&499999 / &1000000 <= be ==> &0 < be`] THEN
    SUBGOAL_THEN `(&249999 / &1000000) * (&999999 / &1000000 * lam) <= (be * be) * (lam - h) /\
                  (&249999 / &1000000) * c <= (be * be) * c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `c * (&6 / &5 * lam + lam pow 2) <= c * (&1 / &10000)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= h * (&6 / &5 * lam + lam pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(&249999 / &1000000) * (&999999 / &1000000 * lam) <= (be * be) * (lam - h)` THEN
    UNDISCH_TAC `(&249999 / &1000000) * c <= (be * be) * c` THEN
    UNDISCH_TAC `lam pow 2 <= lam / &1000000` THEN UNDISCH_TAC `&0 <= c` THEN
    UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_ARITH `&0 < x /\ &0 < y ==> abs x * abs y = x * y`;
               REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `abs(&1 / &2 - h + c) <= &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&1 / &2 - h + c) * abs v <= K * lam / be` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * abs v` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ASM_REWRITE_TAC[REAL_MUL_LID]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  REWRITE_TAC[REAL_ARITH `a * v / z = (a * v) / z`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&499999 / &1000000 <= be ==> &0 < be`] THEN
  SUBGOAL_THEN `(&5 * K) * ((&249999 / &1000000) * (&999999 / &1000000 * lam)) <=
                (&5 * K) * ((be * be) * (lam - h + c))` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K * lam` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46A4D_ABS_W = prove
 (`!lam h c eta Rb u v N Q e1 e2 K eps.
     &0 < lam /\ lam <= &1 / &1000000 /\ &0 < h /\ h <= lam pow 2 /\
     &0 <= c /\ c <= &1 / &2 /\ &49 / &100 * eta pow 2 <= c /\
     &1 <= K /\ &0 <= eps /\ eps <= &1 / &100 /\
     --(lam pow 2) <= Rb /\ Rb <= &14 /\
     (&1 / &2 - lam) * u + v = Rb /\
     v <= (&6 / &5 * lam + lam pow 2) / (&1 / &2 - lam) /\
     abs v <= K * lam / (&1 / &2 - lam) /\
     N = --Rb + (&1 / &2 - h + c) * u + e1 /\ abs e1 <= eps * (lam + eta pow 2) /\
     Q = (lam - h + c) / (&1 - lam) + e2 /\ abs e2 <= eps * lam
     ==> lam / &4 <= Q /\
         ?w0. abs w0 <= &29 + &5 * K /\
              abs(N / Q - w0) <= eps * (&5 + &3 * (&29 + &5 * K)) /\
              (&0 <= Rb ==> &2 * Rb - &24001 / &10000 <= w0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lam pow 2 <= lam / &1000000` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC(REAL_ARITH `lam * lam <= lam * (&1 / &1000000) ==> lam * lam <= lam / &1000000`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`; `c:real`; `eta:real`; `e2:real`; `Q:real`; `eps:real`]
               NS_T46A4D_ABS_Q) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`; `c:real`; `v:real`; `K:real`] NS_T46A4D_ABS_X) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `X = (&1 / &2 - h + c) * v / ((&1 / &2 - lam) * (lam - h + c))` THEN
  EXISTS_TAC `(&1 - lam) * (Rb / (&1 / &2 - lam) - X)` THEN
  SUBGOAL_THEN `&0 < Q /\ &0 < &1 / &2 - lam /\ &0 < lam - h + c` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(Rb / (&1 / &2 - lam)) <= &28001 / &1000` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&1 - lam) * (Rb / (&1 / &2 - lam) - X)) <= &29 + &5 * K` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 * (&28001 / &1000 + &5 * K)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `N = Q * ((&1 - lam) * (Rb / (&1 / &2 - lam) - X)) +
                    (e1 - e2 * ((&1 - lam) * (Rb / (&1 / &2 - lam) - X)))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1 / &2 - lam`; `lam - h + c`; `lam:real`; `Rb:real`; `u:real`; `v:real`;
                  `N:real`; `Q:real`; `e1:real`; `e2:real`; `&1 / &2 - h + c`] NS_T46A4D_ABS_ID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(&1 / &2 - h + c) * v / ((&1 / &2 - lam) * (lam - h + c)) = X`];
    ALL_TAC] THEN
  ABBREV_TAC `w0 = (&1 - lam) * (Rb / (&1 / &2 - lam) - X)` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `N / Q - w0 = (e1 - e2 * w0) / Q` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Q` THEN UNDISCH_TAC `N = Q * w0 + (e1 - e2 * w0)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < Q` THEN
    SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `abs(e2 * w0) <= (eps * lam) * (&29 + &5 * K)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&5 + &3 * (&29 + &5 * K)) * ((lam - h + c) / &2) <=
                  (&5 + &3 * (&29 + &5 * K)) * Q` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&29 + &5 * K) * (&999999 / &1000000 * lam) <= (&29 + &5 * K) * (lam - h + c)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(lam + eta pow 2) + lam * (&29 + &5 * K) <= (&5 + &3 * (&29 + &5 * K)) * Q`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(&5 + &3 * (&29 + &5 * K)) * ((lam - h + c) / &2) <=
                   (&5 + &3 * (&29 + &5 * K)) * Q` THEN
      UNDISCH_TAC `(&29 + &5 * K) * (&999999 / &1000000 * lam) <= (&29 + &5 * K) * (lam - h + c)` THEN
      UNDISCH_TAC `&49 / &100 * (lam + eta pow 2) <= lam - h + c` THEN
      SUBGOAL_THEN `&0 <= K * lam` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN
      UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `&1 <= K` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `eps * ((lam + eta pow 2) + lam * (&29 + &5 * K)) <=
                  eps * ((&5 + &3 * (&29 + &5 * K)) * Q)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `abs(e2 * w0) <= (eps * lam) * (&29 + &5 * K)` THEN
    UNDISCH_TAC `abs e1 <= eps * (lam + eta pow 2)` THEN REAL_ARITH_TAC;
    DISCH_TAC THEN EXPAND_TAC "w0" THEN
    SUBGOAL_THEN `&2 * Rb <= (&1 - lam) * (Rb / (&1 / &2 - lam))` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ARITH `a * b / c = (a * b) / c`] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      SUBGOAL_THEN `&0 <= Rb * lam` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 - lam) * X <= &24001 / &10000` ASSUME_TAC THENL
     [ASM_CASES_TAC `&0 <= X` THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * X` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        SUBGOAL_THEN `&0 <= (&1 - lam) * --X` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
      ALL_TAC] THEN
    UNDISCH_TAC `&2 * Rb <= (&1 - lam) * (Rb / (&1 / &2 - lam))` THEN
    UNDISCH_TAC `(&1 - lam) * X <= &24001 / &10000` THEN REAL_ARITH_TAC]);;

(* The two cone margins from bounds on w and Rb (pure reals).                *)
let NS_T46A4D_CONE_MARGINS = prove
 (`!lam K Rb rbt w.
     &0 < lam /\ lam <= &1 / &1000000 /\ &1 <= K /\
     lam * (&31 + &5 * K) pow 2 <= &1 / &10000 /\
     --(lam pow 2) <= Rb /\ Rb <= &14 /\ abs rbt <= K * lam /\
     abs w <= &30 + &5 * K /\ (&0 <= Rb ==> &2 * Rb - &24002 / &10000 <= w)
     ==> (--(&1 + &2 * lam) * Rb + &2 * rbt) * w <= &73 / &100 /\
         &2 * (--(&1 + &2 * lam) * Rb + &2 * rbt) * w +
         (--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / (&2 + &2 * lam) +
         ((&2 + &2 * lam) - &2) * w pow 2 <= &19 / &10`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lam pow 2 <= lam / &1000000` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC(REAL_ARITH `lam * lam <= lam * (&1 / &1000000) ==> lam * lam <= lam / &1000000`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `lam * (&30 + &5 * K) <= &1 / &10000 /\ lam * (&30 + &5 * K) pow 2 <= &1 / &10000 /\
                (K * lam) * (&30 + &5 * K) <= &1 / &10000 /\ K * lam <= &1 / &100000`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= K * K` ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
                                                ALL_TAC] THEN
    SUBGOAL_THEN `lam * (&30 + &5 * K) <= lam * (&31 + &5 * K) pow 2 /\
                  lam * (&30 + &5 * K) pow 2 <= lam * (&31 + &5 * K) pow 2 /\
                  lam * (K * (&30 + &5 * K)) <= lam * (&31 + &5 * K) pow 2 /\
                  lam * (&10 * K) <= lam * (&31 + &5 * K) pow 2`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(rbt * w) <= (K * lam) * (&30 + &5 * K)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `w pow 2 <= (&30 + &5 * K) pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs w pow 2 <= (&30 + &5 * K) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[REAL_POW2_ABS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `lam * w pow 2 <= lam * (&30 + &5 * K) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / (&2 + &2 * lam) <=
                (--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / &2` ASSUME_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2]; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= Rb` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `((&1 + &2 * lam) * Rb) * (&2 * Rb - &24002 / &10000) <=
                  ((&1 + &2 * lam) * Rb) * w` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + &2 * lam) * (&24002 / &10000 * Rb - &2 * Rb pow 2) <=
                  (&1 + &2 * lam) * (&72013 / &100000)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `Rb - &60005 / &100000` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `((&1 + &2 * lam) * Rb) * (&2 * Rb - &24002 / &10000) <=
                   ((&1 + &2 * lam) * Rb) * w` THEN
      UNDISCH_TAC `(&1 + &2 * lam) * (&24002 / &10000 * Rb - &2 * Rb pow 2) <=
                   (&1 + &2 * lam) * (&72013 / &100000)` THEN
      UNDISCH_TAC `abs(rbt * w) <= (K * lam) * (&30 + &5 * K)` THEN
      UNDISCH_TAC `(K * lam) * (&30 + &5 * K) <= &1 / &10000` THEN
      UNDISCH_TAC `lam <= &1 / &1000000` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + &2 * lam) * (Rb * --rbt) <= (&1 + &2 * lam) * (Rb * (K * lam))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `rbt pow 2 <= (K * lam) pow 2` ASSUME_TAC THENL
     [SUBGOAL_THEN `abs rbt pow 2 <= (K * lam) pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        REWRITE_TAC[REAL_POW2_ABS]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + &2 * lam) * (Rb * (K * lam)) <= (&1000002 / &1000000 * &14) * (K * lam)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(&1 + &2 * lam) * Rb <= &1000002 / &1000000 * &14` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_RMUL o
        C CONJ (MATCH_MP REAL_LE_MUL (CONJ (MATCH_MP (REAL_ARITH `&1 <= K ==> &0 <= K`)
                  (ASSUME `&1 <= K`)) (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < lam`))))) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(K * lam) pow 2 <= K * lam` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `Rb pow 2 <= &196` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `Rb pow 2 <= &14 pow 2 ==> Rb pow 2 <= &196`) THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + &2 * lam) * (&48004 / &10000 * Rb - &7 / &2 * Rb pow 2 + lam * Rb pow 2) <=
                  (&1 + &2 * lam) * (&1646 / &1000 + &196 * lam)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `lam * Rb pow 2 <= lam * &196` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `Rb - &48004 / &70000` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `((&1 + &2 * lam) * Rb) * (&2 * Rb - &24002 / &10000) <=
                 ((&1 + &2 * lam) * Rb) * w` THEN
    UNDISCH_TAC `(&1 + &2 * lam) * (&48004 / &10000 * Rb - &7 / &2 * Rb pow 2 + lam * Rb pow 2) <=
                 (&1 + &2 * lam) * (&1646 / &1000 + &196 * lam)` THEN
    UNDISCH_TAC `(--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / (&2 + &2 * lam) <=
                 (--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / &2` THEN
    UNDISCH_TAC `(&1 + &2 * lam) * (Rb * --rbt) <= (&1 + &2 * lam) * (Rb * (K * lam))` THEN
    UNDISCH_TAC `rbt pow 2 <= (K * lam) pow 2` THEN
    UNDISCH_TAC `(&1 + &2 * lam) * (Rb * (K * lam)) <= (&1000002 / &1000000 * &14) * (K * lam)` THEN
    UNDISCH_TAC `(K * lam) pow 2 <= K * lam` THEN
    UNDISCH_TAC `abs(rbt * w) <= (K * lam) * (&30 + &5 * K)` THEN
    UNDISCH_TAC `(K * lam) * (&30 + &5 * K) <= &1 / &10000` THEN
    UNDISCH_TAC `lam * w pow 2 <= lam * (&30 + &5 * K) pow 2` THEN
    UNDISCH_TAC `lam * (&30 + &5 * K) pow 2 <= &1 / &10000` THEN
    UNDISCH_TAC `K * lam <= &1 / &100000` THEN
    UNDISCH_TAC `lam pow 2 <= lam / &1000000` THEN
    UNDISCH_TAC `lam <= &1 / &1000000` THEN UNDISCH_TAC `&0 < lam` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&1 + &2 * lam) * Rb) <= &2 * lam pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(--(&1 + &2 * lam) * Rb + &2 * rbt) <= &3 * (K * lam)` ASSUME_TAC THENL
   [SUBGOAL_THEN `lam pow 2 <= K * lam / &1000000` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam / &1000000` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&1 * lam <= K * lam ==> lam / &1000000 <= K * lam / &1000000`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `abs((&1 + &2 * lam) * Rb) <= &2 * lam pow 2` THEN
    UNDISCH_TAC `abs rbt <= K * lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((--(&1 + &2 * lam) * Rb + &2 * rbt) * w) <= (&3 * (K * lam)) * (&30 + &5 * K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 <= (&3 * (K * lam)) pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 <= (&3 * (K * lam)) pow 2`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[REAL_POW2_ABS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(K * lam) pow 2 <= K * lam` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `abs((--(&1 + &2 * lam) * Rb + &2 * rbt) * w) <=
                 (&3 * (K * lam)) * (&30 + &5 * K)` THEN
    UNDISCH_TAC `(K * lam) * (&30 + &5 * K) <= &1 / &10000` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs((--(&1 + &2 * lam) * Rb + &2 * rbt) * w) <=
                 (&3 * (K * lam)) * (&30 + &5 * K)` THEN
    UNDISCH_TAC `(K * lam) * (&30 + &5 * K) <= &1 / &10000` THEN
    UNDISCH_TAC `(--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / (&2 + &2 * lam) <=
                 (--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / &2` THEN
    UNDISCH_TAC `(--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 <= (&3 * (K * lam)) pow 2` THEN
    UNDISCH_TAC `(K * lam) pow 2 <= K * lam` THEN
    UNDISCH_TAC `K * lam <= &1 / &100000` THEN
    UNDISCH_TAC `lam * w pow 2 <= lam * (&30 + &5 * K) pow 2` THEN
    UNDISCH_TAC `lam * (&30 + &5 * K) pow 2 <= &1 / &10000` THEN
    SPEC_TAC(`(--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2`, `bs2:real`) THEN
    SPEC_TAC(`(--(&1 + &2 * lam) * Rb + &2 * rbt) * w`, `bw:real`) THEN
    REWRITE_TAC[REAL_POW_MUL] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_T46A4D_ABS_CONE = prove
 (`!lam h c eta Rb rbt u v N Q e1 e2 K eps.
     &0 < lam /\ lam <= &1 / &1000000 /\ &0 < h /\ h <= lam pow 2 /\
     &0 <= c /\ c <= &1 / &2 /\ &49 / &100 * eta pow 2 <= c /\
     &1 <= K /\ &0 <= eps /\ eps * (&5 + &3 * (&29 + &5 * K)) <= &1 / &10000 /\
     lam * (&31 + &5 * K) pow 2 <= &1 / &10000 /\
     --(lam pow 2) <= Rb /\ Rb <= &14 /\ abs rbt <= K * lam /\
     (&1 / &2 - lam) * u + v = Rb /\
     v <= (&6 / &5 * lam + lam pow 2) / (&1 / &2 - lam) /\
     abs v <= K * lam / (&1 / &2 - lam) /\
     N = --Rb + (&1 / &2 - h + c) * u + e1 /\ abs e1 <= eps * (lam + eta pow 2) /\
     Q = (lam - h + c) / (&1 - lam) + e2 /\ abs e2 <= eps * lam
     ==> lam / &4 <= Q /\ abs(N / Q) <= &30 + &5 * K /\
         &1 <= (&2 + &2 * lam) - (--(&1 + &2 * lam) * Rb + &2 * rbt) * (N / Q) /\
         &1 / &10 <= &2 - (&2 * (--(&1 + &2 * lam) * Rb + &2 * rbt) * (N / Q) +
                          (--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / (&2 + &2 * lam) +
                          ((&2 + &2 * lam) - &2) * (N / Q) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `eps <= &1 / &100` ASSUME_TAC THENL
   [SUBGOAL_THEN `eps * &1 <= eps * (&5 + &3 * (&29 + &5 * K))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `h:real`; `c:real`; `eta:real`; `Rb:real`; `u:real`; `v:real`;
                `N:real`; `Q:real`; `e1:real`; `e2:real`; `K:real`; `eps:real`]
               NS_T46A4D_ABS_W) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w0:real`
    (CONJUNCTS_THEN2 (LABEL_TAC "w0b") (CONJUNCTS_THEN2 (LABEL_TAC "dw") (LABEL_TAC "w0l"))))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(N / Q) <= &30 + &5 * K /\
                (&0 <= Rb ==> &2 * Rb - &24002 / &10000 <= N / Q)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "w0b" MP_TAC THEN USE_THEN "dw" MP_TAC THEN
      UNDISCH_TAC `eps * (&5 + &3 * (&29 + &5 * K)) <= &1 / &10000` THEN REAL_ARITH_TAC;
      DISCH_TAC THEN USE_THEN "w0l" (MP_TAC o C MP (ASSUME `&0 <= Rb`)) THEN
      USE_THEN "dw" MP_TAC THEN
      UNDISCH_TAC `eps * (&5 + &3 * (&29 + &5 * K)) <= &1 / &10000` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `K:real`; `Rb:real`; `rbt:real`; `N / Q`] NS_T46A4D_CONE_MARGINS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < lam` THEN SPEC_TAC(`N / Q`, `w:real`) THEN GEN_TAC THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f11: the pressure on the pulse is O(P^2).  Beyond Td+2 the slope *)
(* is at most -h, so F^2 <= 4.5 A(log x)^2 x^(1+2h) t^(-2-2h) for t >= x;   *)
(* with Pi0 = - int_0^oo F^2 (PRESSURE) this gives 0 <= -Pi <= 4.5 P^2;     *)
(* -2 Pi is a quadratic in f(eta) (Pi0 is explicit), whose coefficients are *)
(* bounded by Lagrange interpolation at f = 1, 3/4, 1/2, hence Pi_eta too.   *)
(* ========================================================================= *)

let NS_T46A4D_ET_ABS_BOUND = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) y s.
     &0 < Pstar /\ &0 < h /\ h < &1 /\ abs(a1 s) <= &1 / &2 /\ abs(a2 s) <= &1 / &2
     ==> abs(ns_l49r_Et Md Pstar lam h a1 a2 y s) <= &3 * ns_l49r_A Md Pstar lam h y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `&0 < ns_l49r_A Md Pstar lam h y` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_A] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_l49r_Sh Md lam y s) <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_Sh] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
    MP_TAC(CONJUNCT2 NS_T46A4A_F) THEN DISCH_THEN(MP_TAC o SPEC `s:real`) THEN
    SPEC_TAC(`ns_l49r_th Md lam y`, `th:real`) THEN SPEC_TAC(`ns_l49r_f s`, `ff:real`) THEN
    REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 <= th * ff /\ th * ff <= th` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
                      MATCH_MP_TAC(REAL_ARITH `th * ff <= th * &1 ==> th * ff <= th`) THEN
                      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_l49r_Tm Md lam h y) <= &3 / &2` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_Tm; REAL_ABS_DIV] THEN
    MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN
    SUBGOAL_THEN `&0 <= ns_l49r_rho h /\ ns_l49r_rho h <= &1 / &1000` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ns_l49r_rho] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y - ns_l49r_ytail Md lam h` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `abs(&1 - ns_l49r_rho h) = &1 - ns_l49r_rho h` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `x <= &1 / &1000 ==> &0 < &1 - x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&1 + (a1:real->real) s * ns_l49r_B1 Md lam y +
                    (a2:real->real) s * ns_l49r_B2 Md lam y) <= &2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= ns_l49r_B1 Md lam y /\ ns_l49r_B1 Md lam y <= &1 /\
                  &0 <= ns_l49r_B2 Md lam y /\ ns_l49r_B2 Md lam y <= &1` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ns_l49r_B1; ns_l49r_B2] THEN
      MP_TAC(SPECL [`ns_l49r_yrel Md lam - &3`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
      MP_TAC(SPECL [`ns_l49r_yrel Md lam - &1`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
      REWRITE_TAC[REAL_ARITH `&0 < &3 / &10`] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs((a1:real->real) s * ns_l49r_B1 Md lam y) <= &1 / &2 * &1 /\
                  abs((a2:real->real) s * ns_l49r_B2 Md lam y) <= &1 / &2 * &1` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_l49r_A Md Pstar lam h y) = ns_l49r_A Md Pstar lam h y` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `bb = abs(&1 + (a1:real->real) s * ns_l49r_B1 Md lam y +
                       (a2:real->real) s * ns_l49r_B2 Md lam y)` THEN
  SUBGOAL_THEN `abs(ns_l49r_Tm Md lam h y) * bb <= &3 / &2 * &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    EXPAND_TAC "bb" THEN REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_l49r_Sh Md lam y s) * abs(ns_l49r_Tm Md lam h y) * bb <= &1 * (&3 / &2 * &2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    EXPAND_TAC "bb" THEN REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `ns_l49r_A Md Pstar lam h y * (&1 * (&3 / &2 * &2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REAL_ARITH_TAC]);;

(* The integrand F^2 beyond x >= x2 is dominated by a power of t.           *)
let NS_T46A4D_TAIL_PTWISE = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x t s.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= t /\ abs s <= &1
     ==> ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2 <=
         (&9 / &2 * ns_l49r_A Md Pstar lam h (log x) pow 2 * x rpow (&1 + &2 * h)) *
         t rpow (--(&2 + &2 * h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 < t` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_Td Md + &2 <= log x /\ log x <= log t` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`ns_a4d_x2 Md`; `x:real`] LOG_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[ns_a4d_x2; LOG_EXP; REAL_EXP_POS_LT];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4D_A_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Apos") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "Adec") (K ALL_TAC))))) THEN
  SUBGOAL_THEN `ns_l49r_A Md Pstar lam h (log t) <=
                ns_l49r_A Md Pstar lam h (log x) * exp(--(&1 / &2 + h) * (log t - log x)) /\
                &0 < ns_l49r_A Md Pstar lam h (log t) /\ &0 < ns_l49r_A Md Pstar lam h (log x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "Adec" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "Apos" (fun th -> REWRITE_TAC[th]);
      USE_THEN "Apos" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((a1:real->real) s) <= &1 / &2 /\ abs((a2:real->real) s) <= &1 / &2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_l49r_ampreg e Amp c1 c2 a1 a2` THEN REWRITE_TAC[ns_l49r_ampreg] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                 `a2:real->real`; `log t`; `s:real`] NS_T46A4D_ET_ABS_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[ns_l49r_FT] THEN ASM_SIMP_TAC[NS_T46A4A_FMAP] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN
  SUBGOAL_THEN `sqrt(&2 * t) pow 2 = &2 * t` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < t ==> &0 < &2 * t`] THEN
  ABBREV_TAC `Ax = ns_l49r_A Md Pstar lam h (log x)` THEN
  ABBREV_TAC `At = ns_l49r_A Md Pstar lam h (log t)` THEN

  SUBGOAL_THEN `ns_l49r_Et Md Pstar lam h a1 a2 (log t) s pow 2 <= &9 * At pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(ns_l49r_Et Md Pstar lam h a1 a2 (log t) s) pow 2 <= (&3 * At) pow 2`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[REAL_POW2_ABS] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `At pow 2 <= Ax pow 2 * exp(--(&1 + &2 * h) * (log t - log x))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(Ax * exp(--(&1 / &2 + h) * (log t - log x))) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(&1 + &2 * h) * (log t - log x)) =
                x rpow (&1 + &2 * h) * t rpow (--(&2 + &2 * h)) * t` SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[rpow; GSYM REAL_EXP_ADD] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [GSYM(MATCH_MP EXP_LOG (ASSUME `&0 < t`))] THEN
    REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&9 * At pow 2 <= &9 * (Ax pow 2 * x rpow (&1 + &2 * h) * t rpow (--(&2 + &2 * h)) * t)`
  MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_l49r_Et Md Pstar lam h a1 a2 (log t) s pow 2 <= &9 * At pow 2` THEN
  REAL_ARITH_TAC);;

let NS_T46A4D_TAIL_INT = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x b s.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= b /\ abs s <= &1
     ==> (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2)
           real_integrable_on real_interval[x,b] /\
         &0 <= real_integral (real_interval[x,b])
                 (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2) /\
         real_integral (real_interval[x,b])
           (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2) <=
         &9 / &2 * ns_l49r_A Md Pstar lam h (log x) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL [ASM_MESON_TAC[ns_l49r_ampreg]; ALL_TAC] THEN
  SUBGOAL_THEN `(\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2)
                  real_integrable_on real_interval[x,b]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC `real_interval[&0,b]` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                     `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                     `e:real`; `b:real`; `s:real`] NS_T46A4D_TPL_INTEG) THEN
      ASM_REWRITE_TAC[ns_l49r_integ] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  ABBREV_TAC `C = &9 / &2 * ns_l49r_A Md Pstar lam h (log x) pow 2 * x rpow (&1 + &2 * h)` THEN
  SUBGOAL_THEN `&0 < h /\ &0 < x` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN REWRITE_TAC[ns_a4d_basic] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`--(&2 + &2 * h)`; `x:real`; `b:real`] NS_T46A4D_POW_INT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[x,b]) (\t. C * t rpow (--(&2 + &2 * h)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "C" THEN MATCH_MP_TAC NS_T46A4D_TAIL_PTWISE THEN
    MAP_EVERY EXISTS_TAC [`Amp:real->real`; `c1:real->real`; `c2:real->real`; `e:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN
  REWRITE_TAC[REAL_ARITH `--(&2 + &2 * h) + &1 = --(&1 + &2 * h)`] THEN
  EXPAND_TAC "C" THEN
  SUBGOAL_THEN `x rpow (&1 + &2 * h) * x rpow (--(&1 + &2 * h)) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REWRITE_TAC[REAL_ARITH `a + --a = &0`; RPOW_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= b rpow (--(&1 + &2 * h)) /\
                &0 <= x rpow (&1 + &2 * h) * b rpow (--(&1 + &2 * h))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_l49r_A Md Pstar lam h (log x) pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `inv(&1 + &2 * h) <= &1 /\ &0 <= inv(&1 + &2 * h)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC;
                    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&9 / &2 * ns_l49r_A Md Pstar lam h (log x) pow 2 * x rpow (&1 + &2 * h)) *
    (b rpow --(&1 + &2 * h) - x rpow --(&1 + &2 * h)) / --(&1 + &2 * h) =
    (&9 / &2 * ns_l49r_A Md Pstar lam h (log x) pow 2) *
    ((&1 - x rpow (&1 + &2 * h) * b rpow --(&1 + &2 * h)) * inv(&1 + &2 * h))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `x rpow (&1 + &2 * h) * x rpow (--(&1 + &2 * h)) = &1` THEN
    SUBGOAL_THEN `~(&1 + &2 * h = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * inv(&1 + &2 * h)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* With Pi0 = - int_0^oo F^2: 0 <= -(Pi0 + Cp(x)) <= 4.5 A(log x)^2.         *)
let NS_T46A4D_PRESS_VAL = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e (P0:real->real) x s.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ abs s <= &1 /\
     (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2) real_integrable_on {t | &0 <= t} /\
     P0 s = --(real_integral {t | &0 <= t}
                 (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2))
     ==> --(&9 / &2 * ns_l49r_A Md Pstar lam h (log x) pow 2) <=
         P0 s + ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x s /\
         P0 s + ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x s <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  ABBREV_TAC `g = \t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2` THEN
  SUBGOAL_THEN `ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x s = real_integral (real_interval[&0,x]) g`
  SUBST1_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[ns_momCp]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`] NS_REAL_INTEGRAL_HALFLINE_LIM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\b. real_integral (real_interval[&0,b]) g - real_integral (real_interval[&0,x]) g)
                 ---> real_integral {t | &0 <= t} g - real_integral (real_interval[&0,x]) g)
                at_posinfinity` ASSUME_TAC THENL
   [MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[REALLIM_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `!b. x <= b
                    ==> real_integral (real_interval[&0,b]) g - real_integral (real_interval[&0,x]) g =
                        real_integral (real_interval[x,b]) g` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a + b = c ==> c - a = b`) THEN
    MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC `{t:real | &0 <= t}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. x <= b ==> &0 <= real_integral (real_interval[x,b]) g /\
                               real_integral (real_interval[x,b]) g <=
                               &9 / &2 * ns_l49r_A Md Pstar lam h (log x) pow 2` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                   `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                   `e:real`; `x:real`; `b:real`; `s:real`] NS_T46A4D_TAIL_INT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= i - c /\ i - c <= a ==> --a <= --(i:real) + c /\ --i + c <= &0`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_LBOUND) THEN
    EXISTS_TAC `\b. real_integral (real_interval[&0,b]) g - real_integral (real_interval[&0,x]) g` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY; EVENTUALLY_AT_POSINFINITY] THEN
    EXISTS_TAC `x:real` THEN X_GEN_TAC `b:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(ISPEC `at_posinfinity` REALLIM_UBOUND) THEN
    EXISTS_TAC `\b. real_integral (real_interval[&0,b]) g - real_integral (real_interval[&0,x]) g` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY; EVENTUALLY_AT_POSINFINITY] THEN
    EXISTS_TAC `x:real` THEN X_GEN_TAC `b:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[]]);;

(* The pressure and its eta-derivative at a point of [x2, xv] are O(A^2).    *)
let NS_T46A4D_PRESS_BOUNDS = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1 /\
     (!s. abs s <= &1
          ==> (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2)
                real_integrable_on {t | &0 <= t} /\
              ns_l49r_Pi0 Md Pstar lam h s =
              --(real_integral {t | &0 <= t}
                   (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2)))
     ==> abs(ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_FT Md Pstar lam h a1 a2))
                   x eta) <= &9 / &2 * ns_l49r_A Md Pstar lam h (log x) pow 2 /\
         abs(ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_FT Md Pstar lam h a1 a2))
                     x eta) <= &600 * ns_l49r_A Md Pstar lam h (log x) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL [ASM_MESON_TAC[ns_l49r_ampreg]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`] NS_T46A4D_PRESS_PT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  ABBREV_TAC `C0 = ns_momCp (ns_l49r_FT Md Pstar lam h a1 a2) x (&0)` THEN
  ABBREV_TAC `T2 = ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)` THEN
  ABBREV_TAC `T1 = ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y))` THEN
  ABBREV_TAC `T0 = ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)` THEN
  ABBREV_TAC `AA = ns_l49r_A Md Pstar lam h (log x) pow 2` THEN
  SUBGOAL_THEN
   `!s. abs s <= &1
        ==> &0 <= (&5 * Pstar pow 2 + T2 - &2 * C0) * ns_l49r_f s pow 2 + T1 * ns_l49r_f s + T0 /\
            (&5 * Pstar pow 2 + T2 - &2 * C0) * ns_l49r_f s pow 2 + T1 * ns_l49r_f s + T0 <=
            &9 * AA`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                   `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                   `e:real`; `ns_l49r_Pi0 Md Pstar lam h`; `x:real`; `s:real`]
                  NS_T46A4D_PRESS_VAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                   `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                   `e:real`; `x:real`; `s:real`] NS_T46A4D_MOM_CP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_l49r_Pi0] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `al = &5 * Pstar pow 2 + T2 - &2 * C0` THEN
  SUBGOAL_THEN `ns_l49r_f (&0) = &1 /\ ns_l49r_f (&1) = &1 / &2 /\
                ns_l49r_f (sqrt(&1 / &3)) = &3 / &4 /\ abs(sqrt(&1 / &3)) <= &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46A4D_F_VALUES; ns_l49r_f] THEN
    SUBGOAL_THEN `sqrt(&1 / &3) pow 2 = &1 / &3 /\ &0 <= sqrt(&1 / &3)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POW_2; MATCH_MP_TAC SQRT_POS_LE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    SUBGOAL_THEN `sqrt(&1 / &3) <= sqrt(&1)` MP_TAC THENL
     [MATCH_MP_TAC SQRT_MONO_LE THEN REAL_ARITH_TAC; REWRITE_TAC[SQRT_1]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `&0` th) THEN MP_TAC(SPEC `&1` th) THEN
                          MP_TAC(SPEC `sqrt(&1 / &3)` th) THEN MP_TAC(SPEC `eta:real` th)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `abs al <= &144 * AA /\ abs T1 <= &234 * AA` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (fun th -> can (find_term ((=) `al:real`)) (concl th) &&
                        not(can (find_term ((=) `eta:real`)) (concl th)))) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_l49r_Pi0] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 <= al * ns_l49r_f eta pow 2 + T1 * ns_l49r_f eta + T0` THEN
    UNDISCH_TAC `al * ns_l49r_f eta pow 2 + T1 * ns_l49r_f eta + T0 <= &9 * AA` THEN
    EXPAND_TAC "al" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--((&5 * Pstar pow 2 + T2) * (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) +
                  T1 * (--(&2 * eta) * ns_l49r_f eta pow 2)) / &2 +
                (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) * C0 =
                (eta * ns_l49r_f eta pow 2) * (&2 * al * ns_l49r_f eta + T1)` SUBST1_TAC THENL
   [EXPAND_TAC "al" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * (&522 * AA)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN
    MP_TAC(CONJUNCT2 NS_T46A4A_F) THEN DISCH_THEN(MP_TAC o SPEC `eta:real`) THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&1 * &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; REAL_ABS_POW] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < f ==> abs f = f`] THEN
        MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      SUBGOAL_THEN `abs(al * ns_l49r_f eta) <= (&144 * AA) * &1` MP_TAC THENL
       [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `abs T1 <= &234 * AA` THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 <= AA` MP_TAC THENL
     [EXPAND_TAC "AA" THEN REWRITE_TAC[REAL_LE_POW_2]; REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Fragment f12: the moment-form Qm and Nm / E at a pulse point in the form *)
(* of the abstract cone lemma: an algebraic identity (pure reals) with the   *)
(* error terms e1, e2 written out, and their bounds.                          *)
(* ========================================================================= *)

let NS_T46A4D_POINT_ALG = prove
 (`!x eta h lam f P H0 Rb u us K1 rI J1 jj jjs S1 S0 ss sss Pi Pis.
     &0 < x /\ &0 < f /\ &0 < P /\ &0 < H0 /\ &0 < &1 - lam
     ==> let fd = --(&2 * eta) * f pow 2 in
         let D = &1 / &2 - h in
         let d = &1 - eta pow 2 in
         let c = &2 * D * eta pow 2 * f in
         let M = eta * K1 + x * P * f * u in
         let Ms = K1 + x * P * (fd * u + f * us) in
         let I = f * x * H0 * rI in
         let Is = fd * x * H0 * rI in
         let J = &2 * eta * f * J1 + f pow 2 * x * H0 * P * jj in
         let Js = (&2 * f + &2 * eta * fd) * J1 + x * H0 * P * (&2 * f * fd * jj + f pow 2 * jjs) in
         let S = eta pow 2 * S1 + (f pow 2 - eta pow 2 / &4) * S0 + f pow 2 * x * P pow 2 * ss in
         let Ss = &2 * eta * S1 + (&2 * f * fd - eta / &2) * S0 +
                  x * P pow 2 * (&2 * f * fd * ss + f pow 2 * sss) in
         let W1 = (&2 * D * eta * M + d * Ms) / x in
         let JQ = (--(d * Js) + &2 * (h - D) * eta * J) / (x * (H0 * f)) in
         let SN = (&4 * h * eta * S - d * Ss) / (x * (P * f)) in
         let PN = (&4 * (&1 / &2 + h) * eta * Pi - d * Pis) / (P * f) in
         (--(&1 - W1) * (P * f * Rb) + (D * (M - eta * Ms) + &4 * h * eta * S - d * Ss) / x +
          &4 * (&1 / &2 + h) * eta * Pi - d * Pis) / (P * f) =
         --Rb + (D + c) * u + (W1 * Rb - D * eta * us + SN + PN) /\
         --(&1 - W1) + ((&1 - h) * I - D * eta * Is - d * Js + &2 * (h - D) * eta * J) /
                       (x * (H0 * f)) =
         (lam - h + c) / (&1 - lam) +
         ((&1 - h + c) * (rI - inv(&1 - lam)) + W1 + JQ)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `~(x = &0) /\ ~(f = &0) /\ ~(P = &0) /\ ~(H0 = &0) /\ ~(&1 - lam = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* Products of bounded factors.                                               *)
let NS_T46A4D_ABS_MUL3_LE = prove
 (`!a b c A B C. abs a <= A /\ abs b <= B /\ abs c <= C ==> abs(a * b * c) <= A * B * C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[]);;

let NS_T46A4D_ERR_W = prove
 (`!x eta h f P u us K1.
     &0 < x /\ &1 / &2 <= f /\ f <= &1 /\ &0 < P /\ abs eta <= &1 /\ &0 < h /\ h <= &1 / &100
     ==> abs((&2 * (&1 / &2 - h) * eta * (eta * K1 + x * P * f * u) +
              (&1 - eta pow 2) * (K1 + x * P * ((--(&2 * eta) * f pow 2) * u + f * us))) / x) <=
         &2 * abs K1 / x + P * (&3 * abs u + abs us)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(&2 * (&1 / &2 - h) * eta * (eta * K1 + x * P * f * u) +
     (&1 - eta pow 2) * (K1 + x * P * ((--(&2 * eta) * f pow 2) * u + f * us))) / x =
    (&2 * (&1 / &2 - h) * eta pow 2 + (&1 - eta pow 2)) * (K1 / x) +
    P * ((&1 - &2 * h) * (eta * f) * u + (--(&2 * (&1 - eta pow 2)) * (eta * f pow 2)) * u +
         ((&1 - eta pow 2) * f) * us)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(eta * f) <= &1 /\ abs(eta * f pow 2) <= &1 /\ abs((&1 - eta pow 2) * f) <= &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `f pow 2 <= &1 /\ &0 <= f pow 2` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs a <= &1 * &1 ==> abs a <= &1`) THEN
    MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&2 * (&1 / &2 - h) * eta pow 2 + (&1 - eta pow 2)) * (K1 / x)) <= &2 * abs K1 / x`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; real_div; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    SUBGOAL_THEN `&0 <= (&1 - &2 * h) * eta pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 - &2 * h) * eta pow 2 <= &1 * eta pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&1 - &2 * h) * (eta * f) * u) <= &1 * &1 * abs u /\
                abs((--(&2 * (&1 - eta pow 2)) * (eta * f pow 2)) * u) <= (&2 * &1) * abs u /\
                abs(((&1 - eta pow 2) * f) * us) <= &1 * abs us` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_ABS_MUL3_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN REWRITE_TAC[REAL_LE_REFL] THEN
      MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(P * ((&1 - &2 * h) * (eta * f) * u + (--(&2 * (&1 - eta pow 2)) * (eta * f pow 2)) * u +
                         ((&1 - eta pow 2) * f) * us)) <= P * (&3 * abs u + abs us)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < P ==> abs P = P`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `abs((&2 * (&1 / &2 - h) * eta pow 2 + (&1 - eta pow 2)) * (K1 / x)) <= &2 * abs K1 / x` THEN
  REAL_ARITH_TAC);;

let NS_T46A4D_UNIT_FACTS = prove
 (`!eta f. abs eta <= &1 /\ &1 / &2 <= f /\ f <= &1
           ==> &0 <= eta pow 2 /\ eta pow 2 <= &1 /\ &0 <= f pow 2 /\ f pow 2 <= &1 /\
               abs(eta * f) <= &1 /\ abs(eta * f pow 2) <= &1 /\
               abs((&1 - eta pow 2) * f) <= &1 /\ abs(&1 - eta pow 2) <= &1 /\
               &0 <= eta pow 2 * f /\ eta pow 2 * f <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1 /\ &0 <= f pow 2 /\ f pow 2 <= &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC(REAL_ARITH `abs a <= &1 * &1 ==> abs a <= &1`) THEN
      MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC) THEN
  TRY(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC) THEN
  TRY ASM_REAL_ARITH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= &1 * &1 ==> a <= &1`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4D_ERR_J = prove
 (`!x eta h f P H0 J1 jj jjs.
     &0 < x /\ &1 / &2 <= f /\ f <= &1 /\ &0 < P /\ &0 < H0 /\ abs eta <= &1 /\
     &0 < h /\ h <= &1 / &100
     ==> abs((--((&1 - eta pow 2) *
                ((&2 * f + &2 * eta * (--(&2 * eta) * f pow 2)) * J1 +
                 x * H0 * P * (&2 * f * (--(&2 * eta) * f pow 2) * jj + f pow 2 * jjs))) +
              &2 * (h - (&1 / &2 - h)) * eta * (&2 * eta * f * J1 + f pow 2 * x * H0 * P * jj)) /
             (x * (H0 * f))) <=
         &8 * abs J1 / (x * H0) + P * (&5 * abs jj + abs jjs)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`eta:real`; `f:real`] NS_T46A4D_UNIT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(--((&1 - eta pow 2) *
        ((&2 * f + &2 * eta * (--(&2 * eta) * f pow 2)) * J1 +
         x * H0 * P * (&2 * f * (--(&2 * eta) * f pow 2) * jj + f pow 2 * jjs))) +
     &2 * (h - (&1 / &2 - h)) * eta * (&2 * eta * f * J1 + f pow 2 * x * H0 * P * jj)) /
    (x * (H0 * f)) =
    (--((&1 - eta pow 2) * (&2 - &4 * (eta pow 2 * f))) + (&8 * h - &2) * eta pow 2) *
    (J1 / (x * H0)) +
    P * ((&4 * (&1 - eta pow 2)) * (eta * f pow 2) * jj - ((&1 - eta pow 2) * f) * jjs +
         (&4 * h - &1) * (eta * f) * jj)` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(x = &0) /\ ~(H0 = &0) /\ ~(f = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((--((&1 - eta pow 2) * (&2 - &4 * (eta pow 2 * f))) + (&8 * h - &2) * eta pow 2) *
                    (J1 / (x * H0))) <= &8 * abs J1 / (x * H0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; real_div; REAL_ABS_INV] THEN
    SUBGOAL_THEN `&0 < x * H0` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    SUBGOAL_THEN `abs((&1 - eta pow 2) * (&2 - &4 * (eta pow 2 * f))) <= &1 * &2 /\
                  abs((&8 * h - &2) * eta pow 2) <= &2 * &1` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&4 * (&1 - eta pow 2)) * (eta * f pow 2) * jj) <= &4 * &1 * abs jj /\
                abs(((&1 - eta pow 2) * f) * jjs) <= &1 * abs jjs /\
                abs((&4 * h - &1) * (eta * f) * jj) <= &1 * &1 * abs jj` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC NS_T46A4D_ABS_MUL3_LE THEN ASM_REAL_ARITH_TAC) THEN
    MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(P * ((&4 * (&1 - eta pow 2)) * (eta * f pow 2) * jj -
                         ((&1 - eta pow 2) * f) * jjs + (&4 * h - &1) * (eta * f) * jj)) <=
                P * (&5 * abs jj + abs jjs)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < P ==> abs P = P`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `abs((--((&1 - eta pow 2) * (&2 - &4 * (eta pow 2 * f))) + (&8 * h - &2) * eta pow 2) *
                    (J1 / (x * H0))) <= &8 * abs J1 / (x * H0)` THEN
  REAL_ARITH_TAC);;

let NS_T46A4D_ERR_S = prove
 (`!x eta h f P S1 S0 ss sss.
     &0 < x /\ &1 / &2 <= f /\ f <= &1 /\ &0 < P /\ abs eta <= &1 /\
     &0 < h /\ h <= &1 / &100
     ==> abs((&4 * h * eta * (eta pow 2 * S1 + (f pow 2 - eta pow 2 / &4) * S0 +
                              f pow 2 * x * P pow 2 * ss) -
              (&1 - eta pow 2) *
              (&2 * eta * S1 + (&2 * f * (--(&2 * eta) * f pow 2) - eta / &2) * S0 +
               x * P pow 2 * (&2 * f * (--(&2 * eta) * f pow 2) * ss + f pow 2 * sss))) /
             (x * (P * f))) <=
         &10 * (abs S1 + abs S0) / (x * P) + P * (&5 * abs ss + abs sss)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`eta:real`; `f:real`] NS_T46A4D_UNIT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abs(inv f) <= &2 /\ &0 < inv f` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_ARITH `&1 / &2 <= f ==> &0 < f`] THEN
    ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&1 / &2 <= f ==> abs f = f`] THEN
    SUBGOAL_THEN `inv f <= inv(&1 / &2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&4 * h * eta * (eta pow 2 * S1 + (f pow 2 - eta pow 2 / &4) * S0 + f pow 2 * x * P pow 2 * ss) -
     (&1 - eta pow 2) *
     (&2 * eta * S1 + (&2 * f * (--(&2 * eta) * f pow 2) - eta / &2) * S0 +
      x * P pow 2 * (&2 * f * (--(&2 * eta) * f pow 2) * ss + f pow 2 * sss))) /
    (x * (P * f)) =
    inv f * ((&4 * h * eta pow 2 - &2 * (&1 - eta pow 2)) * eta * (S1 / (x * P)) +
             (&4 * h * (eta * f pow 2 - eta pow 3 / &4) -
              (&1 - eta pow 2) * (--(&4 * (eta * f pow 2) * f) - eta / &2)) * (S0 / (x * P))) +
    P * (&4 * h * (eta * f) * ss + (&4 * (&1 - eta pow 2)) * (eta * f pow 2) * ss -
         ((&1 - eta pow 2) * f) * sss)` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(x = &0) /\ ~(P = &0) /\ ~(f = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x * P` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(eta pow 3) <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= &1 / &100` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
                    MATCH_MP_TAC(REAL_ARITH `x <= (&1 / &100) * &1 ==> x <= &1 / &100`) THEN
                    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&4 * h * eta pow 2 - &2 * (&1 - eta pow 2)) * eta) <= &5 / &2 * &1 /\
                abs(&4 * h * (eta * f pow 2 - eta pow 3 / &4) -
                    (&1 - eta pow 2) * (--(&4 * (eta * f pow 2) * f) - eta / &2)) <= &5`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs((eta * f pow 2) * f) <= &1 * &1` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs((&1 - eta pow 2) * (--(&4 * (eta * f pow 2) * f) - eta / &2)) <= &1 * (&9 / &2) /\
                  abs(h * (eta * f pow 2 - eta pow 3 / &4)) <= (&1 / &100) * (&5 / &4)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(S1 / (x * P)) = abs S1 / (x * P) /\ abs(S0 / (x * P)) = abs S0 / (x * P) /\
                &0 <= abs S1 / (x * P) /\ &0 <= abs S0 / (x * P)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(((&4 * h * eta pow 2 - &2 * (&1 - eta pow 2)) * eta) * (S1 / (x * P))) <=
                (&5 / &2 * &1) * (abs S1 / (x * P)) /\
                abs((&4 * h * (eta * f pow 2 - eta pow 3 / &4) -
                     (&1 - eta pow 2) * (--(&4 * (eta * f pow 2) * f) - eta / &2)) * (S0 / (x * P))) <=
                &5 * (abs S0 / (x * P))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(inv f * ((&4 * h * eta pow 2 - &2 * (&1 - eta pow 2)) * eta * (S1 / (x * P)) +
                             (&4 * h * (eta * f pow 2 - eta pow 3 / &4) -
                              (&1 - eta pow 2) * (--(&4 * (eta * f pow 2) * f) - eta / &2)) *
                             (S0 / (x * P)))) <=
                &2 * ((&5 / &2 * &1) * (abs S1 / (x * P)) + &5 * (abs S0 / (x * P)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_MUL_ASSOC]) THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&4 * h) * (eta * f) * ss) <= (&4 / &100) * &1 * abs ss /\
                abs((&4 * (&1 - eta pow 2)) * (eta * f pow 2) * ss) <= &4 * &1 * abs ss /\
                abs(((&1 - eta pow 2) * f) * sss) <= &1 * abs sss` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_ABS_MUL3_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4D_ABS_MUL3_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(P * (&4 * h * (eta * f) * ss + (&4 * (&1 - eta pow 2)) * (eta * f pow 2) * ss -
                         ((&1 - eta pow 2) * f) * sss)) <= P * (&5 * abs ss + abs sss)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < P ==> abs P = P`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `abs(inv f * ((&4 * h * eta pow 2 - &2 * (&1 - eta pow 2)) * eta * (S1 / (x * P)) +
                             (&4 * h * (eta * f pow 2 - eta pow 3 / &4) -
                              (&1 - eta pow 2) * (--(&4 * (eta * f pow 2) * f) - eta / &2)) *
                             (S0 / (x * P)))) <=
                &2 * ((&5 / &2 * &1) * (abs S1 / (x * P)) + &5 * (abs S0 / (x * P)))` THEN
  UNDISCH_TAC `&0 <= abs S1 / (x * P)` THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_T46A4D_ERR_P = prove
 (`!eta h f P Pi Pis.
     &1 / &2 <= f /\ f <= &1 /\ &0 < P /\ abs eta <= &1 /\ &0 < h /\ h <= &1 / &100
     ==> abs((&4 * (&1 / &2 + h) * eta * Pi - (&1 - eta pow 2) * Pis) / (P * f)) <=
         (&5 * abs Pi + &2 * abs Pis) / P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`eta:real`; `f:real`] NS_T46A4D_UNIT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abs(inv f) <= &2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&1 / &2 <= f ==> abs f = f`] THEN
    SUBGOAL_THEN `inv f <= inv(&1 / &2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * (&1 / &2 + h) * eta * Pi - (&1 - eta pow 2) * Pis) / (P * f) =
                inv f * ((&4 * (&1 / &2 + h) * eta) * (Pi / P) - (&1 - eta pow 2) * (Pis / P))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(P = &0) /\ ~(f = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&4 * (&1 / &2 + h) * eta) <= &51 / &25` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `abs a <= &4 * (&51 / &100 * &1) ==> abs a <= &51 / &25`) THEN
    MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&4 * (&1 / &2 + h) * eta) * (Pi / P)) <= (&51 / &25) * (abs Pi / P) /\
                abs((&1 - eta pow 2) * (Pis / P)) <= &1 * (abs Pis / P) /\
                &0 <= abs Pi / P /\ &0 <= abs Pis / P` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * ((&51 / &25) * (abs Pi / P) + &1 * (abs Pis / P))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN
    UNDISCH_TAC `&0 <= abs Pi / P` THEN UNDISCH_TAC `&0 <= abs Pis / P` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f13: bounds of the history values at x2 and of the weighted     *)
(* pulse integrals (the atoms of the point lemma).                            *)
(* ========================================================================= *)

(* |int_0^a g| <= B a when |g| <= B on (0, a].                              *)
let NS_T46A4D_HIST_ABS = prove
 (`!(g:real->real) a B.
     &0 <= a /\ g real_integrable_on real_interval[&0,a] /\
     (!t. &0 < t /\ t <= a ==> abs(g t) <= B)
     ==> abs(real_integral (real_interval[&0,a]) g) <= B * a`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a = &0` THENL
   [ASM_REWRITE_TAC[REAL_INTEGRAL_REFL; REAL_ABS_0; REAL_MUL_RZERO;
                    REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((g:real->real) a)` THEN
    REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,a]) g =
                real_integral (real_interval[&0,a]) (\t. if t = &0 then &0 else g t)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `real_integral (real_interval[&0,a]) (\t:real. B)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN
    REWRITE_TAC[REAL_INTEGRABLE_CONST; IN_REAL_INTERVAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] REAL_INTEGRABLE_SPIKE) THEN
      MAP_EVERY EXISTS_TAC [`g:real->real`; `{&0}`] THEN
      ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING] THEN MESON_TAC[];
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[REAL_ABS_0];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]];
    ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_SUB_RZERO; REAL_LE_REFL]]);;

(* The profile on (0, x2]: U = s k, E = A f with A <= B0 = Pstar e^((Td+2)/10). *)
let NS_T46A4D_HIST_PTWISE = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) t s.
     ns_a4d_basic Md Pstar lam h /\ &0 < t /\ t <= ns_a4d_x2 Md
     ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t s = ns_l49r_k Md (log t) * s /\
         ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t s =
         ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s /\
         ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t s =
         sqrt(&2 * t) * (ns_l49r_A Md Pstar lam h (log t) * ns_l49r_f s) /\
         abs(ns_l49r_k Md (log t)) <= &4 /\
         &0 < ns_l49r_A Md Pstar lam h (log t) /\
         ns_l49r_A Md Pstar lam h (log t) <= Pstar * exp((ns_l49r_Td Md + &2) / &10) /\
         sqrt(&2 * t) <= sqrt(&2 * ns_a4d_x2 Md)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `log t <= ns_l49r_Td Md + &2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:real`; `ns_a4d_x2 Md`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[ns_a4d_x2; LOG_EXP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `t:real`; `s:real`] NS_T46A4D_TPL_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `ns_l49r_Rb lam Amp c1 c2 (log t - ns_l49r_yps Md lam) s = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46A4A_RB_ZERO THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4D_A_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `log t` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC]);;

let NS_T46A4D_HIST_BOUNDS = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2
     ==> abs(ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1)) <=
         &4 * ns_a4d_x2 Md /\
         abs(ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) (ns_a4d_x2 Md) (&0)) <=
         (sqrt(&2 * ns_a4d_x2 Md) * (Pstar * exp((ns_l49r_Td Md + &2) / &10))) * ns_a4d_x2 Md /\
         abs(ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                     (ns_a4d_x2 Md) (&1)) <=
         (&4 * (sqrt(&2 * ns_a4d_x2 Md) * (Pstar * exp((ns_l49r_Td Md + &2) / &10)))) *
         ns_a4d_x2 Md /\
         abs(ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                     (ns_a4d_x2 Md) (&1)) <=
         (&16 + (Pstar * exp((ns_l49r_Td Md + &2) / &10)) pow 2) * ns_a4d_x2 Md /\
         abs(ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                     (ns_a4d_x2 Md) (&0)) <=
         (&16 + (Pstar * exp((ns_l49r_Td Md + &2) / &10)) pow 2) * ns_a4d_x2 Md`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL [ASM_MESON_TAC[ns_l49r_ampreg]; ALL_TAC] THEN
  ABBREV_TAC `B0 = Pstar * exp((ns_l49r_Td Md + &2) / &10)` THEN
  SUBGOAL_THEN `ns_l49r_integ (ns_l49r_FT Md Pstar lam h a1 a2)
                              (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&0) /\
                ns_l49r_integ (ns_l49r_FT Md Pstar lam h a1 a2)
                              (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_TPL_INTEG THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_l49r_integ] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_a4d_x2 Md` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t /\ t <= ns_a4d_x2 Md
        ==> abs(ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&1)) <= &4 /\
            abs(ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t (&0)) <= sqrt(&2 * ns_a4d_x2 Md) * B0 /\
            abs(ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&1) *
                ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) t (&1)) <=
            &4 * (sqrt(&2 * ns_a4d_x2 Md) * B0) /\
            abs(ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&1) pow 2 -
                ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t (&1) pow 2 / &2) <= &16 + B0 pow 2 /\
            abs(ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t (&0) pow 2 -
                ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t (&0) pow 2 / &2) <= &16 + B0 pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                   `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                   `t:real`] NS_T46A4D_HIST_PTWISE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN STRIP_ASSUME_TAC(SPEC `&0` th)) THEN
    REWRITE_TAC[NS_T46A4D_F_VALUES; REAL_MUL_RID; REAL_MUL_RZERO] THEN
    ABBREV_TAC `kk = ns_l49r_k Md (log t)` THEN
    ABBREV_TAC `At = ns_l49r_A Md Pstar lam h (log t)` THEN
    SUBGOAL_THEN `&0 <= sqrt(&2 * t)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(sqrt(&2 * t) * At) <= sqrt(&2 * ns_a4d_x2 Md) * B0` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `kk pow 2 <= &16 /\ At pow 2 <= B0 pow 2 /\ &0 <= At pow 2 /\ &0 <= kk pow 2`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `abs kk pow 2 <= &4 pow 2 ==> kk pow 2 <= &16`) THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `abs(kk * sqrt(&2 * t) * At * &1 / &2) <= &4 * (sqrt(&2 * ns_a4d_x2 Md) * B0)`
      MP_TAC THENL
       [REWRITE_TAC[REAL_ARITH `kk * s * a * &1 / &2 = (kk / &2) * (s * a)`] THEN
        MATCH_MP_TAC(REAL_ARITH `abs x <= (&2) * y /\ &0 <= y ==> abs x <= &4 * y`) THEN
        CONJ_TAC THENL [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
                        ASM_REAL_ARITH_TAC];
        REWRITE_TAC[REAL_MUL_ASSOC]];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC NS_T46A4D_HIST_ABS THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* Normalized bounds of W for exponents q > -1 and q < -1.                    *)
let NS_T46A4D_W_NORM = prove
 (`!q a c (g:real->real) x G.
     &0 < a /\ a <= x /\ &0 < q + &1 /\
     (\t. t rpow q * g(log t - c)) real_integrable_on real_interval[a,x]
     ==> ((!z. abs(g z) <= G) ==> abs(ns_a4d_W q a c g x) <= G * x rpow (q + &1) / (q + &1)) /\
         ((!z. g z <= G) /\ &0 <= G ==> ns_a4d_W q a c g x <= G * x rpow (q + &1) / (q + &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:real`; `a:real`; `x:real`] NS_T46A4D_POW_INT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[a,x]) (\t. t rpow q) <= x rpow (q + &1) / (q + &1) /\
                &0 <= real_integral (real_interval[a,x]) (\t. t rpow q)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < a rpow (q + &1) /\ a rpow (q + &1) <= x rpow (q + &1)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `G * real_integral (real_interval[a,x]) (\t. t rpow q)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_W_ABS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ARITH `G * x / y = G * (x / y)`] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `G * real_integral (real_interval[a,x]) (\t. t rpow q)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_W_LE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ARITH `G * x / y = G * (x / y)`] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[]]]);;

let NS_T46A4D_W_NORM_NEG = prove
 (`!q a c (g:real->real) x G.
     &0 < a /\ a <= x /\ q + &1 < &0 /\
     (\t. t rpow q * g(log t - c)) real_integrable_on real_interval[a,x] /\
     (!z. abs(g z) <= G)
     ==> abs(ns_a4d_W q a c g x) <= G * a rpow (q + &1) / --(q + &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:real`; `a:real`; `x:real`] NS_T46A4D_POW_INT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `G * real_integral (real_interval[a,x]) (\t. t rpow q)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_W_ABS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `G * x / y = G * (x / y)`] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < x rpow (q + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_INV_NEG] THEN
  SUBGOAL_THEN `&0 < inv(--(q + &1))` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_NEG] THEN
  SPEC_TAC(`inv(q + &1)`, `iq:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= x rpow (q + &1) * --iq` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f14: the cone quantities at a pulse point of the template pair:  *)
(* values, a = 2 + 2 lam, bs = -(1 + 2 lam) Rb + 2 rbt.                      *)
(* ========================================================================= *)

let NS_T46A4D_PT_VALUES = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md < x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1
     ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta =
         (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) * ns_l49r_f eta *
         ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta /\
         ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
         (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) * ns_l49r_f eta /\
         ns_profH (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
         (sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))) *
         ns_l49r_f eta /\
         ns_profa (ns_l49r_FT Md Pstar lam h a1 a2) x eta = &2 + &2 * lam /\
         ns_profbs (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                   x eta =
         --(&1 + &2 * lam) * ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta +
         &2 * ns_a4d_rbt lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`] NS_T46A4D_PX_PT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`]
               NS_T46A4D_HOLD_POWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `x:real`; `eta:real`] NS_T46A4D_TPL_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam) /\
                &0 < ns_l49r_f eta /\ &0 < sqrt(&2 * x)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[RPOW_POS_LT] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_POSITIONS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REWRITE_TAC[NS_T46A4A_F];
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID] THEN
  REWRITE_TAC[ns_profa; ns_profbs] THEN ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID] THEN
  SUBGOAL_THEN `x rpow (--(&1 / &2 + lam) - &1) = x rpow (--(&1 / &2 + lam)) / x` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_l49r_cpatch Md Pstar lam h = &0) /\ ~(x rpow (--(&1 / &2 + lam)) = &0) /\
                ~(ns_l49r_f eta = &0) /\ ~(x = &0) /\ ~(sqrt(&2 * x) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_NZ] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_POSITIONS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[REAL_LT_IMP_NZ];
    CONV_TAC REAL_FIELD]);;

(* Weighted pulse integrals of the combined shapes.                           *)
let ns_a4d_WC = new_definition
 `ns_a4d_WC q Md lam b0 b1 b2 x =
    ns_a4d_W q (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
      (\z. b0 * ns_a4d_g0 lam z + b1 * ns_l49r_b1 lam z + b2 * ns_l49r_b2 lam z) x`;;

let ns_a4d_WCS = new_definition
 `ns_a4d_WCS q Md lam b0 b1 b2 b3 x =
    ns_a4d_W q (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
      (\z. b0 * ns_a4d_g0 lam z pow 2 + b1 * ns_l49r_b1 lam z pow 2 +
           b2 * ns_l49r_b2 lam z pow 2 + b3) x`;;

let NS_T46A4D_WC_SPLIT = prove
 (`!q Md lam b0 b1 b2 x.
     ns_a4d_x2 Md <= x
     ==> ns_a4d_WC q Md lam b0 b1 b2 x =
         b0 * ns_a4d_W q (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_a4d_g0 lam) x +
         b1 * ns_a4d_W q (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_l49r_b1 lam) x +
         b2 * ns_a4d_W q (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (ns_l49r_b2 lam) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4d_WC] THEN
  MATCH_MP_TAC NS_T46A4D_W_LINEAR3 THEN
  REWRITE_TAC[NS_T46A4D_G_CONT; ns_a4d_x2; REAL_EXP_POS_LT]);;

let NS_T46A4D_WCS_SPLIT = prove
 (`!q Md lam b0 b1 b2 b3 x.
     ns_a4d_x2 Md <= x
     ==> ns_a4d_WCS q Md lam b0 b1 b2 b3 x =
         b0 * ns_a4d_W q (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_a4d_g0 lam z pow 2) x +
         b1 * ns_a4d_W q (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_l49r_b1 lam z pow 2) x +
         b2 * ns_a4d_W q (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. ns_l49r_b2 lam z pow 2) x +
         --(&1 / &2) * ns_a4d_W q (ns_a4d_x2 Md) (ns_l49r_yps Md lam) (\z. &1) x * (--(&2 * b3))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4d_WCS] THEN
  MP_TAC(BETA_RULE(ISPECL
      [`q:real`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
       `\z. ns_a4d_g0 lam z pow 2`; `\z. ns_l49r_b1 lam z pow 2`;
       `\z. ns_l49r_b2 lam z pow 2`; `\z:real. &1`;
       `b0:real`; `b1:real`; `b2:real`; `b3:real`; `&1`; `x:real`] NS_T46A4D_PULSE_INT4)) THEN
  REWRITE_TAC[NS_T46A4D_SQ_CONT; ns_a4d_x2; REAL_EXP_POS_LT] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM ns_a4d_x2]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LID; GSYM ns_a4d_x2] THEN
  REWRITE_TAC[ns_a4d_W] THEN
  REWRITE_TAC[REAL_ARITH `b0 * a + b1 * b + b2 * c + b3 * &1 = b0 * a + b1 * b + b2 * c + b3`] THEN
  DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

(* Power identities on the pulse.                                             *)
let NS_T46A4D_PULSE_POWERS = prove
 (`!x lam cp. &0 < x
     ==> x * (cp * x rpow --(&1 / &2 + lam)) = cp * x rpow (&1 / &2 - lam) /\
         x * (sqrt(&2 * x) * (cp * x rpow --(&1 / &2 + lam))) * (cp * x rpow --(&1 / &2 + lam)) =
         sqrt(&2) * cp pow 2 * x rpow (&1 / &2 - &2 * lam) /\
         x * (cp * x rpow --(&1 / &2 + lam)) pow 2 = cp pow 2 * x rpow (--(&2 * lam)) /\
         x rpow (&2 * lam) * x rpow (--(&2 * lam)) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x = x rpow &1 /\ sqrt(&2 * x) = sqrt(&2) * x rpow (&1 / &2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POW; REAL_POW_1; SQRT_MUL; REAL_POS; REAL_LT_IMP_LE; RPOW_SQRT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ASSUME `x = x rpow &1`] THEN
    REWRITE_TAC[REAL_ARITH `a * (b * c) = b * (a * c)`] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ASSUME `x = x rpow &1`] THEN
    REWRITE_TAC[REAL_ARITH `x1 * ((s * xh) * (cp * xq)) * (cp * xq') =
                            s * cp pow 2 * (x1 * (xh * (xq * xq')))`] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ASSUME `x = x rpow &1`] THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_POW_2] THEN
    REWRITE_TAC[REAL_ARITH `x1 * (cp * cp) * (xq * xq) = (cp * cp) * (x1 * (xq * xq))`] THEN
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REWRITE_TAC[REAL_ARITH `a + --a = &0`; RPOW_0]]);;

(* The normalized atoms of the point lemma.                                   *)
let ns_a4d_u = new_definition
 `ns_a4d_u Md lam b0 b1 b2 x =
    ns_a4d_WC (--(&1 / &2 + lam)) Md lam b0 b1 b2 x / x rpow (&1 / &2 - lam)`;;

let ns_a4d_jj = new_definition
 `ns_a4d_jj Md lam b0 b1 b2 x =
    ns_a4d_WC (--(&1 / &2 + &2 * lam)) Md lam b0 b1 b2 x / x rpow (&1 / &2 - &2 * lam)`;;

let ns_a4d_ss = new_definition
 `ns_a4d_ss Md lam b0 b1 b2 b3 x =
    ns_a4d_WCS (--(&1 + &2 * lam)) Md lam b0 b1 b2 b3 x * x rpow (&2 * lam)`;;

let ns_a4d_rI = new_definition
 `ns_a4d_rI Md Pstar lam h (a1:real->real) (a2:real->real) x =
    (ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) (ns_a4d_x2 Md) (&0) +
     sqrt(&2) * ns_l49r_cpatch Md Pstar lam h *
     real_integral (real_interval[ns_a4d_x2 Md,x]) (\t. t rpow (--lam))) /
    (x * (sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))))`;;

let NS_T46A4D_PT_M = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta Ad c1d c2d.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1 /\
     (Amp has_real_derivative Ad) (atreal eta) /\ (c1 has_real_derivative c1d) (atreal eta) /\
     (c2 has_real_derivative c2d) (atreal eta)
     ==> ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta =
         eta * ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) +
         x * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) * ns_l49r_f eta *
         ns_a4d_u Md lam (Amp eta) (c1 eta) (c2 eta) x /\
         ns_bp_deta (ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)) x eta =
         ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) +
         x * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) *
         ((--(&2 * eta) * ns_l49r_f eta pow 2) * ns_a4d_u Md lam (Amp eta) (c1 eta) (c2 eta) x +
          ns_l49r_f eta * ns_a4d_u Md lam Ad c1d c2d x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e /\ &0 < x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ns_l49r_ampreg]; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`] NS_T46A4D_MOM_M) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`; `Ad:real`; `c1d:real`; `c2d:real`]
                NS_T46A4D_DETA_M) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_a4d_u] THEN ASM_SIMP_TAC[NS_T46A4D_WC_SPLIT] THEN
  MP_TAC(SPECL [`x:real`; `lam:real`; `ns_l49r_cpatch Md Pstar lam h`] NS_T46A4D_PULSE_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x rpow (&1 / &2 - lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `x * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) =
               ns_l49r_cpatch Md Pstar lam h * x rpow (&1 / &2 - lam)` THEN
  UNDISCH_TAC `&0 < x rpow (&1 / &2 - lam)` THEN CONV_TAC REAL_FIELD);;

let NS_T46A4D_PT_IJS = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta Ad c1d c2d.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md <= x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1 /\
     (Amp has_real_derivative Ad) (atreal eta) /\ (c1 has_real_derivative c1d) (atreal eta) /\
     (c2 has_real_derivative c2d) (atreal eta)
     ==> ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
         ns_l49r_f eta * x *
         (sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))) *
         ns_a4d_rI Md Pstar lam h a1 a2 x /\
         ns_bp_deta (ns_momI (ns_l49r_FT Md Pstar lam h a1 a2)) x eta =
         (--(&2 * eta) * ns_l49r_f eta pow 2) * x *
         (sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))) *
         ns_a4d_rI Md Pstar lam h a1 a2 x /\
         ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta =
         &2 * eta * ns_l49r_f eta *
         ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 (ns_a4d_x2 Md) (&1) +
         ns_l49r_f eta pow 2 * x *
         (sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))) *
         (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) *
         ns_a4d_jj Md lam (Amp eta) (c1 eta) (c2 eta) x /\
         ns_bp_deta (ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2)
                             (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)) x eta =
         (&2 * ns_l49r_f eta + &2 * eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) *
         ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 (ns_a4d_x2 Md) (&1) +
         x * (sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))) *
         (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) *
         (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2) *
          ns_a4d_jj Md lam (Amp eta) (c1 eta) (c2 eta) x +
          ns_l49r_f eta pow 2 * ns_a4d_jj Md lam Ad c1d c2d x) /\
         ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta =
         eta pow 2 *
         ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 (ns_a4d_x2 Md) (&1) +
         (ns_l49r_f eta pow 2 - eta pow 2 / &4) *
         ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 (ns_a4d_x2 Md) (&0) +
         ns_l49r_f eta pow 2 * x *
         (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) pow 2 *
         ns_a4d_ss Md lam (Amp eta pow 2) (c1 eta pow 2) (c2 eta pow 2) (--(&1 / &2)) x /\
         ns_bp_deta (ns_momS (ns_l49r_FT Md Pstar lam h a1 a2)
                             (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)) x eta =
         &2 * eta *
         ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 (ns_a4d_x2 Md) (&1) +
         (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2) - eta / &2) *
         ns_momS (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                 (ns_a4d_x2 Md) (&0) +
         x * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) pow 2 *
         (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2) *
          ns_a4d_ss Md lam (Amp eta pow 2) (c1 eta pow 2) (c2 eta pow 2) (--(&1 / &2)) x +
          ns_l49r_f eta pow 2 *
          ns_a4d_ss Md lam (&2 * Amp eta * Ad) (&2 * c1 eta * c1d) (&2 * c2 eta * c2d) (&0) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e /\ &0 < x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ns_l49r_ampreg]; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`] NS_T46A4D_MOM_I) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`] NS_T46A4D_MOM_J) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`] NS_T46A4D_MOM_S) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`; `Ad:real`; `c1d:real`; `c2d:real`] th) THEN
                      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC])
   [NS_T46A4D_DETA_I; NS_T46A4D_DETA_J; NS_T46A4D_DETA_S] THEN
  REWRITE_TAC[ns_a4d_jj; ns_a4d_ss; ns_a4d_rI] THEN
  ASM_SIMP_TAC[NS_T46A4D_WC_SPLIT; NS_T46A4D_WCS_SPLIT] THEN
  MP_TAC(SPECL [`x:real`; `lam:real`; `ns_l49r_cpatch Md Pstar lam h`] NS_T46A4D_PULSE_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x rpow (&1 / &2 - &2 * lam) /\ &0 < x rpow (&2 * lam) /\
                &0 < sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[RPOW_POS_LT] THEN
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_POSITIONS) THEN
      UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN REWRITE_TAC[ns_a4d_basic] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (fun th ->
    let c = concl th in is_eq c && not(is_forall c) ||
    (try fst(dest_const(fst(strip_comb c))) = "real_lt" with _ -> false))) THEN
  CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment f15: bounds of the atoms u, us, jj, jjs, ss, sss, rI at a pulse  *)
(* point and the integration by parts identity beta u + v = Rb.              *)
(* ========================================================================= *)

let NS_T46A4D_RBF_EQ = prove
 (`!lam (Amp:real->real) (c1:real->real) (c2:real->real) eta.
     (\z. Amp eta * ns_a4d_g0 lam z + c1 eta * ns_l49r_b1 lam z + c2 eta * ns_l49r_b2 lam z) =
     (\z. ns_l49r_Rb lam Amp c1 c2 z eta)`,
  REWRITE_TAC[FUN_EQ_THM; NS_T46A4D_RB_SPLIT]);;

let NS_T46A4D_ATOM_UV = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real) K x eta d.
     ns_a4d_basic Md Pstar lam h /\ ns_a4d_Kshape K /\ ns_a4d_x2 Md <= x /\
     &0 <= Amp eta /\ Amp eta <= &6 / &5 /\ &0 <= d /\ d <= &1 / &10 /\
     abs(c1 eta) <= d /\ abs(c2 eta) <= d
     ==> (&1 / &2 - lam) * ns_a4d_u Md lam (Amp eta) (c1 eta) (c2 eta) x +
         ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                  (\z. ns_a4d_rbt lam Amp c1 c2 z eta) x / x rpow (&1 / &2 - lam) =
         ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta /\
         abs(ns_a4d_u Md lam (Amp eta) (c1 eta) (c2 eta) x) <= &14 / (&1 / &2 - lam) /\
         ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                  (\z. ns_a4d_rbt lam Amp c1 c2 z eta) x / x rpow (&1 / &2 - lam) <=
         (&6 / &5 * lam + &7 * K * d) / (&1 / &2 - lam) /\
         abs(ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                  (\z. ns_a4d_rbt lam Amp c1 c2 z eta) x / x rpow (&1 / &2 - lam)) <=
         (&6 / &5 * K * lam + &7 * K * d) / (&1 / &2 - lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4D_STAGE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md /\ &0 < x /\ &0 < &1 / &2 - lam` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x rpow (&1 / &2 - lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`K:real`; `lam:real`; `Amp:real->real`; `c1:real->real`; `c2:real->real`;
                `eta:real`; `d:real`] NS_T46A4D_RB_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&1 / &2 - lam`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
                 `\z. ns_l49r_Rb lam Amp c1 c2 z eta`; `\z. ns_a4d_rbt lam Amp c1 c2 z eta`;
                 `x:real`] NS_T46A4D_W_IBP) THEN
  ASM_REWRITE_TAC[NS_T46A4D_RB_DERIV] THEN
  REWRITE_TAC[REAL_ARITH `(&1 / &2 - lam) - &1 = --(&1 / &2 + lam)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_Rb lam Amp c1 c2 (log (ns_a4d_x2 Md) - ns_l49r_yps Md lam) eta = &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4A_RB_ZERO THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    REWRITE_TAC[ns_a4d_x2; LOG_EXP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_a4d_WC (--(&1 / &2 + lam)) Md lam (Amp eta) (c1 eta) (c2 eta) x =
                ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                         (\z. ns_l49r_Rb lam Amp c1 c2 z eta) x` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_WC; NS_T46A4D_RBF_EQ]; ALL_TAC] THEN
  REWRITE_TAC[ns_a4d_u] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`--(&1 / &2 + lam)`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
                 `\z. ns_l49r_Rb lam Amp c1 c2 z eta`; `x:real`] NS_T46A4D_W_INTEGRABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM NS_T46A4D_RBF_EQ; NS_T46A4D_RBC_CONT];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  ABBREV_TAC `WR = ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                               (\z. ns_l49r_Rb lam Amp c1 c2 z eta) x` THEN
  ABBREV_TAC `WT = ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                               (\z. ns_a4d_rbt lam Amp c1 c2 z eta) x` THEN
  SUBGOAL_THEN `&0 <= K * d /\ &1 <= K` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_a4d_Kshape K` THEN REWRITE_TAC[ns_a4d_Kshape] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs WR <= &14 * x rpow (&1 / &2 - lam) / (&1 / &2 - lam) /\
                WT <= (&6 / &5 * lam + &7 * K * d) * x rpow (&1 / &2 - lam) / (&1 / &2 - lam) /\
                abs WT <= (&6 / &5 * K * lam + &7 * K * d) * x rpow (&1 / &2 - lam) / (&1 / &2 - lam)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["WR"; "WT"] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`--(&1 / &2 + lam)`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
                     `\z. ns_l49r_Rb lam Amp c1 c2 z eta`; `x:real`; `&14`] NS_T46A4D_W_NORM) THEN
      REWRITE_TAC[REAL_ARITH `--(&1 / &2 + lam) + &1 = &1 / &2 - lam`] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN GEN_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:real` o check (is_forall o concl)) THEN ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`--(&1 / &2 + lam)`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
                     `\z. ns_a4d_rbt lam Amp c1 c2 z eta`; `x:real`;
                     `&6 / &5 * lam + &7 * K * d`] NS_T46A4D_W_NORM) THEN
      REWRITE_TAC[REAL_ARITH `--(&1 / &2 + lam) + &1 = &1 / &2 - lam`] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN CONJ_TAC THENL
       [GEN_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:real` o check (is_forall o concl)) THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      MP_TAC(ISPECL [`--(&1 / &2 + lam)`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
                     `\z. ns_a4d_rbt lam Amp c1 c2 z eta`; `x:real`;
                     `&6 / &5 * K * lam + &7 * K * d`] NS_T46A4D_W_NORM) THEN
      REWRITE_TAC[REAL_ARITH `--(&1 / &2 + lam) + &1 = &1 / &2 - lam`] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN GEN_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:real` o check (is_forall o concl)) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / &2 - lam) * WR + WT =
                x rpow (&1 / &2 - lam) * ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["WR"; "WT"] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(&1 / &2 - lam) * WR + WT =
                 x rpow (&1 / &2 - lam) * ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta` THEN
    UNDISCH_TAC `&0 < x rpow (&1 / &2 - lam)` THEN CONV_TAC REAL_FIELD;
    UNDISCH_TAC `abs WR <= &14 * x rpow (&1 / &2 - lam) / (&1 / &2 - lam)` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    UNDISCH_TAC `WT <= (&6 / &5 * lam + &7 * K * d) * x rpow (&1 / &2 - lam) / (&1 / &2 - lam)` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs WT <= (&6 / &5 * K * lam + &7 * K * d) * x rpow (&1 / &2 - lam) /
                           (&1 / &2 - lam)` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_T46A4D_SHAPE_ABS = prove
 (`!lam z. abs(ns_a4d_g0 lam z) <= &11 /\ abs(ns_l49r_b1 lam z) <= &1 /\
           abs(ns_l49r_b2 lam z) <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_a4d_g0; ns_l49r_b1; ns_l49r_b2] THEN
  MP_TAC(SPEC `lam * z` NS_T46A4D_R0_BOUNDS) THEN
  MP_TAC(SPECL [`&13 / lam - &3`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
  MP_TAC(SPECL [`&13 / lam - &1`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
  REWRITE_TAC[REAL_ARITH `&0 < &3 / &10`] THEN
  DISCH_THEN(MP_TAC o SPEC `z:real` o CONJUNCT2) THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `z:real` o CONJUNCT2) THEN STRIP_TAC THEN
  STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4D_WC_ABS = prove
 (`!q Md lam b0 b1 b2 x.
     ns_a4d_x2 Md <= x /\ &0 < q + &1
     ==> abs(ns_a4d_WC q Md lam b0 b1 b2 x) <=
         (&11 * abs b0 + abs b1 + abs b2) * x rpow (q + &1) / (q + &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4d_WC] THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:real`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
                 `\z. b0 * ns_a4d_g0 lam z + b1 * ns_l49r_b1 lam z + b2 * ns_l49r_b2 lam z`;
                 `x:real`] NS_T46A4D_W_INTEGRABLE) THEN
  ASM_REWRITE_TAC[NS_T46A4D_RBC_CONT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:real`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
                 `\z. b0 * ns_a4d_g0 lam z + b1 * ns_l49r_b1 lam z + b2 * ns_l49r_b2 lam z`;
                 `x:real`; `&11 * abs b0 + abs b1 + abs b2`] NS_T46A4D_W_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN GEN_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`lam:real`; `z:real`] NS_T46A4D_SHAPE_ABS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(b0 * ns_a4d_g0 lam z) <= abs b0 * &11 /\ abs(b1 * ns_l49r_b1 lam z) <= abs b1 * &1 /\
                abs(b2 * ns_l49r_b2 lam z) <= abs b2 * &1` MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    REAL_ARITH_TAC]);;

let NS_T46A4D_WCS_ABS = prove
 (`!q Md lam b0 b1 b2 b3 x.
     ns_a4d_x2 Md <= x /\ q + &1 < &0
     ==> abs(ns_a4d_WCS q Md lam b0 b1 b2 b3 x) <=
         (&121 * abs b0 + abs b1 + abs b2 + abs b3) * ns_a4d_x2 Md rpow (q + &1) / --(q + &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_a4d_WCS] THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. (\z. b0 * ns_a4d_g0 lam z pow 2 + b1 * ns_l49r_b1 lam z pow 2 +
                         b2 * ns_l49r_b2 lam z pow 2 + b3) real_continuous (atreal z)`
    ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`lam:real`; `z:real`] NS_T46A4D_SQ_CONT) THEN STRIP_TAC THEN
    REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC) ORELSE
           MATCH_MP_TAC REAL_CONTINUOUS_LMUL) THEN
    ASM_REWRITE_TAC[REAL_CONTINUOUS_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:real`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
                 `\z. b0 * ns_a4d_g0 lam z pow 2 + b1 * ns_l49r_b1 lam z pow 2 +
                      b2 * ns_l49r_b2 lam z pow 2 + b3`;
                 `x:real`] NS_T46A4D_W_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:real`; `ns_a4d_x2 Md`; `ns_l49r_yps Md lam`;
                 `\z. b0 * ns_a4d_g0 lam z pow 2 + b1 * ns_l49r_b1 lam z pow 2 +
                      b2 * ns_l49r_b2 lam z pow 2 + b3`;
                 `x:real`; `&121 * abs b0 + abs b1 + abs b2 + abs b3`] NS_T46A4D_W_NORM_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  GEN_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`lam:real`; `z:real`] NS_T46A4D_SHAPE_ABS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(ns_a4d_g0 lam z pow 2) <= &121 /\ abs(ns_l49r_b1 lam z pow 2) <= &1 /\
                abs(ns_l49r_b2 lam z pow 2) <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_POW] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= &11 pow 2 ==> x <= &121`) THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(b0 * ns_a4d_g0 lam z pow 2) <= abs b0 * &121 /\
                abs(b1 * ns_l49r_b1 lam z pow 2) <= abs b1 * &1 /\
                abs(b2 * ns_l49r_b2 lam z pow 2) <= abs b2 * &1` MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    REAL_ARITH_TAC]);;

(* The normalized atoms u and jj with arbitrary coefficients.                 *)
let NS_T46A4D_ATOM_U = prove
 (`!Md lam b0 b1 b2 x.
     ns_a4d_x2 Md <= x /\ &0 < lam /\ lam < &1 / &8
     ==> abs(ns_a4d_u Md lam b0 b1 b2 x) <=
         (&11 * abs b0 + abs b1 + abs b2) / (&1 / &2 - lam) /\
         abs(ns_a4d_jj Md lam b0 b1 b2 x) <=
         (&11 * abs b0 + abs b1 + abs b2) / (&1 / &2 - &2 * lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_a4d_u; ns_a4d_jj; REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs(x rpow (&1 / &2 - lam)) = x rpow (&1 / &2 - lam) /\
                &0 < x rpow (&1 / &2 - lam) /\
                abs(x rpow (&1 / &2 - &2 * lam)) = x rpow (&1 / &2 - &2 * lam) /\
                &0 < x rpow (&1 / &2 - &2 * lam)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; REAL_ABS_REFL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`--(&1 / &2 + lam)`; `Md:real`; `lam:real`; `b0:real`; `b1:real`; `b2:real`;
                  `x:real`] NS_T46A4D_WC_ABS) THEN
    REWRITE_TAC[REAL_ARITH `--(&1 / &2 + lam) + &1 = &1 / &2 - lam`] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> w <= a ==> w <= b`) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`--(&1 / &2 + &2 * lam)`; `Md:real`; `lam:real`; `b0:real`; `b1:real`;
                  `b2:real`; `x:real`] NS_T46A4D_WC_ABS) THEN
    REWRITE_TAC[REAL_ARITH `--(&1 / &2 + &2 * lam) + &1 = &1 / &2 - &2 * lam`] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> w <= a ==> w <= b`) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* The normalized atom ss with arbitrary coefficients.                        *)
let NS_T46A4D_ATOM_SS = prove
 (`!Md lam b0 b1 b2 b3 x.
     ns_a4d_x2 Md <= x /\ &0 < lam
     ==> abs(ns_a4d_ss Md lam b0 b1 b2 b3 x) <=
         (&121 * abs b0 + abs b1 + abs b2 + abs b3) *
         (ns_a4d_x2 Md rpow (--(&2 * lam)) * x rpow (&2 * lam)) / (&2 * lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_a4d_ss; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(x rpow (&2 * lam)) = x rpow (&2 * lam) /\ &0 < x rpow (&2 * lam)`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; REAL_ABS_REFL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`--(&1 + &2 * lam)`; `Md:real`; `lam:real`; `b0:real`; `b1:real`; `b2:real`;
                `b3:real`; `x:real`] NS_T46A4D_WCS_ABS) THEN
  REWRITE_TAC[REAL_ARITH `--(&1 + &2 * lam) + &1 = --(&2 * lam)`; REAL_NEG_NEG] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `((&121 * abs b0 + abs b1 + abs b2 + abs b3) *
               ns_a4d_x2 Md rpow (--(&2 * lam)) / (&2 * lam)) * x rpow (&2 * lam)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* The normalized atom rI: rI - 1/(1 - lam) is a ratio of the history to   *)
(* the growth sqrt 2 cp x^(1 - lam).                                         *)
let NS_T46A4D_ATOM_RI = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) x.
     ns_a4d_x2 Md <= x /\ &0 < lam /\ lam < &1 / &2 /\ &0 < ns_l49r_cpatch Md Pstar lam h
     ==> abs(ns_a4d_rI Md Pstar lam h a1 a2 x - inv(&1 - lam)) <=
         (abs(ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) (ns_a4d_x2 Md) (&0)) +
          &2 * sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * ns_a4d_x2 Md rpow (&1 - lam)) /
         (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x rpow (&1 - lam) /\ &0 < ns_a4d_x2 Md rpow (&1 - lam)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `x * (sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))) =
                sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:real`; `lam:real`] NS_T46A4D_POW_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`x:real`; `&1 - lam`] NS_T46A4D_RPOW_STEP) THEN
    ASM_REWRITE_TAC[REAL_ARITH `(&1 - lam) - &1 = --lam`] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`--lam`; `ns_a4d_x2 Md`; `x:real`] NS_T46A4D_POW_INT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ns_a4d_rI Md Pstar lam h a1 a2 x - inv(&1 - lam) =
    (ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) (ns_a4d_x2 Md) (&0) -
     sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * ns_a4d_x2 Md rpow (&1 - lam) * inv(&1 - lam)) /
    (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam))` SUBST1_TAC THENL
   [REWRITE_TAC[ns_a4d_rI] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `--lam + &1 = &1 - lam`] THEN
    SUBGOAL_THEN `~(sqrt(&2) = &0) /\ ~(ns_l49r_cpatch Md Pstar lam h = &0) /\
                  ~(x rpow (&1 - lam) = &0) /\ ~(&1 - lam = &0)` MP_TAC THENL
     [REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam)` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_DIV2_EQ] THEN
  SUBGOAL_THEN `&0 < sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * ns_a4d_x2 Md rpow (&1 - lam)`
    ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(&1 - lam) /\ inv(&1 - lam) <= &2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&1 / &2)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_RAT_REDUCE_CONV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * ns_a4d_x2 Md rpow (&1 - lam)) *
          inv(&1 - lam) /\
    (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * ns_a4d_x2 Md rpow (&1 - lam)) * inv(&1 - lam) <=
    (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * ns_a4d_x2 Md rpow (&1 - lam)) * &2` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f16: the point estimate.  The identities of POINT_ALG with the  *)
(* error terms bounded by the four ERR lemmas, first for pure reals, then   *)
(* at a pulse point of the template pair.                                     *)
(* ========================================================================= *)

let NS_T46A4D_E1_COMB = prove
 (`!w Rb D eta us sn pn bw bs bp.
     abs w <= bw /\ abs Rb <= &14 /\ &0 <= D /\ D <= &1 /\ abs sn <= bs /\ abs pn <= bp
     ==> abs(w * Rb - D * eta * us + sn + pn) <= &14 * bw + abs eta * abs us + bs + bp`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(w * Rb) <= bw * &14` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(D * eta * us) <= &1 * abs eta * abs us` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_ABS_MUL3_LE THEN REWRITE_TAC[REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `abs(w * Rb) <= bw * &14` THEN
  UNDISCH_TAC `abs(D * eta * us) <= &1 * abs eta * abs us` THEN
  UNDISCH_TAC `abs sn <= bs` THEN UNDISCH_TAC `abs pn <= bp` THEN REAL_ARITH_TAC);;

let NS_T46A4D_E2_COMB = prove
 (`!cc r w jq bw bj.
     &0 <= cc /\ cc <= &2 /\ abs w <= bw /\ abs jq <= bj
     ==> abs(cc * r + w + jq) <= &2 * abs r + bw + bj`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(cc * r) <= &2 * abs r` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46A4D_POINT_EST = prove
 (`!x eta h lam f P H0 Rb u us K1 rI J1 jj jjs S1 S0 ss sss Pi Pis.
     &0 < x /\ &1 / &2 <= f /\ f <= &1 /\ &0 < P /\ &0 < H0 /\ abs eta <= &1 /\
     &0 < h /\ h <= &1 / &100 /\ lam < &1 /\ abs Rb <= &14
     ==> let fd = --(&2 * eta) * f pow 2 in
         let D = &1 / &2 - h in
         let d = &1 - eta pow 2 in
         let c = &2 * D * eta pow 2 * f in
         let M = eta * K1 + x * P * f * u in
         let Ms = K1 + x * P * (fd * u + f * us) in
         let I = f * x * H0 * rI in
         let Is = fd * x * H0 * rI in
         let J = &2 * eta * f * J1 + f pow 2 * x * H0 * P * jj in
         let Js = (&2 * f + &2 * eta * fd) * J1 + x * H0 * P * (&2 * f * fd * jj + f pow 2 * jjs) in
         let S = eta pow 2 * S1 + (f pow 2 - eta pow 2 / &4) * S0 + f pow 2 * x * P pow 2 * ss in
         let Ss = &2 * eta * S1 + (&2 * f * fd - eta / &2) * S0 +
                  x * P pow 2 * (&2 * f * fd * ss + f pow 2 * sss) in
         let W1 = (&2 * D * eta * M + d * Ms) / x in
         abs((--(&1 - W1) * (P * f * Rb) + (D * (M - eta * Ms) + &4 * h * eta * S - d * Ss) / x +
              &4 * (&1 / &2 + h) * eta * Pi - d * Pis) / (P * f) - (--Rb + (D + c) * u)) <=
         &14 * (&2 * abs K1 / x + P * (&3 * abs u + abs us)) + abs eta * abs us +
         (&10 * (abs S1 + abs S0) / (x * P) + P * (&5 * abs ss + abs sss)) +
         (&5 * abs Pi + &2 * abs Pis) / P /\
         abs((--(&1 - W1) + ((&1 - h) * I - D * eta * Is - d * Js + &2 * (h - D) * eta * J) /
                            (x * (H0 * f))) - (lam - h + c) / (&1 - lam)) <=
         &2 * abs(rI - inv(&1 - lam)) + (&2 * abs K1 / x + P * (&3 * abs u + abs us)) +
         (&8 * abs J1 / (x * H0) + P * (&5 * abs jj + abs jjs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `eta:real`; `h:real`; `lam:real`; `f:real`; `P:real`; `H0:real`;
                `Rb:real`; `u:real`; `us:real`; `K1:real`; `rI:real`; `J1:real`; `jj:real`;
                `jjs:real`; `S1:real`; `S0:real`; `ss:real`; `sss:real`; `Pi:real`; `Pis:real`]
               NS_T46A4D_POINT_ALG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[REAL_ARITH `!a b e. (a + b + e) - (a + b) = e`;
              REAL_ARITH `!a e. (a + e) - a = e`] THEN
  MP_TAC(SPECL [`x:real`; `eta:real`; `h:real`; `f:real`; `P:real`; `u:real`; `us:real`;
                `K1:real`] NS_T46A4D_ERR_W) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_E1_COMB THEN
    MP_TAC(SPECL [`x:real`; `eta:real`; `h:real`; `f:real`; `P:real`; `S1:real`; `S0:real`;
                  `ss:real`; `sss:real`] NS_T46A4D_ERR_S) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`eta:real`; `h:real`; `f:real`; `P:real`; `Pi:real`; `Pis:real`]
                 NS_T46A4D_ERR_P) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `h <= &1 / &100` THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46A4D_E2_COMB THEN
    MP_TAC(SPECL [`x:real`; `eta:real`; `h:real`; `f:real`; `P:real`; `H0:real`; `J1:real`;
                  `jj:real`; `jjs:real`] NS_T46A4D_ERR_J) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`eta:real`; `f:real`] NS_T46A4D_UNIT_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 <= (&1 / &2 - h) * eta pow 2 * f /\
                  (&1 / &2 - h) * eta pow 2 * f <= &1 / &2 * &1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `h <= &1 / &100` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `h <= &1 / &100` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `&0 <= (&1 / &2 - h) * eta pow 2 * f` THEN
    UNDISCH_TAC `(&1 / &2 - h) * eta pow 2 * f <= &1 / &2 * &1` THEN
    UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `h <= &1 / &100` THEN REAL_ARITH_TAC]);;

(* The point estimate at a pulse point of the template pair, for any       *)
(* pressure map Pr: Nm / E and Qm are the ideal values up to explicit       *)
(* errors in the atoms.                                                       *)
let NS_T46A4D_PT_NQ = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta Ad c1d c2d (Pr:real^2->real^1).
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     ns_a4d_x2 Md < x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1 /\ h <= &1 / &100 /\
     (Amp has_real_derivative Ad) (atreal eta) /\ (c1 has_real_derivative c1d) (atreal eta) /\
     (c2 has_real_derivative c2d) (atreal eta) /\
     abs(ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta) <= &14
     ==> let P = ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam) in
         let f = ns_l49r_f eta in
         let H0 = sqrt(&2 * x) * P in
         let Rb = ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta in
         let u = ns_a4d_u Md lam (Amp eta) (c1 eta) (c2 eta) x in
         let us = ns_a4d_u Md lam Ad c1d c2d x in
         let K1 = ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) in
         let rI = ns_a4d_rI Md Pstar lam h a1 a2 x in
         let J1 = ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2)
                          (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) in
         let jj = ns_a4d_jj Md lam (Amp eta) (c1 eta) (c2 eta) x in
         let jjs = ns_a4d_jj Md lam Ad c1d c2d x in
         let S1 = ns_momS (ns_l49r_FT Md Pstar lam h a1 a2)
                          (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) in
         let S0 = ns_momS (ns_l49r_FT Md Pstar lam h a1 a2)
                          (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&0) in
         let ss = ns_a4d_ss Md lam (Amp eta pow 2) (c1 eta pow 2) (c2 eta pow 2) (--(&1 / &2)) x in
         let sss = ns_a4d_ss Md lam (&2 * Amp eta * Ad) (&2 * c1 eta * c1d) (&2 * c2 eta * c2d)
                             (&0) x in
         let Pi = ns_pv Pr x eta in
         let Pis = ns_peta Pr x eta in
         let c = &2 * (&1 / &2 - h) * eta pow 2 * f in
         abs(ns_bp_Nm h (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                      Pr x eta / ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta -
             (--Rb + (&1 / &2 - h + c) * u)) <=
         &14 * (&2 * abs K1 / x + P * (&3 * abs u + abs us)) + abs eta * abs us +
         (&10 * (abs S1 + abs S0) / (x * P) + P * (&5 * abs ss + abs sss)) +
         (&5 * abs Pi + &2 * abs Pis) / P /\
         abs(ns_bp_Qm h (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                      x eta - (lam - h + c) / (&1 - lam)) <=
         &2 * abs(rI - inv(&1 - lam)) + (&2 * abs K1 / x + P * (&3 * abs u + abs us)) +
         (&8 * abs J1 / (x * H0) + P * (&5 * abs jj + abs jjs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ ns_a4d_x2 Md <= x` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`] NS_T46A4D_PT_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`; `Ad:real`; `c1d:real`; `c2d:real`]
                NS_T46A4D_PT_M) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`; `Ad:real`; `c1d:real`; `c2d:real`]
                NS_T46A4D_PT_IJS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC `ns_a4d_basic Md Pstar lam h` THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam) /\
                &0 < sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)) /\
                &1 / &2 <= ns_l49r_f eta /\ ns_l49r_f eta <= &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < ns_l49r_cpatch Md Pstar lam h` ASSUME_TAC THENL
     [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_POSITIONS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4A_F_HALF THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[NS_T46A4A_F]];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ns_bp_Nm; ns_bp_Qm; ns_bp_Wm; ns_dd] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`x:real`; `eta:real`; `h:real`; `lam:real`; `ns_l49r_f eta`;
                `ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)`;
                `sqrt(&2 * x) * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))`;
                `ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta`;
                `ns_a4d_u Md lam ((Amp:real->real) eta) ((c1:real->real) eta) ((c2:real->real) eta) x`;
                `ns_a4d_u Md lam Ad c1d c2d x`;
                `ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1)`;
                `ns_a4d_rI Md Pstar lam h a1 a2 x`;
                `ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2)
                         (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1)`;
                `ns_a4d_jj Md lam ((Amp:real->real) eta) ((c1:real->real) eta) ((c2:real->real) eta) x`;
                `ns_a4d_jj Md lam Ad c1d c2d x`;
                `ns_momS (ns_l49r_FT Md Pstar lam h a1 a2)
                         (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1)`;
                `ns_momS (ns_l49r_FT Md Pstar lam h a1 a2)
                         (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&0)`;
                `ns_a4d_ss Md lam ((Amp:real->real) eta pow 2) ((c1:real->real) eta pow 2) ((c2:real->real) eta pow 2) (--(&1 / &2)) x`;
                `ns_a4d_ss Md lam (&2 * (Amp:real->real) eta * Ad) (&2 * (c1:real->real) eta * c1d) (&2 * (c2:real->real) eta * c2d)
                           (&0) x`;
                `ns_pv (Pr:real^2->real^1) x eta`; `ns_peta (Pr:real^2->real^1) x eta`]
               NS_T46A4D_POINT_EST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[REAL_MUL_LNEG] THEN DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* Fragment f17: sizes on the pulse [e^yps, xv].  With l = log lam < 0,     *)
(* Tw = -60 l and log x >= Td + 2 + Tw: P <= B0 lam^30 with                 *)
(* B0 = Pstar exp((Td + 2)/10), x2 / (x P) <= (x2 / Pstar) lam^15, the      *)
(* growth cp x^(1 - lam) >= Pstar sqrt(x2) lam^(-30), (x2/x)^(1 - lam) <=   *)
(* lam^30, x2 / x <= lam^60 and (x / x2)^(2 lam) <= e^146.                   *)
(* ========================================================================= *)

let NS_T46A4D_RPOW_EXP = prove
 (`!t a. &0 < t ==> t rpow a = exp(a * log t)`,
  SIMP_TAC[rpow]);;

let NS_T46A4D_LAM_POW = prove
 (`!lam n. &0 < lam ==> exp(&n * log lam) = lam pow n`,
  SIMP_TAC[REAL_EXP_N; EXP_LOG]);;

let NS_T46A4D_SZ_BASE = prove
 (`!Md lam x. &0 < lam /\ lam < &1 /\ exp(ns_l49r_yps Md lam) <= x /\ x <= ns_l49r_xv Md lam
     ==> &0 < x /\ ns_l49r_Td Md + &2 - &60 * log lam <= log x /\
         log x <= ns_l49r_Td Md + &2 - &60 * log lam + &13 / lam /\
         log lam < &0 /\ --(lam * log lam) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `exp(ns_l49r_yps Md lam)` THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_yps Md lam <= log x /\ log x <= ns_l49r_yend Md lam` MP_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REWRITE_TAC[GSYM ns_l49r_xv]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_l49r_yend; ns_l49r_yps; ns_l49r_Tw; LOG_INV] THEN
  DISCH_THEN(fun th -> CONJ_TAC THENL [MP_TAC th THEN REAL_ARITH_TAC; ALL_TAC] THEN
                       CONJ_TAC THENL [MP_TAC th THEN REAL_ARITH_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`lam:real`; `&1`] LOG_MONO_LT_IMP) THEN ASM_REWRITE_TAC[LOG_1];
    ALL_TAC] THEN
  MP_TAC(SPEC `inv lam` LOG_LT_X) THEN ASM_SIMP_TAC[REAL_LT_INV_EQ; LOG_INV] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `lam * --log lam <= lam * inv lam` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC);;

let NS_T46A4D_SZ_P = prove
 (`!Md Pstar lam h x.
     ns_a4d_basic Md Pstar lam h /\ exp(ns_l49r_yps Md lam) <= x /\ x <= ns_l49r_xv Md lam
     ==> ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam) <=
         (Pstar * exp((ns_l49r_Td Md + &2) / &10)) * lam pow 30`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_a4d_basic Md Pstar lam h`) THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `x:real`] NS_T46A4D_SZ_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &2) /\
                ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &2) <=
                Pstar * exp((ns_l49r_Td Md + &2) / &10)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4D_A_FACTS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam) =
                ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &2) *
                exp((&1 / &2 + lam) * (ns_l49r_Td Md + &2) + --(&1 / &2 + lam) * log x)`
    SUBST1_TAC THENL
   [ASM_SIMP_TAC[ns_l49r_cpatch; NS_T46A4D_RPOW_EXP; REAL_EXP_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE] THEN
  ASM_SIMP_TAC[GSYM NS_T46A4D_LAM_POW; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `(&1 / &2 + lam) * (ns_l49r_Td Md + &2 - &60 * log lam) <= (&1 / &2 + lam) * log x`
    MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam * --log lam` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* The growth of cp x^b from below, for b >= 0.                               *)
let NS_T46A4D_SZ_LOWER = prove
 (`!Md Pstar lam h x b.
     ns_a4d_basic Md Pstar lam h /\ exp(ns_l49r_yps Md lam) <= x /\ x <= ns_l49r_xv Md lam /\
     &0 <= b
     ==> Pstar * exp((b - &1 / &2 + lam) * (ns_l49r_Td Md + &2) - &60 * b * log lam) <=
         ns_l49r_cpatch Md Pstar lam h * x rpow b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_a4d_basic Md Pstar lam h`) THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `x:real`] NS_T46A4D_SZ_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &2) /\
                Pstar * exp(--(ns_l49r_Td Md + &2)) <= ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &2)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4D_A_FACTS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_cpatch Md Pstar lam h * x rpow b =
                ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &2) *
                exp((&1 / &2 + lam) * (ns_l49r_Td Md + &2) + b * log x)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[ns_l49r_cpatch; NS_T46A4D_RPOW_EXP; REAL_EXP_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(Pstar * exp(--(ns_l49r_Td Md + &2))) *
              exp((&1 / &2 + lam) * (ns_l49r_Td Md + &2) + b * log x)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `b * (ns_l49r_Td Md + &2 - &60 * log lam) <= b * log x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]]);;

let NS_T46A4D_SZ_XP = prove
 (`!Md Pstar lam h x.
     ns_a4d_basic Md Pstar lam h /\ exp(ns_l49r_yps Md lam) <= x /\ x <= ns_l49r_xv Md lam
     ==> ns_a4d_x2 Md / (x * (ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam))) <=
         ns_a4d_x2 Md / Pstar * lam pow 15`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_a4d_basic Md Pstar lam h`) THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `x:real`] NS_T46A4D_SZ_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`x:real`; `lam:real`; `ns_l49r_cpatch Md Pstar lam h`] NS_T46A4D_PULSE_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`; `&1 / &2 - lam`]
               NS_T46A4D_SZ_LOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `Pstar * exp(--(&15 * log lam)) <=
                ns_l49r_cpatch Md Pstar lam h * x rpow (&1 / &2 - lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `Pstar * exp(((&1 / &2 - lam) - &1 / &2 + lam) * (ns_l49r_Td Md + &2) -
                            &60 * (&1 / &2 - lam) * log lam)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&0 <= (&1 / &4 - lam) * --log lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Pstar * exp(--(&15 * log lam))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `ns_a4d_x2 Md / (Pstar * exp(--(&15 * log lam)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_DIV_LE_DIV THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN ASM_SIMP_TAC[GSYM NS_T46A4D_LAM_POW; REAL_EXP_NEG] THEN
    SUBGOAL_THEN `~(Pstar = &0) /\ ~(exp(&15 * log lam) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_EXP_NZ] THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]]);;

let NS_T46A4D_SZ_X32 = prove
 (`!Md Pstar lam h x.
     ns_a4d_basic Md Pstar lam h /\ exp(ns_l49r_yps Md lam) <= x /\ x <= ns_l49r_xv Md lam
     ==> sqrt(&2 * ns_a4d_x2 Md) * ns_a4d_x2 Md /
         (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam)) <=
         ns_a4d_x2 Md / Pstar * lam pow 30`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_a4d_basic Md Pstar lam h`) THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `x:real`] NS_T46A4D_SZ_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`; `&1 - lam`]
               NS_T46A4D_SZ_LOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `Pstar * (exp((ns_l49r_Td Md + &2) / &2) * exp(--(&30 * log lam))) <=
                ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `Pstar * exp(((&1 - lam) - &1 / &2 + lam) * (ns_l49r_Td Md + &2) -
                            &60 * (&1 - lam) * log lam)` THEN
    ASM_REWRITE_TAC[GSYM REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&0 <= (&1 / &2 - lam) * --log lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * ns_a4d_x2 Md) = sqrt(&2) * exp((ns_l49r_Td Md + &2) / &2)`
    SUBST1_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; SQRT_MUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SQRT_UNIQUE THEN REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_EXP_N] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `E2 = exp((ns_l49r_Td Md + &2) / &2)` THEN
  SUBGOAL_THEN `&0 < E2 /\ &0 < sqrt(&2) /\ &0 < exp(--(&30 * log lam))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E2" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN MATCH_MP_TAC SQRT_POS_LT THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Pstar * (E2 * exp(--(&30 * log lam)))` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(sqrt(&2) * E2) * ns_a4d_x2 Md /
                (sqrt(&2) * ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam)) =
                (E2 * ns_a4d_x2 Md) / (ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam))`
    SUBST1_TAC THENL
   [SUBGOAL_THEN `~(sqrt(&2) = &0) /\ ~(ns_l49r_cpatch Md Pstar lam h * x rpow (&1 - lam) = &0)`
      MP_TAC THENL [CONJ_TAC THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(E2 * ns_a4d_x2 Md) / (Pstar * (E2 * exp(--(&30 * log lam))))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4D_DIV_LE_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN ASM_SIMP_TAC[GSYM NS_T46A4D_LAM_POW; REAL_EXP_NEG] THEN
    SUBGOAL_THEN `~(Pstar = &0) /\ ~(E2 = &0) /\ ~(exp(&30 * log lam) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_EXP_NZ] THEN CONJ_TAC THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]]);;

let NS_T46A4D_SZ_R1 = prove
 (`!Md lam x.
     &0 < lam /\ lam < &1 / &1000 /\ exp(ns_l49r_yps Md lam) <= x /\ x <= ns_l49r_xv Md lam
     ==> ns_a4d_x2 Md rpow (&1 - lam) / x rpow (&1 - lam) <= lam pow 30 /\
         ns_a4d_x2 Md / x <= lam pow 60 /\
         ns_a4d_x2 Md rpow (--(&2 * lam)) * x rpow (&2 * lam) <= exp(&146)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `x:real`] NS_T46A4D_SZ_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md /\ log(ns_a4d_x2 Md) = ns_l49r_Td Md + &2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT; LOG_EXP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[NS_T46A4D_RPOW_EXP; GSYM REAL_EXP_SUB] THEN
    ASM_SIMP_TAC[GSYM NS_T46A4D_LAM_POW; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `(&1 - lam) * (ns_l49r_Td Md + &2 - &60 * log lam) <= (&1 - lam) * log x`
      MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (&1 / &2 - lam) * --log lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `ns_a4d_x2 Md / x = exp((ns_l49r_Td Md + &2) - log x)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_EXP_SUB; EXP_LOG] THEN REWRITE_TAC[ns_a4d_x2]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM NS_T46A4D_LAM_POW; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[NS_T46A4D_RPOW_EXP; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `(&2 * lam) * log x <=
                  (&2 * lam) * (ns_l49r_Td Md + &2 - &60 * log lam + &13 / lam)`
      MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&2 * lam * (&13 / lam) = &26` MP_TAC THENL
     [UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    UNDISCH_TAC `--(lam * log lam) <= &1` THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f18: the error terms of the point estimate are small on the     *)
(* pulse: e1 <= eps (lam + eta^2) and e2 <= eps lam once lam is small       *)
(* relative to eps and to the history constant of Md and Pstar.              *)
(* ========================================================================= *)

(* x H0 = sqrt 2 cp x^(1 - lam).                                               *)
let NS_T46A4D_XH0_EQ = prove
 (`!x lam cp. &0 < x
     ==> x * (sqrt(&2 * x) * (cp * x rpow --(&1 / &2 + lam))) = sqrt(&2) * cp * x rpow (&1 - lam)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `lam:real`] NS_T46A4D_POW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`x:real`; `&1 - lam`] NS_T46A4D_RPOW_STEP) THEN
  ASM_REWRITE_TAC[REAL_ARITH `(&1 - lam) - &1 = --lam`] THEN CONV_TAC REAL_RING);;

(* The cross term |eta| lam^(3/4) by the arithmetic-geometric mean.          *)
let NS_T46A4D_AMGM34 = prove
 (`!lam eta eps C. &0 < lam /\ &0 < eps /\ &0 < C /\ lam <= (eps / C) pow 4
     ==> C * abs eta * lam rpow (&3 / &4) <= eps * (lam + eta pow 2) / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lam rpow (&3 / &4) = sqrt lam * lam rpow (&1 / &4)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam rpow (&1 / &4)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `lam rpow (&1 / &4) <= eps / C` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `4` THEN
    ASM_SIMP_TAC[ARITH_EQ; REAL_LE_DIV; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `lam rpow (&1 / &4) pow 4 = lam` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs eta * sqrt lam <= (lam + eta pow 2) / &2` ASSUME_TAC THENL
   [MP_TAC(SPEC `abs eta - sqrt lam` REAL_LE_POW_2) THEN
    ASM_SIMP_TAC[REAL_ARITH `(a - b) pow 2 = a pow 2 - &2 * a * b + b pow 2`; SQRT_POW_2;
                 REAL_LT_IMP_LE; REAL_POW2_ABS] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(C * lam rpow (&1 / &4)) * (abs eta * sqrt lam) <= eps * ((lam + eta pow 2) / &2)`
    MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      UNDISCH_TAC `lam rpow (&1 / &4) <= eps / C` THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_ABS_POS; SQRT_POS_LE; REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[]];
    REAL_ARITH_TAC]);;

(* The final arithmetic of the two error terms.                              *)
let NS_T46A4D_NUM_FINAL = prove
 (`!lam eta eps tau B0 Hx E k1 pu eu ss1 pss ppi ri j1 pj.
     &0 <= tau /\ &0 <= B0 /\ &0 <= Hx /\ &0 <= E /\ &0 <= eps /\
     k1 <= &4 * tau /\ pu <= &108 * B0 * tau /\ eu <= eps * (lam + eta pow 2) / &2 /\
     ss1 <= &2 * (&16 + B0 pow 2) * Hx * tau /\ pss <= &583 * B0 * E * tau /\
     ppi <= &1223 * B0 * tau /\ ri <= (B0 * Hx + &2) * tau /\ j1 <= &4 * B0 * Hx * tau /\
     pj <= &162 * B0 * tau /\
     &3000 * (&1 + B0 + B0 * E + (&1 + B0 + B0 pow 2) * Hx) * tau <= eps * lam / &2
     ==> &14 * (&2 * k1 + pu) + eu + (&10 * ss1 + pss) + ppi <= eps * (lam + eta pow 2) /\
         &2 * ri + (&2 * k1 + pu) + (&8 * j1 + pj) <= eps * lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B0 * tau /\ &0 <= B0 * E * tau /\ &0 <= Hx * tau /\
                &0 <= B0 * Hx * tau /\ &0 <= B0 pow 2 * Hx * tau /\ &0 <= eps * eta pow 2`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> not (is_eq(concl th))))) THEN
  REAL_ARITH_TAC);;

(* Facts about al = lam^(3/4).                                                *)
let NS_T46A4D_AL_FACTS = prove
 (`!lam. &0 < lam /\ lam <= &1
         ==> &0 < lam rpow (&3 / &4) /\ lam rpow (&3 / &4) <= &1 /\
             lam pow 20 <= lam rpow (&3 / &4) /\ lam <= lam rpow (&3 / &4)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lam <= lam rpow (&3 / &4)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam rpow &1` THEN CONJ_TAC THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL];
      MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam:real` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC]);;

(* abs w <= N / b with N <= M <= K b gives abs w <= K.                    *)
let NS_T46A4D_DIV_HELP = prove
 (`!w N b M K. abs w <= N / b /\ &0 < b /\ N <= M /\ M <= K * b ==> abs w <= K`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `N / b` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

(* The atoms u, us, jj, jjs at a pulse point under the amplitude bounds.    *)
let NS_T46A4D_PT_ATOMS_UJ = prove
 (`!Md lam x A0 b1 b2 Ad c1d c2d.
     ns_a4d_x2 Md <= x /\ &0 < lam /\ lam < &1 / &1000 /\
     &0 <= A0 /\ A0 <= &6 / &5 /\ abs b1 <= lam pow 20 /\ abs b2 <= lam pow 20 /\
     abs Ad <= lam rpow (&3 / &4) /\ abs c1d <= lam pow 20 /\ abs c2d <= lam pow 20
     ==> abs(ns_a4d_u Md lam A0 b1 b2 x) <= &27 /\
         abs(ns_a4d_u Md lam Ad c1d c2d x) <= &27 * lam rpow (&3 / &4) /\
         abs(ns_a4d_jj Md lam A0 b1 b2 x) <= &27 /\
         abs(ns_a4d_jj Md lam Ad c1d c2d x) <= &27 * lam rpow (&3 / &4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `lam:real` NS_T46A4D_AL_FACTS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `lam pow 20 <= lam` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&11 * abs A0 + abs b1 + abs b2 <= &13202 / &1000` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 <= A0` THEN UNDISCH_TAC `A0 <= &6 / &5` THEN
    UNDISCH_TAC `abs b1 <= lam pow 20` THEN UNDISCH_TAC `abs b2 <= lam pow 20` THEN
    UNDISCH_TAC `lam pow 20 <= lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&11 * abs Ad + abs c1d + abs c2d <= &13 * lam rpow (&3 / &4)` ASSUME_TAC THENL
   [UNDISCH_TAC `abs Ad <= lam rpow (&3 / &4)` THEN UNDISCH_TAC `abs c1d <= lam pow 20` THEN
    UNDISCH_TAC `abs c2d <= lam pow 20` THEN UNDISCH_TAC `lam pow 20 <= lam rpow (&3 / &4)` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `A0:real`; `b1:real`; `b2:real`; `x:real`]
               NS_T46A4D_ATOM_U) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
    REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `Ad:real`; `c1d:real`; `c2d:real`; `x:real`]
               NS_T46A4D_ATOM_U) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
    REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < &1 / &2 - lam /\ &0 < &1 / &2 - &2 * lam /\
                &13202 / &1000 <= &27 * (&1 / &2 - lam) /\
                &13202 / &1000 <= &27 * (&1 / &2 - &2 * lam)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&13 * lam rpow (&3 / &4) <= (&27 * lam rpow (&3 / &4)) * (&1 / &2 - lam) /\
                &13 * lam rpow (&3 / &4) <= (&27 * lam rpow (&3 / &4)) * (&1 / &2 - &2 * lam)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a * &13 <= a * (&27 * b) ==> &13 * a <= (&27 * a) * b`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    (CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC]) THEN
    UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46A4D_DIV_HELP THENL
   [MAP_EVERY EXISTS_TAC [`&11 * abs A0 + abs b1 + abs b2`; `&1 / &2 - lam`; `&13202 / &1000`];
    MAP_EVERY EXISTS_TAC [`&11 * abs Ad + abs c1d + abs c2d`; `&1 / &2 - lam`;
                          `&13 * lam rpow (&3 / &4)`];
    MAP_EVERY EXISTS_TAC [`&11 * abs A0 + abs b1 + abs b2`; `&1 / &2 - &2 * lam`; `&13202 / &1000`];
    MAP_EVERY EXISTS_TAC [`&11 * abs Ad + abs c1d + abs c2d`; `&1 / &2 - &2 * lam`;
                          `&13 * lam rpow (&3 / &4)`]] THEN
  ASM_REWRITE_TAC[]);;

(* The atoms ss and sss at a pulse point under the amplitude bounds.         *)
let NS_T46A4D_PT_ATOMS_SS = prove
 (`!Md lam x A0 b1 b2 Ad c1d c2d.
     ns_a4d_x2 Md <= x /\ &0 < lam /\ lam < &1 / &1000 /\
     &0 <= A0 /\ A0 <= &6 / &5 /\ abs b1 <= lam pow 20 /\ abs b2 <= lam pow 20 /\
     abs Ad <= lam rpow (&3 / &4) /\ abs c1d <= lam pow 20 /\ abs c2d <= lam pow 20
     ==> &5 * abs(ns_a4d_ss Md lam (A0 pow 2) (b1 pow 2) (b2 pow 2) (--(&1 / &2)) x) +
         abs(ns_a4d_ss Md lam (&2 * A0 * Ad) (&2 * b1 * c1d) (&2 * b2 * c2d) (&0) x) <=
         &583 * (ns_a4d_x2 Md rpow (--(&2 * lam)) * x rpow (&2 * lam)) / lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `lam:real` NS_T46A4D_AL_FACTS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `lam pow 20 <= lam` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs b1 <= &1 / &1000 /\ abs b2 <= &1 / &1000 /\ abs c1d <= &1 / &1000 /\
                abs c2d <= &1 / &1000 /\ abs Ad <= &1 /\ abs A0 = A0` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `abs b1 <= lam pow 20` THEN UNDISCH_TAC `abs b2 <= lam pow 20` THEN
    UNDISCH_TAC `abs c1d <= lam pow 20` THEN UNDISCH_TAC `abs c2d <= lam pow 20` THEN
    UNDISCH_TAC `abs Ad <= lam rpow (&3 / &4)` THEN UNDISCH_TAC `lam rpow (&3 / &4) <= &1` THEN
    UNDISCH_TAC `lam pow 20 <= lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
    UNDISCH_TAC `&0 <= A0` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs A0 pow 2 <= (&6 / &5) pow 2 /\ abs b1 pow 2 <= (&1 / &1000) pow 2 /\
                abs b2 pow 2 <= (&1 / &1000) pow 2 /\ abs A0 * abs Ad <= &6 / &5 * &1 /\
                abs b1 * abs c1d <= &1 / &1000 * &1 / &1000 /\
                abs b2 * abs c2d <= &1 / &1000 * &1 / &1000` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&121 * abs(A0 pow 2) + abs(b1 pow 2) + abs(b2 pow 2) + abs(--(&1 / &2)) <= &175 /\
                &121 * abs(&2 * A0 * Ad) + abs(&2 * b1 * c1d) + abs(&2 * b2 * c2d) + abs(&0) <= &291`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_POW; REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_NEG] THEN
    UNDISCH_TAC `abs A0 pow 2 <= (&6 / &5) pow 2` THEN
    UNDISCH_TAC `abs b1 pow 2 <= (&1 / &1000) pow 2` THEN
    UNDISCH_TAC `abs b2 pow 2 <= (&1 / &1000) pow 2` THEN
    UNDISCH_TAC `abs A0 * abs Ad <= &6 / &5 * &1` THEN
    UNDISCH_TAC `abs b1 * abs c1d <= &1 / &1000 * &1 / &1000` THEN
    UNDISCH_TAC `abs b2 * abs c2d <= &1 / &1000 * &1 / &1000` THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_a4d_x2 Md` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (ns_a4d_x2 Md rpow (--(&2 * lam)) * x rpow (&2 * lam)) / (&2 * lam)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `A0 pow 2`; `b1 pow 2`; `b2 pow 2`; `--(&1 / &2)`;
                `x:real`] NS_T46A4D_ATOM_SS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `&2 * A0 * Ad`; `&2 * b1 * c1d`; `&2 * b2 * c2d`; `&0`;
                `x:real`] NS_T46A4D_ATOM_SS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC `Q = (ns_a4d_x2 Md rpow (--(&2 * lam)) * x rpow (&2 * lam)) / (&2 * lam)` THEN
  SUBGOAL_THEN `&583 * (ns_a4d_x2 Md rpow (--(&2 * lam)) * x rpow (&2 * lam)) / lam = &1166 * Q`
    SUBST1_TAC THENL
   [EXPAND_TAC "Q" THEN UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&121 * abs(A0 pow 2) + abs(b1 pow 2) + abs(b2 pow 2) + abs(--(&1 / &2))) * Q <= &175 * Q /\
    (&121 * abs(&2 * A0 * Ad) + abs(&2 * b1 * c1d) + abs(&2 * b2 * c2d) + abs(&0)) * Q <= &291 * Q`
    MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `abs(ns_a4d_ss Md lam (A0 pow 2) (b1 pow 2) (b2 pow 2) (--(&1 / &2)) x) <=
               (&121 * abs(A0 pow 2) + abs(b1 pow 2) + abs(b2 pow 2) + abs(--(&1 / &2))) * Q` THEN
  UNDISCH_TAC `abs(ns_a4d_ss Md lam (&2 * A0 * Ad) (&2 * b1 * c1d) (&2 * b2 * c2d) (&0) x) <=
               (&121 * abs(&2 * A0 * Ad) + abs(&2 * b1 * c1d) + abs(&2 * b2 * c2d) + abs(&0)) * Q` THEN
  REAL_ARITH_TAC);;

(* The history constant of the pulse: B0 bounds the amplitude up to the hold *)
(* and G collects the constants of the error terms.                          *)
let ns_a4d_B0 = new_definition
 `ns_a4d_B0 Md Pstar = Pstar * exp((ns_l49r_Td Md + &2) / &10)`;;

let ns_a4d_G = new_definition
 `ns_a4d_G Md Pstar =
    &1 + ns_a4d_B0 Md Pstar + ns_a4d_B0 Md Pstar * exp(&146) +
    (&1 + ns_a4d_B0 Md Pstar + ns_a4d_B0 Md Pstar pow 2) * (ns_a4d_x2 Md / Pstar)`;;

let NS_T46A4D_G_POS = prove
 (`!Md Pstar. &0 < Pstar
     ==> &0 <= ns_a4d_B0 Md Pstar /\ &0 <= ns_a4d_x2 Md / Pstar /\ &1 <= ns_a4d_G Md Pstar`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ns_a4d_B0 Md Pstar /\ &0 <= ns_a4d_x2 Md / Pstar` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_B0; ns_a4d_x2] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE];
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_a4d_G] THEN
  SUBGOAL_THEN `&0 <= ns_a4d_B0 Md Pstar * exp(&146) /\
                &0 <= (&1 + ns_a4d_B0 Md Pstar + ns_a4d_B0 Md Pstar pow 2) * (ns_a4d_x2 Md / Pstar)`
    MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(SPEC `ns_a4d_B0 Md Pstar` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* a / b <= c (d / b) from a <= c d.                                           *)
let NS_T46A4D_DIVB = prove
 (`!a b c d. &0 < b /\ a <= c * d ==> a / b <= c * (d / b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]);;

(* The error terms of PT_NQ are small on the pulse, given the amplitude      *)
(* bounds of MOMENTS, the pressure datum of PRESSURE and the thresholds      *)
(* lam <= (eps/27)^4 and 6000 G lam <= eps.                                   *)
let NS_T46A4D_PT_SMALL = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e x eta Ad c1d c2d eps.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\
     exp(ns_l49r_yps Md lam) <= x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1 /\
     &0 <= Amp eta /\ Amp eta <= &6 / &5 /\ abs(c1 eta) <= lam pow 20 /\
     abs(c2 eta) <= lam pow 20 /\
     abs Ad <= lam rpow (&3 / &4) /\ abs c1d <= lam pow 20 /\ abs c2d <= lam pow 20 /\
     (!s. abs s <= &1
          ==> (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2)
                real_integrable_on {t | &0 <= t} /\
              ns_l49r_Pi0 Md Pstar lam h s =
              --(real_integral {t | &0 <= t}
                   (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2))) /\
     &0 < eps /\ lam <= (eps / &27) pow 4 /\ &6000 * ns_a4d_G Md Pstar * lam <= eps
     ==> let P = ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam) in
         let H0 = sqrt(&2 * x) * P in
         let u = ns_a4d_u Md lam (Amp eta) (c1 eta) (c2 eta) x in
         let us = ns_a4d_u Md lam Ad c1d c2d x in
         let K1 = ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) in
         let rI = ns_a4d_rI Md Pstar lam h a1 a2 x in
         let J1 = ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2)
                          (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) in
         let jj = ns_a4d_jj Md lam (Amp eta) (c1 eta) (c2 eta) x in
         let jjs = ns_a4d_jj Md lam Ad c1d c2d x in
         let S1 = ns_momS (ns_l49r_FT Md Pstar lam h a1 a2)
                          (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1) in
         let S0 = ns_momS (ns_l49r_FT Md Pstar lam h a1 a2)
                          (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&0) in
         let ss = ns_a4d_ss Md lam (Amp eta pow 2) (c1 eta pow 2) (c2 eta pow 2) (--(&1 / &2)) x in
         let sss = ns_a4d_ss Md lam (&2 * Amp eta * Ad) (&2 * c1 eta * c1d) (&2 * c2 eta * c2d)
                             (&0) x in
         let Pi = ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_FT Md Pstar lam h a1 a2))
                        x eta in
         let Pis = ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                        (ns_l49r_FT Md Pstar lam h a1 a2)) x eta in
         &14 * (&2 * abs K1 / x + P * (&3 * abs u + abs us)) + abs eta * abs us +
         (&10 * (abs S1 + abs S0) / (x * P) + P * (&5 * abs ss + abs sss)) +
         (&5 * abs Pi + &2 * abs Pis) / P <= eps * (lam + eta pow 2) /\
         &2 * abs(rI - inv(&1 - lam)) + (&2 * abs K1 / x + P * (&3 * abs u + abs us)) +
         (&8 * abs J1 / (x * H0) + P * (&5 * abs jj + abs jjs)) <= eps * lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ASSUME `ns_a4d_basic Md Pstar lam h`) THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4d_x2 Md < x /\ ns_a4d_x2 Md <= x /\ &0 < ns_a4d_x2 Md /\ &0 < x`
    STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_a4d_x2 Md < x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `exp(ns_l49r_yps Md lam)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `ns_a4d_x2 Md` THEN
    ASM_REWRITE_TAC[ns_a4d_x2; REAL_EXP_POS_LT] THEN ASM_REWRITE_TAC[GSYM ns_a4d_x2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_l49r_cpatch Md Pstar lam h` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_POSITIONS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`] NS_T46A4D_G_POS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `x:real`; `(Amp:real->real) eta`; `(c1:real->real) eta`;
                `(c2:real->real) eta`; `Ad:real`; `c1d:real`; `c2d:real`] NS_T46A4D_PT_ATOMS_UJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `x:real`; `(Amp:real->real) eta`; `(c1:real->real) eta`;
                `(c2:real->real) eta`; `Ad:real`; `c1d:real`; `c2d:real`] NS_T46A4D_PT_ATOMS_SS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`; `e:real`]
                NS_T46A4D_HIST_BOUNDS) THEN
  ASM_REWRITE_TAC[GSYM ns_a4d_B0] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4D_HOLD_POWER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`; `e:real`;
                 `x:real`; `eta:real`] NS_T46A4D_PRESS_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4D_SZ_P) THEN
  ASM_REWRITE_TAC[GSYM ns_a4d_B0] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4D_SZ_XP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4D_SZ_X32) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `x:real`] NS_T46A4D_SZ_R1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`x:real`; `lam:real`; `ns_l49r_cpatch Md Pstar lam h`] NS_T46A4D_XH0_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`; `a2:real->real`;
                 `x:real`] NS_T46A4D_ATOM_RI) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC; DISCH_TAC]
  THEN
  MP_TAC(SPEC `lam:real` NS_T46A4D_AL_FACTS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `eta:real`; `eps:real`; `&27`] NS_T46A4D_AMGM34) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `lam pow 60 <= lam pow 15 /\ lam pow 30 <= lam pow 15 /\ lam pow 29 <= lam pow 15 /\
                &0 <= lam pow 15 /\ &0 <= lam pow 29 /\ lam pow 14 <= lam`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN REWRITE_TAC[ARITH];
      MATCH_MP_TAC REAL_POW_MONO_INV THEN REWRITE_TAC[ARITH];
      MATCH_MP_TAC REAL_POW_MONO_INV THEN REWRITE_TAC[ARITH];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
      REWRITE_TAC[ARITH]] THEN
     UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&3000 * (&1 + ns_a4d_B0 Md Pstar + ns_a4d_B0 Md Pstar * exp(&146) +
             (&1 + ns_a4d_B0 Md Pstar + ns_a4d_B0 Md Pstar pow 2) * (ns_a4d_x2 Md / Pstar)) *
    lam pow 15 <= eps * lam / &2` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ns_a4d_G] THEN
    SUBGOAL_THEN `lam pow 15 = lam pow 14 * lam` SUBST1_TAC THENL
     [MP_TAC(SPECL [`lam:real`; `14`; `1`] REAL_POW_ADD) THEN REWRITE_TAC[ARITH; REAL_POW_1];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(eps / &2) * lam pow 14` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `&3000 * ns_a4d_G Md Pstar * lam pow 14 * lam =
                    (&3000 * ns_a4d_G Md Pstar * lam) * lam pow 14` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `&6000 * ns_a4d_G Md Pstar * lam <= eps` THEN REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]];
      REWRITE_TAC[REAL_ARITH `eps * lam / &2 = (eps / &2) * lam`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < eps` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `P = ns_l49r_cpatch Md Pstar lam h * x rpow --(&1 / &2 + lam)` THEN
  ABBREV_TAC `cp = ns_l49r_cpatch Md Pstar lam h` THEN
  ABBREV_TAC `B0 = ns_a4d_B0 Md Pstar` THEN
  ABBREV_TAC `Hx = ns_a4d_x2 Md / Pstar` THEN
  ABBREV_TAC `K1 = ns_momM (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1)` THEN
  ABBREV_TAC `I0 = ns_momI (ns_l49r_FT Md Pstar lam h a1 a2) (ns_a4d_x2 Md) (&0)` THEN
  ABBREV_TAC `J1 = ns_momJ (ns_l49r_FT Md Pstar lam h a1 a2)
                           (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1)` THEN
  ABBREV_TAC `S1 = ns_momS (ns_l49r_FT Md Pstar lam h a1 a2)
                           (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&1)` THEN
  ABBREV_TAC `S0 = ns_momS (ns_l49r_FT Md Pstar lam h a1 a2)
                           (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) (ns_a4d_x2 Md) (&0)` THEN
  ABBREV_TAC `u = ns_a4d_u Md lam ((Amp:real->real) eta) ((c1:real->real) eta)
                           ((c2:real->real) eta) x` THEN
  ABBREV_TAC `us = ns_a4d_u Md lam Ad c1d c2d x` THEN
  ABBREV_TAC `jj = ns_a4d_jj Md lam ((Amp:real->real) eta) ((c1:real->real) eta)
                             ((c2:real->real) eta) x` THEN
  ABBREV_TAC `jjs = ns_a4d_jj Md lam Ad c1d c2d x` THEN
  ABBREV_TAC `ss = ns_a4d_ss Md lam ((Amp:real->real) eta pow 2) ((c1:real->real) eta pow 2)
                             ((c2:real->real) eta pow 2) (--(&1 / &2)) x` THEN
  ABBREV_TAC `sss = ns_a4d_ss Md lam (&2 * (Amp:real->real) eta * Ad)
                              (&2 * (c1:real->real) eta * c1d) (&2 * (c2:real->real) eta * c2d)
                              (&0) x` THEN
  ABBREV_TAC `rI = ns_a4d_rI Md Pstar lam h a1 a2 x` THEN
  ABBREV_TAC `Pi = ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                      (ns_l49r_FT Md Pstar lam h a1 a2)) x eta` THEN
  ABBREV_TAC `Pis = ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                         (ns_l49r_FT Md Pstar lam h a1 a2)) x eta` THEN
  ABBREV_TAC `al = lam rpow (&3 / &4)` THEN
  ABBREV_TAC `R = ns_a4d_x2 Md rpow --(&2 * lam) * x rpow (&2 * lam)` THEN
  ABBREV_TAC `X = x rpow (&1 - lam)` THEN
  ABBREV_TAC `X2 = ns_a4d_x2 Md rpow (&1 - lam)`
  THEN
  SUBGOAL_THEN `&0 < P /\ &0 < X /\ &0 < sqrt(&2)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN EXPAND_TAC "X" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[RPOW_POS_LT];
      ASM_SIMP_TAC[RPOW_POS_LT];
      MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `P <= B0 * lam pow 15` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B0 * lam pow 30` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs K1 / x <= &4 * lam pow 15` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * (ns_a4d_x2 Md / x)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_DIVB THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam pow 60` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `P * (&3 * abs u + abs us) <= &108 * B0 * lam pow 15` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(B0 * lam pow 15) * &108` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      UNDISCH_TAC `abs u <= &27` THEN UNDISCH_TAC `abs us <= &27 * al` THEN
      UNDISCH_TAC `al <= &1` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs eta * abs us <= eps * (lam + eta pow 2) / &2` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs eta * abs us <= abs eta * (&27 * al)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    UNDISCH_TAC `&27 * abs eta * al <= eps * (lam + eta pow 2) / &2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs S1 + abs S0) / (x * P) <= &2 * (&16 + B0 pow 2) * Hx * lam pow 15`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= &2 * (&16 + B0 pow 2)` ASSUME_TAC THENL
     [MP_TAC(SPEC `B0:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 * (&16 + B0 pow 2)) * (ns_a4d_x2 Md / (x * P))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_DIVB THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `abs S1 <= (&16 + B0 pow 2) * ns_a4d_x2 Md` THEN
        UNDISCH_TAC `abs S0 <= (&16 + B0 pow 2) * ns_a4d_x2 Md` THEN REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * (&16 + B0 pow 2)) * (Hx * lam pow 15)` THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `P * (&5 * abs ss + abs sss) <= &583 * B0 * exp(&146) * lam pow 15` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(B0 * lam pow 30) * (&583 * R / lam)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(B0 * lam pow 30) * (&583 * R / lam) = &583 * B0 * (R * lam pow 29)` SUBST1_TAC THENL
     [SUBGOAL_THEN `lam pow 30 = lam pow 29 * lam` SUBST1_TAC THENL
       [MP_TAC(SPECL [`lam:real`; `29`; `1`] REAL_POW_ADD) THEN REWRITE_TAC[ARITH; REAL_POW_1];
        ALL_TAC] THEN
      UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "R" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&5 * abs Pi + &2 * abs Pis) / P <= &1223 * B0 * lam pow 15` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `P * P <= (B0 * lam pow 15) * P /\ &0 <= P * P` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        REWRITE_TAC[REAL_LE_SQUARE]];
      ALL_TAC] THEN
    UNDISCH_TAC `abs Pi <= &9 / &2 * P pow 2` THEN UNDISCH_TAC `abs Pis <= &600 * P pow 2` THEN
    REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(rI - inv(&1 - lam)) <= (B0 * Hx + &2) * lam pow 15` ASSUME_TAC THENL
   [SUBGOAL_THEN `(abs I0 + &2 * sqrt(&2) * cp * X2) / (sqrt(&2) * cp * X) =
                  abs I0 / (sqrt(&2) * cp * X) + &2 * (X2 / X)` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(sqrt(&2) = &0) /\ ~(cp = &0) /\ ~(X = &0)` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs I0 / (sqrt(&2) * cp * X) <=
                  (B0 * sqrt(&2 * ns_a4d_x2 Md)) * (ns_a4d_x2 Md / (sqrt(&2) * cp * X))`
      ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_DIVB THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `abs I0 <= (sqrt (&2 * ns_a4d_x2 Md) * B0) * ns_a4d_x2 Md` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(B0 * sqrt(&2 * ns_a4d_x2 Md)) * (ns_a4d_x2 Md / (sqrt(&2) * cp * X)) <=
                  B0 * (Hx * lam pow 30)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `B0 * (Hx * lam pow 30) <= B0 * (Hx * lam pow 15)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `abs (rI - inv (&1 - lam)) <=
                 (abs I0 + &2 * sqrt (&2) * cp * X2) / (sqrt (&2) * cp * X)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs I0 / (sqrt(&2) * cp * X) <=
                 (B0 * sqrt(&2 * ns_a4d_x2 Md)) * (ns_a4d_x2 Md / (sqrt(&2) * cp * X))` THEN
    UNDISCH_TAC `(B0 * sqrt(&2 * ns_a4d_x2 Md)) * (ns_a4d_x2 Md / (sqrt(&2) * cp * X)) <=
                 B0 * (Hx * lam pow 30)` THEN
    UNDISCH_TAC `B0 * (Hx * lam pow 30) <= B0 * (Hx * lam pow 15)` THEN
    UNDISCH_TAC `X2 / X <= lam pow 30` THEN UNDISCH_TAC `lam pow 30 <= lam pow 15` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs J1 / (x * sqrt(&2 * x) * P) <= &4 * B0 * Hx * lam pow 15` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&4 * B0 * sqrt(&2 * ns_a4d_x2 Md)) * (ns_a4d_x2 Md / (sqrt(&2) * cp * X))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4D_DIVB THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `abs J1 <= (&4 * sqrt (&2 * ns_a4d_x2 Md) * B0) * ns_a4d_x2 Md` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&4 * B0) * (Hx * lam pow 30)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `(&4 * B0 * s) * q = (&4 * B0) * (s * q)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 <= B0` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&4 * B0) * (Hx * lam pow 30) <= (&4 * B0) * (Hx * lam pow 15)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 <= B0` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `P * (&5 * abs jj + abs jjs) <= &162 * B0 * lam pow 15` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(B0 * lam pow 15) * &162` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      UNDISCH_TAC `abs jj <= &27` THEN UNDISCH_TAC `abs jjs <= &27 * al` THEN
      UNDISCH_TAC `al <= &1` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4D_NUM_FINAL THEN
  MAP_EVERY EXISTS_TAC [`lam pow 15`; `B0:real`; `Hx:real`; `exp(&146)`] THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ========================================================================= *)
(* Fragment f19: the cone at a pulse point of the template pair (the four    *)
(* margins of ABS_CONE with K' = 2 K, c0 = lam / 10, Bd = 45 + 10 K).        *)
(* ========================================================================= *)

(* The shift c = 2 (1/2 - h) eta^2 f of the ideal lag.                       *)
let NS_T46A4D_C_FACTS = prove
 (`!h eta. &0 < h /\ h <= &1 / &100 /\ abs eta <= &1
     ==> &0 <= &2 * (&1 / &2 - h) * eta pow 2 * ns_l49r_f eta /\
         &2 * (&1 / &2 - h) * eta pow 2 * ns_l49r_f eta <= &1 / &2 /\
         &49 / &100 * eta pow 2 <= &2 * (&1 / &2 - h) * eta pow 2 * ns_l49r_f eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= eta pow 2 /\ eta pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_POW_2; ABS_SQUARE_LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (&1 / &2 - h) * eta pow 2 * ns_l49r_f eta =
                ((&1 - &2 * h) * eta pow 2) / (&1 + eta pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_l49r_f; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + eta pow 2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h * eta pow 2 /\ h * eta pow 2 <= (&1 / &100) * eta pow 2 /\
                eta pow 2 * eta pow 2 <= eta pow 2 * &1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* Small powers of lam.                                                       *)
let NS_T46A4D_LAM_SMALL = prove
 (`!lam K. &0 < lam /\ lam <= &1 / &1000000 /\ &1 <= K /\
           lam * (&31 + &5 * (&2 * K)) pow 2 <= &1 / &10000
     ==> &2 * lam pow 20 <= lam pow 2 /\ &7 * K * lam pow 20 <= lam pow 2 /\
         &6 / &5 * K * lam + &7 * K * lam pow 20 <= (&2 * K) * lam /\
         lam pow 20 <= &1 / &10 /\ K * lam <= &1 / &1000000`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `K * lam <= &1 / &1000000` ASSUME_TAC THENL
   [SUBGOAL_THEN `lam * (&100 * K) <= lam * (&31 + &5 * (&2 * K)) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `K:real` REAL_LE_POW_2) THEN
      REWRITE_TAC[REAL_ARITH `(&31 + &5 * (&2 * K)) pow 2 = &961 + &620 * K + &100 * K pow 2`] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `lam pow 20 <= lam pow 3 /\ lam pow 3 = lam * lam pow 2 /\ &0 <= lam pow 2 /\
                lam pow 20 <= lam` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_2; REAL_ARITH `lam pow 3 = lam * lam * lam`] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_LE_POW_2];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
      REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `lam * lam pow 2 <= &1 / &1000000 * lam pow 2 /\
                K * lam pow 20 <= K * lam pow 3 /\
                (K * lam) * lam pow 2 <= &1 / &1000000 * lam pow 2 /\
                K * lam pow 20 <= K * lam` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `K * lam pow 3 = (K * lam) * lam pow 2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K * lam /\ lam <= K * lam /\ lam pow 2 <= lam` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
      REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REAL_ARITH_TAC);;

(* The cone at a pulse point of the template pair with the amplitude bounds *)
(* of MOMENTS, the pressure datum of PRESSURE and the thresholds on lam.     *)
let NS_T46A4D_PT_CONE = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e K eps x eta.
     ns_a4d_basic Md Pstar lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2 /\ ns_a4d_Kshape K /\
     h <= lam pow 2 /\ lam <= &1 / &1000000 /\
     &0 < eps /\ eps * (&5 + &3 * (&29 + &5 * (&2 * K))) <= &1 / &10000 /\
     lam * (&31 + &5 * (&2 * K)) pow 2 <= &1 / &10000 /\
     lam <= (eps / &27) pow 4 /\ &6000 * ns_a4d_G Md Pstar * lam <= eps /\
     (!s. abs s <= &1
          ==> (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2)
                real_integrable_on {t | &0 <= t} /\
              ns_l49r_Pi0 Md Pstar lam h s =
              --(real_integral {t | &0 <= t}
                   (\t. ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) t s pow 2))) /\
     &0 <= Amp eta /\ Amp eta <= &6 / &5 /\ abs(c1 eta) <= lam pow 20 /\
     abs(c2 eta) <= lam pow 20 /\
     ns_l49r_dbound Amp eta (lam rpow (&3 / &4)) /\ ns_l49r_dbound c1 eta (lam pow 20) /\
     ns_l49r_dbound c2 eta (lam pow 20) /\
     exp(ns_l49r_yps Md lam) <= x /\ x <= ns_l49r_xv Md lam /\ abs eta <= &1
     ==> let a = ns_profa (ns_l49r_FT Md Pstar lam h a1 a2) x eta
         and bs = ns_profbs (ns_l49r_FT Md Pstar lam h a1 a2)
                            (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta
         and p1 = ns_bp_ps1m h (ns_l49r_FT Md Pstar lam h a1 a2)
                            (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta
         and p2 = ns_bp_ps2m h (ns_l49r_FT Md Pstar lam h a1 a2)
                            (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                            (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                         (ns_l49r_FT Md Pstar lam h a1 a2)) x eta in
         lam / &10 <= p1 /\ lam / &10 <= a /\ abs a <= &45 + &10 * K /\
         abs bs <= &45 + &10 * K /\ abs(p2 / p1) <= &45 + &10 * K /\
         lam / &10 <= a - bs * (p2 / p1) /\
         lam / &10 <= &2 - (&2 * bs * (p2 / p1) + bs pow 2 / a + (a - &2) * (p2 / p1) pow 2) /\
         (ns_l49r_xgood Md <= x ==> lam / &10 <= (a + bs pow 2 / a) - &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  UNDISCH_TAC `ns_l49r_dbound Amp eta (lam rpow (&3 / &4))` THEN
  REWRITE_TAC[ns_l49r_dbound] THEN DISCH_THEN(X_CHOOSE_THEN `Ad:real` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ns_l49r_dbound c1 eta (lam pow 20)` THEN
  REWRITE_TAC[ns_l49r_dbound] THEN DISCH_THEN(X_CHOOSE_THEN `c1d:real` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ns_l49r_dbound c2 eta (lam pow 20)` THEN
  REWRITE_TAC[ns_l49r_dbound] THEN DISCH_THEN(X_CHOOSE_THEN `c2d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ASSUME `ns_a4d_basic Md Pstar lam h`) THEN REWRITE_TAC[ns_a4d_basic] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_a4d_Kshape K`) THEN REWRITE_TAC[ns_a4d_Kshape] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_T46A4D_X2_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_a4d_x2 Md < x /\ &1 <= x /\ &0 < x` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_a4d_x2 Md < x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `exp(ns_l49r_yps Md lam)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= ns_a4d_x2 Md` THEN
    UNDISCH_TAC `ns_a4d_x2 Md < x` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`lam:real`; `K:real`] NS_T46A4D_LAM_SMALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `h <= &1 / &100` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam pow 2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam:real` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
      REWRITE_TAC[ARITH] THEN UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:real`; `lam:real`; `Amp:real->real`; `c1:real->real`; `c2:real->real`;
                 `eta:real`; `lam pow 20`] NS_T46A4D_RB_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `log x - ns_l49r_yps Md lam`) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `K:real`; `x:real`; `eta:real`; `lam pow 20`]
                NS_T46A4D_ATOM_UV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`; `Ad:real`; `c1d:real`; `c2d:real`;
                 `ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_FT Md Pstar lam h a1 a2)`]
                NS_T46A4D_PT_NQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `--(&2 * lam pow 20) <= ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta` THEN
    UNDISCH_TAC `ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta <= &14` THEN
    UNDISCH_TAC `lam pow 20 <= &1 / &10` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN(fun nq ->
    MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                   `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                   `e:real`; `x:real`; `eta:real`; `Ad:real`; `c1d:real`; `c2d:real`; `eps:real`]
                  NS_T46A4D_PT_SMALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN(fun sm ->
      ASSUME_TAC(MATCH_MP REAL_LE_TRANS (CONJ (CONJUNCT1 nq) (CONJUNCT1 sm))) THEN
      ASSUME_TAC(MATCH_MP REAL_LE_TRANS (CONJ (CONJUNCT2 nq) (CONJUNCT2 sm))))) THEN
  SUBGOAL_THEN `&0 < ns_l49r_cpatch Md Pstar lam h` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_POSITIONS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                 `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                 `e:real`; `x:real`; `eta:real`] NS_T46A4D_PT_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[th] THEN
    SUBGOAL_THEN `&0 < ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta` ASSUME_TAC THENL
     [REWRITE_TAC[th] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[RPOW_POS_LT];
        REWRITE_TAC[NS_T46A4A_F]];
      ALL_TAC]) THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46A4D_C_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46A4T_LH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `h <= &1 / &100` THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `N = ns_bp_Nm h (ns_l49r_FT Md Pstar lam h a1 a2)
                           (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                           (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h)
                                        (ns_l49r_FT Md Pstar lam h a1 a2)) x eta /
                  ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta` THEN
  ABBREV_TAC `Q = ns_bp_Qm h (ns_l49r_FT Md Pstar lam h a1 a2)
                           (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta` THEN
  ABBREV_TAC `Rb = ns_l49r_Rb lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta` THEN
  ABBREV_TAC `rbt = ns_a4d_rbt lam Amp c1 c2 (log x - ns_l49r_yps Md lam) eta` THEN
  ABBREV_TAC `u = ns_a4d_u Md lam ((Amp:real->real) eta) ((c1:real->real) eta)
                           ((c2:real->real) eta) x` THEN
  ABBREV_TAC `v = ns_a4d_W (--(&1 / &2 + lam)) (ns_a4d_x2 Md) (ns_l49r_yps Md lam)
                           (\z. ns_a4d_rbt lam Amp c1 c2 z eta) x / x rpow (&1 / &2 - lam)` THEN
  ABBREV_TAC `c = &2 * (&1 / &2 - h) * eta pow 2 * ns_l49r_f eta` THEN
  SUBGOAL_THEN `&1 <= &2 * K /\ &0 <= eps /\ --(lam pow 2) <= Rb /\ abs rbt <= (&2 * K) * lam /\
                v <= (&6 / &5 * lam + lam pow 2) / (&1 / &2 - lam) /\
                abs v <= (&2 * K) * lam / (&1 / &2 - lam) /\ &0 < &1 / &2 - lam`
    STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &1 / &2 - lam` ASSUME_TAC THENL
     [UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&1 <= K` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < eps` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `--(&2 * lam pow 20) <= Rb` THEN UNDISCH_TAC `&2 * lam pow 20 <= lam pow 2` THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC `abs rbt <= &6 / &5 * K * lam + &7 * K * lam pow 20` THEN
      UNDISCH_TAC `&6 / &5 * K * lam + &7 * K * lam pow 20 <= (&2 * K) * lam` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&6 / &5 * lam + &7 * K * lam pow 20) / (&1 / &2 - lam)` THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
      UNDISCH_TAC `&7 * K * lam pow 20 <= lam pow 2` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&6 / &5 * K * lam + &7 * K * lam pow 20) / (&1 / &2 - lam)` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `(&2 * K) * lam / b = ((&2 * K) * lam) / b`] THEN
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lam:real`; `h:real`; `c:real`; `eta:real`; `Rb:real`; `rbt:real`; `u:real`;
                 `v:real`; `N:real`; `Q:real`; `N - (--Rb + (&1 / &2 - h + c) * u)`;
                 `Q - (lam - h + c) / (&1 - lam)`; `&2 * K`; `eps:real`] NS_T46A4D_ABS_CONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_bp_ps2m h (ns_l49r_FT Md Pstar lam h a1 a2)
                   (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)
                   (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_FT Md Pstar lam h a1 a2)) x eta /
                ns_bp_ps1m h (ns_l49r_FT Md Pstar lam h a1 a2)
                   (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta = N / Q`
    SUBST1_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `ns_l49r_FT Md Pstar lam h a1 a2`;
                   `ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2`;
                   `ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_FT Md Pstar lam h a1 a2)`;
                   `x:real`; `eta:real`] NS_T46A4T_W_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "N" THEN EXPAND_TAC "Q" THEN REWRITE_TAC[real_div; REAL_INV_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `lam / &10 <= ns_bp_ps1m h (ns_l49r_FT Md Pstar lam h a1 a2)
                   (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_ps1m] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < ns_Lh h eta /\ &0 < Q` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `Q <= Q / ns_Lh h eta` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 * Q / ns_Lh h eta <= x * Q / ns_Lh h eta` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    UNDISCH_TAC `Q <= Q / ns_Lh h eta` THEN UNDISCH_TAC `lam / &4 <= Q` THEN
    UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs((&1 + &2 * lam) * Rb) <= &15 /\ &0 <= (--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 /
                (&2 + &2 * lam)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&15 / &14) * &14` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4D_ABS_MUL_LE THEN
        UNDISCH_TAC `--(lam pow 2) <= Rb` THEN UNDISCH_TAC `Rb <= &14` THEN
        UNDISCH_TAC `lam pow 20 <= &1 / &10` THEN UNDISCH_TAC `&0 < lam` THEN
        UNDISCH_TAC `lam < &1 / &1000` THEN UNDISCH_TAC `&2 * lam pow 20 <= lam pow 2` THEN
        SUBGOAL_THEN `lam pow 2 <= &14` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1` THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
          REAL_ARITH_TAC];
        REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN UNDISCH_TAC `&1 <= K` THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `abs((&1 + &2 * lam) * Rb) <= &15` THEN UNDISCH_TAC `abs rbt <= (&2 * K) * lam` THEN
    UNDISCH_TAC `K * lam <= &1 / &1000000` THEN UNDISCH_TAC `&1 <= K` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `abs(N / Q) <= &30 + &5 * (&2 * K)` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `&1 <= (&2 + &2 * lam) - (--(&1 + &2 * lam) * Rb + &2 * rbt) * N / Q` THEN
    UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `&1 / &10 <= &2 - (&2 * (--(&1 + &2 * lam) * Rb + &2 * rbt) * N / Q +
                 (--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / (&2 + &2 * lam) +
                 ((&2 + &2 * lam) - &2) * (N / Q) pow 2)` THEN
    UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    DISCH_TAC THEN
    UNDISCH_TAC `&0 <= (--(&1 + &2 * lam) * Rb + &2 * rbt) pow 2 / (&2 + &2 * lam)` THEN
    UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f20: the regime.  K0 is a fixed shape constant, eps0 the margin *)
(* of ABS_CONE and lam0(Md, Pstar) the smallness of lam; then NS_T46L49R_CONE_B *)
(* from MOMENTS, PRESSURE and the threshold regime (EV_AND, EV_MONO of       *)
(* ns_t46_a4tools.ml).                                                       *)
(* ========================================================================= *)

let ns_a4d_K0 = new_definition
 `ns_a4d_K0 = @K. ns_a4d_Kshape K`;;

let ns_a4d_eps0 = new_definition
 `ns_a4d_eps0 = &1 / (&10000 * (&5 + &3 * (&29 + &5 * (&2 * ns_a4d_K0))))`;;

let ns_a4d_lam0 = new_definition
 `ns_a4d_lam0 Md Pstar =
    min (&1 / &1000000)
        (min ((ns_a4d_eps0 / &27) pow 4)
             (min (ns_a4d_eps0 / (&6000 * ns_a4d_G Md Pstar))
                  (&1 / (&10000 * (&31 + &5 * (&2 * ns_a4d_K0)) pow 2))))`;;

let NS_T46A4D_K0 = prove
 (`ns_a4d_Kshape ns_a4d_K0 /\ &1 <= ns_a4d_K0 /\ &0 < ns_a4d_eps0 /\
   ns_a4d_eps0 * (&5 + &3 * (&29 + &5 * (&2 * ns_a4d_K0))) <= &1 / &10000`,
  SUBGOAL_THEN `ns_a4d_Kshape ns_a4d_K0` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_K0] THEN CONV_TAC SELECT_CONV THEN
    ACCEPT_TAC NS_T46A4D_KSHAPE_EXISTS;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_a4d_K0` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_a4d_Kshape]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_a4d_eps0] THEN
  SUBGOAL_THEN `&0 < &10000 * (&5 + &3 * (&29 + &5 * (&2 * ns_a4d_K0)))` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_01] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  UNDISCH_TAC `&0 < &10000 * (&5 + &3 * (&29 + &5 * (&2 * ns_a4d_K0)))` THEN
  CONV_TAC REAL_FIELD);;

let NS_T46A4D_LAM0 = prove
 (`!Md Pstar lam. &0 < Pstar /\ &0 < lam /\ lam <= ns_a4d_lam0 Md Pstar
     ==> lam <= &1 / &1000000 /\ lam <= (ns_a4d_eps0 / &27) pow 4 /\
         &6000 * ns_a4d_G Md Pstar * lam <= ns_a4d_eps0 /\
         lam * (&31 + &5 * (&2 * ns_a4d_K0)) pow 2 <= &1 / &10000`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`] NS_T46A4D_G_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `lam <= ns_a4d_lam0 Md Pstar` THEN REWRITE_TAC[ns_a4d_lam0; REAL_LE_MIN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < &6000 * ns_a4d_G Md Pstar /\
                &0 < (&31 + &5 * (&2 * ns_a4d_K0)) pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_T46A4D_K0 THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `lam <= ns_a4d_eps0 / (&6000 * ns_a4d_G Md Pstar)` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
    UNDISCH_TAC `lam <= &1 / (&10000 * (&31 + &5 * (&2 * ns_a4d_K0)) pow 2)` THEN
    SUBGOAL_THEN `&0 < &10000 * (&31 + &5 * (&2 * ns_a4d_K0)) pow 2` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC]);;

let NS_T46A4D_LAM0_POS = prove
 (`!Md Pstar. &0 < Pstar ==> &0 < ns_a4d_lam0 Md Pstar`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`] NS_T46A4D_G_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC NS_T46A4D_K0 THEN STRIP_TAC THEN
  REWRITE_TAC[ns_a4d_lam0; REAL_LT_MIN] THEN REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &27`];
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC]]);;

(* The threshold regime: Md, Pstar > 0, lam <= lam0(Md, Pstar), h <= lam^2.  *)
let NS_T46A4D_THR = prove
 (`ns_l49r_ev (\Md Pstar lam h. &0 < Md /\ &0 < Pstar /\ &0 < lam /\
                                lam <= ns_a4d_lam0 Md Pstar /\ &0 < h /\ h <= lam pow 2)`,
  REWRITE_TAC[ns_l49r_ev] THEN EXISTS_TAC `&1` THEN X_GEN_TAC `Md:real` THEN DISCH_TAC THEN
  EXISTS_TAC `&1` THEN X_GEN_TAC `Pstar:real` THEN DISCH_TAC THEN
  EXISTS_TAC `ns_a4d_lam0 Md Pstar` THEN
  SUBGOAL_THEN `&0 < Pstar` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_T46A4D_LAM0_POS] THEN
  X_GEN_TAC `lam:real` THEN STRIP_TAC THEN EXISTS_TAC `lam pow 2` THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  ASM_REAL_ARITH_TAC);;

(* The specific profile is the template pair of the specific amplitudes.     *)
let NS_T46A4D_FN_UN_EQ = prove
 (`!Md Pstar lam h.
     ns_l49r_Fn Md Pstar lam h =
     ns_l49r_FT Md Pstar lam h (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h) /\
     ns_l49r_Un Md Pstar lam h =
     ns_l49r_UT Md Pstar lam h (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                (ns_l49r_a2 Md Pstar lam h)`,
  REWRITE_TAC[ns_l49r_Fn; ns_l49r_Un; ns_l49r_FT; ns_l49r_UT; ns_l49r_E; ns_l49r_U]);;

(* The cone for fixed parameters in the regime.                               *)
let NS_T46A4D_CONE_FIXED = prove
 (`!Md Pstar lam h e.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam <= ns_a4d_lam0 Md Pstar /\ &0 < h /\
     h <= lam pow 2 /\ &4 <= ns_l49r_T7 lam h /\
     ns_l49r_ampreg e (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                      (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                      (ns_l49r_a2 Md Pstar lam h) /\
     (!eta. abs eta <= &1
            ==> &9 / &10 <= ns_l49r_Amp Md Pstar lam h eta /\
                ns_l49r_Amp Md Pstar lam h eta <= &6 / &5 /\
                abs(ns_l49r_c1 Md Pstar lam h eta) <= lam pow 20 /\
                abs(ns_l49r_c2 Md Pstar lam h eta) <= lam pow 20 /\
                abs(ns_l49r_a1 Md Pstar lam h eta) <= lam pow 20 /\
                abs(ns_l49r_a2 Md Pstar lam h eta) <= lam pow 20 /\
                ns_l49r_dbound (ns_l49r_Amp Md Pstar lam h) eta (lam rpow (&3 / &4)) /\
                ns_l49r_dbound (ns_l49r_c1 Md Pstar lam h) eta (lam pow 20) /\
                ns_l49r_dbound (ns_l49r_c2 Md Pstar lam h) eta (lam pow 20) /\
                ns_l49r_dbound (ns_l49r_a1 Md Pstar lam h) eta (lam pow 20) /\
                ns_l49r_dbound (ns_l49r_a2 Md Pstar lam h) eta (lam pow 20)) /\
     (!eta. abs eta <= &1
            ==> (\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta pow 2) real_integrable_on
                  {t | &0 <= t} /\
                ns_l49r_Pi0 Md Pstar lam h eta =
                --(real_integral {t | &0 <= t}
                     (\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta pow 2)))
     ==> ns_l49r_cone h (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)
                      (ns_l49r_Un Md Pstar lam h) (ns_l49r_xgood Md)
                      (exp(ns_l49r_yps Md lam)) (ns_l49r_xv Md lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC NS_T46A4D_K0 THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`] NS_T46A4D_LAM0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_a4d_basic Md Pstar lam h` ASSUME_TAC THENL
   [REWRITE_TAC[ns_a4d_basic] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `lam pow 2 <= lam * (&1 / &1000000)` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam <= &1 / &1000000` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `h <= lam pow 2` THEN UNDISCH_TAC `&0 < lam` THEN
    UNDISCH_TAC `lam <= &1 / &1000000` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NS_T46A4D_FN_UN_EQ]) THEN
  REWRITE_TAC[NS_T46A4D_FN_UN_EQ; ns_l49r_cone] THEN
  MAP_EVERY EXISTS_TAC [`lam / &10`; `&45 + &10 * ns_a4d_K0`] THEN
  CONJ_TAC THENL [UNDISCH_TAC `&0 < lam` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `eta:real` o
    check (fun th -> is_forall(concl th) && can (find_term ((=) `&9 / &10`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_l49r_Amp Md Pstar lam h eta` ASSUME_TAC THENL
   [UNDISCH_TAC `&9 / &10 <= ns_l49r_Amp Md Pstar lam h eta` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `ns_l49r_Amp Md Pstar lam h`;
                 `ns_l49r_c1 Md Pstar lam h`; `ns_l49r_c2 Md Pstar lam h`;
                 `ns_l49r_a1 Md Pstar lam h`; `ns_l49r_a2 Md Pstar lam h`; `e:real`;
                 `ns_a4d_K0`; `ns_a4d_eps0`; `x:real`; `eta:real`] NS_T46A4D_PT_CONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* NS_T46L49R_CONE_B: the normalized cone on the pulse [e^yps, xv],          *)
(* (A.28)-(A.30).                                                            *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49R_CONE_B = prove
 (`ns_l49r_ev (\Md Pstar lam h.
     ns_l49r_cone h (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)
                  (ns_l49r_Un Md Pstar lam h) (ns_l49r_xgood Md)
                  (exp(ns_l49r_yps Md lam)) (ns_l49r_xv Md lam))`,
  MP_TAC(MATCH_MP NS_T46A4T_EV_AND
          (CONJ NS_T46L49R_MOMENTS
                (MATCH_MP NS_T46A4T_EV_AND (CONJ NS_T46L49R_PRESSURE NS_T46A4D_THR)))) THEN
  MATCH_MP_TAC NS_T46A4T_EV_MONO THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46A4D_CONE_FIXED THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[]);;

