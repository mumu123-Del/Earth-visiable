(* ========================================================================= *)
(* Unit ns_t46_p410a: the analytic core of Prop 4.10, i.e. the component     *)
(* statements NS_T46P410_B1 (B.1: the axis thresholds) and NS_T46P410_B2     *)
(* (Prop B.2: the analytic stress-free axis profile).  The interface         *)
(* definitions p410_* are those of ns_t46_p410_base.ml.                      *)
(*                                                                           *)
(* Fragment f0: B.1.  The axis function H_s = D eta + d (4 eta + j0) has    *)
(* only zeros in (-j0/4, 0) on [-1,1]; at such a zero Z_s > 0 (the pressure  *)
(* term 4 A eta Pi0 dominates, - d Pi0' is positive and the rest is small);  *)
(* abs H_s + max(0, Z_s) is continuous and positive on [-1,1], so its        *)
(* minimum gives the thresholds dls and sg.                                  *)
(* ========================================================================= *)

needs "src/ns_t46_p410_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* From NS_BP_PD1_REAL of ns_t46_asm.ml, renamed: the partial derivative of *)
(* real function viewed on real^1 is its real derivative.                    *)
let NS_T46P410A_PD1_REAL = prove
 (`!g g' t. (g has_real_derivative g') (atreal t)
            ==> partial_derivative 1 (\x:real^1. lift(g(drop x))) (lift t) = lift g'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[HAS_REAL_FRECHET_DERIVATIVE_AT]) THEN
  REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_BASIS] THEN
  REAL_ARITH_TAC);;

(* A function smooth near [-1,1] is C^1 there in the real sense.            *)
let NS_T46P410A_PI0_C1 = prove
 (`!(Pi0:real->real) O.
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
     smooth_map_on O (lift o Pi0 o drop)
     ==> (!eta. abs eta <= &1
                ==> (Pi0 has_real_derivative real_derivative Pi0 eta) (atreal eta)) /\
         Pi0 real_continuous_on real_interval[-- &1,&1] /\
         (real_derivative Pi0) real_continuous_on real_interval[-- &1,&1]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE lift (real_interval[-- &1,&1]) SUBSET O` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!eta. abs eta <= &1 ==> (Pi0 has_real_derivative real_derivative Pi0 eta) (atreal eta)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_DIFFERENTIABLE; REAL_DIFFERENTIABLE_AT] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_CONTINUOUS_ON] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `O:real^1->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!eta. eta IN real_interval[-- &1,&1]
          ==> drop(partial_derivative 1 (lift o Pi0 o drop) (lift eta)) = real_derivative Pi0 eta`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `abs eta <= &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_T46P410A_PD1_REAL o C MATCH_MP (ASSUME `abs eta <= &1`)) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_EQ THEN
  EXISTS_TAC `\eta. drop(partial_derivative 1 (lift o Pi0 o drop) (lift eta))` THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  SUBGOAL_THEN `(lift o (\eta. drop(partial_derivative 1 (lift o Pi0 o drop) (lift eta))) o drop) =
                partial_derivative 1 (lift o (Pi0:real->real) o drop)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `O:real^1->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[]);;

(* The zeros of H_s on [-1,1] lie in (-j0/4, 0), with 0 < U_s < -eta.       *)
let NS_T46P410A_HS_ZERO = prove
 (`!h j0 eta. &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ abs eta <= &1 /\
              p410_Hs h j0 eta = &0
              ==> eta < &0 /\ &0 < p410_Us j0 eta /\ p410_Us j0 eta < --eta /\
                  --eta < j0 / &4 /\ &0 < ns_dd eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410_Hs; p410_Us; ns_dd] THEN STRIP_TAC THEN
  SUBGOAL_THEN `eta pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= &1 /\ x * x <= x ==> x pow 2 <= &1`) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `eta < &0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `eta pow 2 <= eta` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= ((&1 / &2 - h) - &49 / &100) * eta /\ &0 <= eta * (&1 - eta pow 2) /\
                  &0 <= j0 * (eta - eta pow 2) /\ &0 <= (&1 / &20 - j0) * eta`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(&1 / &2 - h) * eta + (&1 - eta pow 2) * (&4 * eta + j0) = &0` THEN
    UNDISCH_TAC `eta pow 2 <= eta` THEN
    MAP_EVERY UNDISCH_TAC
     [`&0 <= ((&1 / &2 - h) - &49 / &100) * eta`; `&0 <= eta * (&1 - eta pow 2)`;
      `&0 <= j0 * (eta - eta pow 2)`; `&0 <= (&1 / &20 - j0) * eta`; `&0 < j0`;
      `&0 <= eta`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 / &2 - h) * --eta` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 - eta pow 2) * (&4 * eta + j0)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&1 / &2 - h) * eta + (&1 - eta pow 2) * (&4 * eta + j0) = &0`;
      `&0 < (&1 / &2 - h) * --eta`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 * eta + j0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `&0 < (&1 - eta pow 2) * (&4 * eta + j0)` THEN
    REWRITE_TAC[REAL_NOT_LT] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `x * y <= &0 <=> &0 <= x * --y`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 - eta pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `&0 < (&1 - eta pow 2) * (&4 * eta + j0)` THEN
    REWRITE_TAC[REAL_NOT_LT] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `x * y <= &0 <=> &0 <= --x * y`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--eta < j0 / &4` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `eta pow 2 <= &1 / &6400` ASSUME_TAC THENL
   [SUBGOAL_THEN `eta pow 2 = --eta * --eta` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &80) * (&1 / &80)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&1 / &2 - h) * --eta < (&1 - eta pow 2) * --eta` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - eta pow 2) * (&4 * eta + j0) < (&1 - eta pow 2) * --eta` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&1 / &2 - h) * eta + (&1 - eta pow 2) * (&4 * eta + j0) = &0`;
      `(&1 / &2 - h) * --eta < (&1 - eta pow 2) * --eta`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ]);;

(* At a zero of H_s on [-1,1], Z_s > 0 (B.1): with e = -eta > 0 and          *)
(* U_s < e, Z_s >= -A e - 2 A e U_s^2 + 4 A e (5/8) > 0.                      *)
let NS_T46P410A_ZS_POS = prove
 (`!h Pstar (Pi0:real->real) j0 eta.
     &0 < h /\ h < &1 / &100 /\ &1 < Pstar /\ &0 < j0 /\ j0 <= &1 / &20 /\ abs eta <= &1 /\
     p410_Hs h j0 eta = &0 /\
     Pi0 eta <= --(&5 / &2 * Pstar pow 2 * inv(&1 + eta pow 2) pow 2) /\
     (?D. (Pi0 has_real_derivative D) (atreal eta) /\ &0 < eta * D)
     ==> &0 < p410_Zs h j0 Pi0 eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `eta:real`] NS_T46P410A_HS_ZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `real_derivative Pi0 eta = D` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `D < &0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `&0 < eta * D` THEN REWRITE_TAC[REAL_NOT_LT] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `x * y <= &0 <=> &0 <= --x * y`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&5 / &8 <= &5 / &2 * Pstar pow 2 * inv(&1 + eta pow 2) pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= Pstar pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 / &2 <= inv(&1 + eta pow 2)` ASSUME_TAC THENL
     [SUBGOAL_THEN `&1 / &2 = inv(&2)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      SUBGOAL_THEN `eta pow 2 <= &1` MP_TAC THENL
       [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
        SUBGOAL_THEN `&1 = &1 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        ALL_TAC] THEN
      MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 / &2) pow 2 <= inv(&1 + eta pow 2) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 * (&1 / &2) pow 2 <= Pstar pow 2 * inv(&1 + eta pow 2) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410_Us j0 eta <= &1 / &20` ASSUME_TAC THENL
   [UNDISCH_TAC `eta < &0` THEN UNDISCH_TAC `j0 <= &1 / &20` THEN
    REWRITE_TAC[p410_Us] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 / &2 + h) * --eta` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / &2 + h) * p410_Us j0 eta <= (&1 / &2 + h) * --eta` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410_Us j0 eta * p410_Us j0 eta <= &1 / &400` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &20) * (&1 / &20)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((&1 / &2 + h) * --eta) * (p410_Us j0 eta * p410_Us j0 eta) <=
                ((&1 / &2 + h) * --eta) * (&1 / &400)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_dd eta * --D` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((&1 / &2 + h) * --eta) * (&5 / &8) <=
                ((&1 / &2 + h) * --eta) * --((Pi0:real->real) eta)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p410_Zs] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 < (&1 / &2 + h) * --eta`;
    `(&1 / &2 + h) * p410_Us j0 eta <= (&1 / &2 + h) * --eta`;
    `((&1 / &2 + h) * --eta) * (p410_Us j0 eta * p410_Us j0 eta) <=
     ((&1 / &2 + h) * --eta) * (&1 / &400)`;
    `&0 <= ns_dd eta * --D`;
    `((&1 / &2 + h) * --eta) * (&5 / &8) <= ((&1 / &2 + h) * --eta) * --((Pi0:real->real) eta)`] THEN
  REAL_ARITH_TAC);;

(* abs H_s + max(0, Z_s) is continuous on [-1,1] when Pi0 is C^1 there.      *)
let NS_T46P410A_HZ_CONT = prove
 (`!h j0 (Pi0:real->real).
     Pi0 real_continuous_on real_interval[-- &1,&1] /\
     (real_derivative Pi0) real_continuous_on real_interval[-- &1,&1]
     ==> (\eta. abs(p410_Hs h j0 eta) + max (&0) (p410_Zs h j0 Pi0 eta))
           real_continuous_on real_interval[-- &1,&1]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p410_Zs; p410_Hs; p410_Us; ns_dd] THEN
  REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_ABS ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX ORELSE
          MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* B.1: the thresholds dls, sg of (B.2).                                     *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410_B1 = prove
 (`!h Pstar (Pi0:real->real) j0.
     &0 < h /\ h < &1 / &100 /\ &1 < Pstar /\ &0 < j0 /\ j0 <= &1 / &20 /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
          smooth_map_on O (lift o Pi0 o drop)) /\
     (!eta. abs eta <= &1
            ==> Pi0(--eta) = Pi0 eta /\
                Pi0 eta <= --(&5 / &2 * Pstar pow 2 * inv(&1 + eta pow 2) pow 2)) /\
     (!eta. abs eta <= &1 /\ ~(eta = &0)
            ==> ?D. (Pi0 has_real_derivative D) (atreal eta) /\ &0 < eta * D)
     ==> ?dls sg. &0 < dls /\ &0 < sg /\
                  !eta. abs eta <= &1 /\ abs(p410_Zs h j0 Pi0 eta) <= dls
                        ==> &99 / &100 < p410_chi h j0 sg eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `O:real^1->bool`] NS_T46P410A_PI0_C1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `Pi0:real->real`] NS_T46P410A_HZ_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\eta. abs(p410_Hs h j0 eta) + max (&0) (p410_Zs h j0 Pi0 eta)`;
                 `real_interval[-- &1,&1]`] REAL_CONTINUOUS_ATTAINS_INF) THEN
  ASM_REWRITE_TAC[REAL_COMPACT_INTERVAL; REAL_INTERVAL_NE_EMPTY] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < abs(p410_Hs h j0 e1) + max (&0) (p410_Zs h j0 Pi0 e1)` ASSUME_TAC THENL
   [ASM_CASES_TAC `p410_Hs h j0 e1 = &0` THENL
     [MP_TAC(SPECL [`h:real`; `j0:real`; `e1:real`] NS_T46P410A_HS_ZERO) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      MP_TAC(SPECL [`h:real`; `Pstar:real`; `Pi0:real->real`; `j0:real`; `e1:real`]
                   NS_T46P410A_ZS_POS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `abs e1 <= &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_TAC THEN UNDISCH_TAC `p410_Hs h j0 e1 = &0` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `&0 < p410_Zs h j0 Pi0 e1` THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 < abs(p410_Hs h j0 e1)` MP_TAC THENL
       [ASM_REWRITE_TAC[GSYM REAL_ABS_NZ]; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `mu = abs(p410_Hs h j0 e1) + max (&0) (p410_Zs h j0 Pi0 e1)` THEN
  MAP_EVERY EXISTS_TAC [`mu / &2`; `mu / &20`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `eta:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
    is_forall(concl th) && can (find_term (aconv `max`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `mu / &2 <= abs(p410_Hs h j0 eta)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`mu <= abs(p410_Hs h j0 eta) + max (&0) (p410_Zs h j0 Pi0 eta)`;
      `abs(p410_Zs h j0 Pi0 eta) <= mu / &2`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(mu / &2) pow 2 <= p410_Hs h j0 eta pow 2` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < mu pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[p410_chi] THEN
  SUBGOAL_THEN `&0 < p410_Hs h j0 eta pow 2 + (mu / &20) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 < y ==> &0 < x + y`) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
  MAP_EVERY UNDISCH_TAC [`(mu / &2) pow 2 <= p410_Hs h j0 eta pow 2`; `&0 < mu pow 2`] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f1 (Prop B.2, part 1): the holomorphic coefficients of the      *)
(* normalized axis system (B.14)-(B.15) in the parameter z (complex         *)
(* extension of eta), their values on the real segment, a common complex   *)
(* neighbourhood p51_odom of [-1,1] on which they are holomorphic, and the *)
(* complex axis amplitude phi_s.  The radial machinery is that of unit      *)
(* ns_p55_l51 (families real^1 -> complex -> complex).                      *)
(* ========================================================================= *)

needs "src/ns_p55_l51.ml";;

prioritize_real();;

type_invention_error := true;;

let p410a_cU = new_definition
 `p410a_cU j0 (z:complex) = Cx(&4) * z + Cx j0`;;

let p410a_cd = new_definition
 `p410a_cd (z:complex) = Cx(&1) - z pow 2`;;

let p410a_cL = new_definition
 `p410a_cL h (z:complex) = Cx(&1) - Cx(&2 * h) * z pow 2`;;

let p410a_cH = new_definition
 `p410a_cH h j0 (z:complex) = Cx(&1 / &2 - h) * z + p410a_cd z * p410a_cU j0 z`;;

let p410a_cW = new_definition
 `p410a_cW h j0 (z:complex) =
    Cx(&1) - p410a_cd z * Cx(&4) - Cx(&2) * Cx(&1 / &2 - h) * z * p410a_cU j0 z`;;

let p410a_cQ = new_definition
 `p410a_cQ h j0 sg (z:complex) = p410a_cH h j0 z pow 2 + Cx(sg pow 2)`;;

let p410a_cchi = new_definition
 `p410a_cchi h j0 sg (z:complex) = p410a_cH h j0 z pow 2 / p410a_cQ h j0 sg z`;;

let p410a_czeta = new_definition
 `p410a_czeta h j0 sg (z:complex) = --(p410a_cL h z * p410a_cH h j0 z) / p410a_cQ h j0 sg z`;;

let p410a_cZ = new_definition
 `p410a_cZ h j0 (G:complex->complex) (z:complex) =
    --(Cx(&1 / &2 + h) * (Cx(&1) - Cx(&2) * z * p410a_cU j0 z) * p410a_cU j0 z) -
    p410a_cH h j0 z * Cx(&4) - p410a_cd z * complex_derivative G z +
    Cx(&4) * Cx(&1 / &2 + h) * z * G z`;;

let p410a_cphis = new_definition
 `p410a_cphis h j0 sg Lam (z:complex) =
    cexp(Cx Lam * z *
         integral (interval[vec 0,vec 1]) (\t. p410a_czeta h j0 sg (Cx(drop t) * z)))`;;

(* ------------------------------------------------------------------------- *)
(* Values on the real axis.                                                   *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_CREAL = prove
 (`!h j0 sg t.
     p410a_cU j0 (Cx t) = Cx(p410_Us j0 t) /\
     p410a_cd (Cx t) = Cx(ns_dd t) /\
     p410a_cL h (Cx t) = Cx(ns_Lh h t) /\
     p410a_cH h j0 (Cx t) = Cx(p410_Hs h j0 t) /\
     p410a_cQ h j0 sg (Cx t) = Cx(p410_Hs h j0 t pow 2 + sg pow 2) /\
     p410a_cchi h j0 sg (Cx t) = Cx(p410_chi h j0 sg t) /\
     p410a_czeta h j0 sg (Cx t) = Cx(p410_zeta h j0 sg t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p410a_cU; p410a_cd; p410a_cL; p410a_cH; p410a_cQ; p410a_cchi; p410a_czeta;
              p410_Us; ns_dd; ns_Lh; p410_Hs; p410_chi; p410_zeta] THEN
  REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_POW; CX_DIV; CX_NEG; GSYM COMPLEX_MUL_ASSOC]);;

let NS_T46P410A_CW_REAL = prove
 (`!h j0 t. p410a_cW h j0 (Cx t) =
            Cx(&1 - ns_dd t * &4 - &2 * (&1 / &2 - h) * t * p410_Us j0 t)`,
  REWRITE_TAC[p410a_cW; p410a_cd; p410a_cU; ns_dd; p410_Us] THEN
  REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_POW; CX_DIV; GSYM COMPLEX_MUL_ASSOC]);;

(* The quadratic H_s^2 + sigma^2 is real and >= sigma^2 on the real axis.    *)
let NS_T46P410A_CQ_REAL_POS = prove
 (`!h j0 sg t. &0 < sg ==> sg pow 2 <= norm(p410a_cQ h j0 sg (Cx t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46P410A_CREAL; COMPLEX_NORM_CX] THEN
  MP_TAC(SPEC `p410_Hs h j0 t` REAL_LE_POW_2) THEN MP_TAC(SPEC `sg:real` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A tactic for holomorphy of polynomial and rational expressions in z.     *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_HOLO_TAC =
  REPEAT((MATCH_MP_TAC HOLOMORPHIC_ON_ADD ORELSE MATCH_MP_TAC HOLOMORPHIC_ON_SUB ORELSE
          MATCH_MP_TAC HOLOMORPHIC_ON_MUL ORELSE MATCH_MP_TAC HOLOMORPHIC_ON_NEG ORELSE
          MATCH_MP_TAC HOLOMORPHIC_ON_POW ORELSE MATCH_MP_TAC HOLOMORPHIC_ON_DIV ORELSE
          MATCH_MP_TAC HOLOMORPHIC_ON_INV) THEN REPEAT CONJ_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID; ETA_AX];;

let NS_T46P410A_POLY_HOLO = prove
 (`!h j0 sg s. (\z. p410a_cU j0 z) holomorphic_on s /\ (\z. p410a_cd z) holomorphic_on s /\
               (\z. p410a_cL h z) holomorphic_on s /\ (\z. p410a_cH h j0 z) holomorphic_on s /\
               (\z. p410a_cW h j0 z) holomorphic_on s /\ (\z. p410a_cQ h j0 sg z) holomorphic_on s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p410a_cU; p410a_cd; p410a_cL; p410a_cH; p410a_cW; p410a_cQ] THEN
  REPEAT CONJ_TAC THEN NS_T46P410A_HOLO_TAC);;

let NS_T46P410A_POLY_CONT = prove
 (`!h j0 sg z. (\z. p410a_cL h z) continuous at z /\ (\z. p410a_cQ h j0 sg z) continuous at z`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `(:complex)`] NS_T46P410A_POLY_HOLO) THEN
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPEC (rand(rator w)) HOLOMORPHIC_ON_IMP_CONTINUOUS_ON)) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `(:complex)`) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

(* The open neighbourhoods p51_odom r of [-1,1] are star-shaped about 0.     *)
let NS_T46P410A_ODOM_STAR = prove
 (`!r z s. z IN p51_odom r /\ &0 <= s /\ s <= &1 ==> Cx s * z IN p51_odom r`,
  REWRITE_TAC[p51_odom; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `s * t:real` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * &1 ==> x * y <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[CX_MUL; GSYM COMPLEX_SUB_LDISTRIB; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_CASES_TAC `s = &0` THENL
     [ASM_REWRITE_TAC[REAL_ABS_0; REAL_MUL_LZERO] THEN
      MP_TAC(ISPEC `z - Cx t` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&1 * norm(z - Cx t)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]]]);;

let NS_T46P410A_OPEN_NORM_GT = prove
 (`!(f:complex->complex) a. (!z. f continuous at z) ==> open {z | a < norm(f z)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. lift(norm((f:complex->complex) z))`; `{x:real^1 | x$1 > a}`]
                CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt]]);;

(* A common domain: for some r, p51_cdom (4 r) lies in the domain of the     *)
(* pressure extension and there |H_s^2 + sigma^2| > sigma^2 / 2 and         *)
(* |L| > 1/2.                                                                 *)
let NS_T46P410A_DOMAIN = prove
 (`!h j0 sg (Om:complex->bool).
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ open Om /\ (!t. abs t <= &1 ==> Cx t IN Om)
     ==> ?r. &0 < r /\ r < &1 / &8 /\ p51_cdom (&4 * r) SUBSET Om /\
             !z. z IN p51_cdom (&4 * r)
                 ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\
                     &1 / &2 < norm(p410a_cL h z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = Om INTER {z | sg pow 2 / &2 < norm(p410a_cQ h j0 sg z)} INTER
                  {z | &1 / &2 < norm(p410a_cL h z)}` THEN
  SUBGOAL_THEN `open(S:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410A_OPEN_NORM_GT THEN
    REWRITE_TAC[NS_T46P410A_POLY_CONT];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_cdom (&0) SUBSET S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; p51_cdom; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `z = Cx t` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_SUB_0; GSYM COMPLEX_NORM_ZERO] THEN
      MP_TAC(ISPEC `z - Cx t` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `sg pow 2` THEN
      ASM_SIMP_TAC[NS_T46P410A_CQ_REAL_POS] THEN
      MP_TAC(SPECL [`sg:real`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[NS_T46P410A_CREAL; COMPLEX_NORM_CX; ns_Lh] THEN
      SUBGOAL_THEN `t pow 2 <= &1` MP_TAC THENL
       [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
        SUBGOAL_THEN `&1 = &1 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `h * t pow 2 <= h * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p51_cdom (&0)`; `S:complex->bool`] NS_T46P410_THICKEN) THEN
  ASM_SIMP_TAC[NS_P55L51_CDOM_COMPACT; REAL_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d / &8) (&1 / &16)` THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
  (SUBGOAL_THEN `p51_cdom (&4 * min (d / &8) (&1 / &16)) SUBSET S` ASSUME_TAC THENL
    [REWRITE_TAC[SUBSET; p51_cdom; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `Cx t` THEN
     REWRITE_TAC[p51_cdom; IN_ELIM_THM; dist] THEN CONJ_TAC THENL
      [EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL];
       ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REAL_ARITH_TAC];
     ALL_TAC]) THENL
   [UNDISCH_TAC `p51_cdom (&4 * min (d / &8) (&1 / &16)) SUBSET S` THEN EXPAND_TAC "S" THEN
    SET_TAC[];
    UNDISCH_TAC `p51_cdom (&4 * min (d / &8) (&1 / &16)) SUBSET S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Holomorphy of the coefficients on the open neighbourhood p51_odom (4 r).  *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_COEF_HOLO = prove
 (`!h j0 sg (G:complex->complex) Om r.
     open Om /\ G holomorphic_on Om /\ p51_cdom (&4 * r) SUBSET Om /\ &0 < r /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z))
     ==> (\z. p410a_cchi h j0 sg z) holomorphic_on p51_odom (&4 * r) /\
         (\z. p410a_czeta h j0 sg z) holomorphic_on p51_odom (&4 * r) /\
         (\z. inv(p410a_cL h z)) holomorphic_on p51_odom (&4 * r) /\
         (\z. p410a_cZ h j0 G z) holomorphic_on p51_odom (&4 * r) /\
         (!Lam. (\z. p410a_cphis h j0 sg Lam z) holomorphic_on p51_odom (&4 * r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = p51_odom (&4 * r)` THEN
  SUBGOAL_THEN `open (S:complex->bool) /\ S SUBSET p51_cdom (&4 * r) /\ S SUBSET Om`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_P55L51_ODOM_OPEN; NS_P55L51_ODOM_CDOM] THEN
    ASM_MESON_TAC[SUBSET_TRANS; NS_P55L51_ODOM_CDOM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN S ==> ~(p410a_cQ h j0 sg z = Cx(&0)) /\ ~(p410a_cL h z = Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check (fun th -> is_forall(concl th) &&
      can (find_term (aconv `p410a_cQ h j0 sg`)) (concl th))) THEN
    (ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
    MP_TAC(SPEC `sg:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `S:complex->bool`] NS_T46P410A_POLY_HOLO) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(\z. p410a_czeta h j0 sg z) holomorphic_on S` ASSUME_TAC THENL
   [REWRITE_TAC[p410a_czeta] THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[p410a_cchi] THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN ASM_SIMP_TAC[];
    REWRITE_TAC[p410a_cZ] THEN
    SUBGOAL_THEN `(G:complex->complex) holomorphic_on S /\
                  complex_derivative G holomorphic_on S` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `Om:complex->bool` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE];
      ALL_TAC] THEN
    NS_T46P410A_HOLO_TAC;
    X_GEN_TAC `Lam:real` THEN REWRITE_TAC[p410a_cphis] THEN
    SUBGOAL_THEN
     `(\z. integral (interval[vec 0,vec 1]) (\t. p410a_czeta h j0 sg (Cx(drop t) * z)))
        holomorphic_on S`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1 w:complex. p410a_czeta h j0 sg (Cx(drop t) * w)`;
                     `vec 0:real^1`; `vec 1:real^1`; `S:complex->bool`]
                    NS_P55L51_HOLO_PARAM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\p:real^(1,2)finite_sum. p410a_czeta h j0 sg (Cx(drop(fstcart p)) * sndcart p)) =
          (\z. p410a_czeta h j0 sg z) o (\p. Cx(drop(fstcart p)) * sndcart p)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
           [MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
            MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_FSTCART];
            MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_SNDCART]];
          MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `S:complex->bool` THEN
          ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; FSTCART_PASTECART;
                      SNDCART_PASTECART; IN_INTERVAL_1; DROP_VEC] THEN
          REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_T46P410A_ODOM_STAR THEN
          ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
        X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(\w. p410a_czeta h j0 sg (Cx(drop t) * w)) =
                      (\z. p410a_czeta h j0 sg z) o (\w. Cx(drop t) * w)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN EXISTS_TAC `S:complex->bool` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [NS_T46P410A_HOLO_TAC;
          REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_T46P410A_ODOM_STAR THEN
          ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. cexp(Cx Lam * z * integral (interval[vec 0,vec 1])
                                 (\t. p410a_czeta h j0 sg (Cx(drop t) * z)))) =
      cexp o (\z. Cx Lam * z * integral (interval[vec 0,vec 1])
                                 (\t. p410a_czeta h j0 sg (Cx(drop t) * z)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN REWRITE_TAC[HOLOMORPHIC_ON_CEXP] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[HOLOMORPHIC_ON_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Real values of the complex amplitude and of Z_s.                           *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_INTEGRAL_REAL = prove
 (`!(g:real^1->complex).
     g integrable_on interval[vec 0,vec 1] /\
     (!t. t IN interval[vec 0,vec 1] ==> real(g t))
     ==> integral (interval[vec 0,vec 1]) g =
         Cx(real_integral (real_interval[&0,&1]) (\s. Re(g(lift s))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_P55L51_CINT_RE] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN
  REWRITE_TAC[IM_DEF] THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 <= --x ==> x = &0`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_COMPONENT_POS THEN ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[real; IM_DEF]) THEN
    ASM_SIMP_TAC[REAL_LE_REFL];
    REWRITE_TAC[GSYM VECTOR_NEG_COMPONENT] THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_NEG] THEN
    MATCH_MP_TAC INTEGRAL_COMPONENT_POS THEN
    ASM_SIMP_TAC[DIMINDEX_2; ARITH; INTEGRABLE_NEG] THEN
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[real; IM_DEF]) THEN
    ASM_SIMP_TAC[VECTOR_NEG_COMPONENT; REAL_NEG_0; REAL_LE_REFL]]);;

let NS_T46P410A_CPHIS_REAL = prove
 (`!h j0 sg Lam t. &0 < sg
                   ==> p410a_cphis h j0 sg Lam (Cx t) = Cx(p410_phis h j0 sg Lam t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_cphis; p410_phis] THEN
  SUBGOAL_THEN
   `(\u:real^1. p410a_czeta h j0 sg (Cx(drop u) * Cx t)) =
    (\u. Cx(p410_zeta h j0 sg (drop u * t)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM CX_MUL; NS_T46P410A_CREAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. p410_zeta h j0 sg x) real_continuous_on (:real)` ASSUME_TAC THENL
   [REWRITE_TAC[p410_zeta; p410_Hs; p410_Us; ns_Lh; ns_dd] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV THEN REPEAT CONJ_TAC THENL
     [REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN REPEAT CONJ_TAC) THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID];
      REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN REPEAT CONJ_TAC) THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> ~(a + b = &0)`) THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\u:real^1. Cx(p410_zeta h j0 sg (drop u * t))) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[CONTINUOUS_CX_LIFT] THEN
    SUBGOAL_THEN `(\u:real^1. lift(p410_zeta h j0 sg (drop u * t))) =
                  (lift o (\x. p410_zeta h j0 sg x) o drop) o (\u. drop u % lift t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[linear] THEN
      REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
      UNDISCH_TAC `(\x. p410_zeta h j0 sg x) real_continuous_on (:real)` THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV] THEN
      SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV; ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\u:real^1. Cx(p410_zeta h j0 sg (drop u * t))` NS_T46P410A_INTEGRAL_REAL) THEN
  ASM_REWRITE_TAC[REAL_CX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RE_CX; LIFT_DROP; GSYM CX_MUL; CX_EXP] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

let NS_T46P410A_CDERIV_REAL = prove
 (`!(G:complex->complex) (Pi0:real->real) Om t.
     open Om /\ G holomorphic_on Om /\ (!s. abs s <= &1 ==> Cx s IN Om) /\
     (!s. abs s <= &1 ==> G(Cx s) = Cx(Pi0 s)) /\ abs t < &1
     ==> complex_derivative G (Cx t) = Cx(real_derivative Pi0 t) /\
         (Pi0 has_real_derivative real_derivative Pi0 t) (atreal t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(G:complex->complex) complex_differentiable at (Cx t)` ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN EXISTS_TAC `Om:complex->bool` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `real(complex_derivative G (Cx t))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_REAL_CDERIV THEN EXISTS_TAC `&1 - abs t` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `abs s <= &1` (fun th -> ASM_SIMP_TAC[th; REAL_CX]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(Re(complex_derivative G (Cx t))) = complex_derivative G (Cx t)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM REAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(Pi0 has_real_derivative Re(complex_derivative G (Cx t))) (atreal t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_REAL_DERIVATIVE_AT_GEN THEN
    MAP_EVERY EXISTS_TAC [`G:complex->complex`; `&1 - abs t`] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_REAL_DERIVATIVE_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_CZ_REAL = prove
 (`!h j0 (G:complex->complex) (Pi0:real->real) Om t.
     open Om /\ G holomorphic_on Om /\ (!s. abs s <= &1 ==> Cx s IN Om) /\
     (!s. abs s <= &1 ==> G(Cx s) = Cx(Pi0 s)) /\ abs t < &1
     ==> p410a_cZ h j0 G (Cx t) = Cx(p410_Zs h j0 Pi0 t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`G:complex->complex`; `Pi0:real->real`; `Om:complex->bool`; `t:real`]
               NS_T46P410A_CDERIV_REAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(G:complex->complex)(Cx t) = Cx(Pi0 t)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[p410a_cZ; p410_Zs; NS_T46P410A_CREAL] THEN
  REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_NEG; CX_DIV; GSYM COMPLEX_MUL_ASSOC]);;

(* ========================================================================= *)
(* Fragment f2 (Prop B.2, part 2): weighted bounds for families on          *)
(* [0,B] x p51_odom rho (Nagumo-type weights x^k / (rho - s)^m on the closed *)
(* neighbourhoods p51_cdom s, s < rho), and their behaviour under products, *)
(* coefficients, the radial averages p51_fM, multiplication by X, sums and   *)
(* the z-derivative (Cauchy nest of ns_p55_l51).                             *)
(* ========================================================================= *)

let p410a_wb = new_definition
 `p410a_wb rho B k m A (Fm:real^1->complex->complex) <=>
    !s x w. &0 < s /\ s < rho /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
            ==> norm(Fm x w) <= A * drop x pow k / (rho - s) pow m`;;

let NS_T46P410A_IN_IB = prove
 (`!B x. x IN interval[vec 0,lift B] <=> &0 <= drop x /\ drop x <= B`,
  REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP]);;

let NS_T46P410A_WB_WEIGHT_POS = prove
 (`!rho B k m s x. s < rho /\ x IN interval[vec 0,lift B]
                   ==> &0 <= drop x pow k / (rho - s) pow m`,
  REWRITE_TAC[NS_T46P410A_IN_IB] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410A_WB_MONO = prove
 (`!rho B k m A A' (Fm:real^1->complex->complex).
     p410a_wb rho B k m A Fm /\ A <= A' ==> p410a_wb rho B k m A' Fm`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `A * drop(x:real^1) pow k / (rho - s) pow m` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `a * b / c = a * (b / c)`] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_MESON_TAC[NS_T46P410A_WB_WEIGHT_POS; REAL_ARITH `a * b / c = a * (b / c)`]);;

let NS_T46P410A_WB_ADD = prove
 (`!rho B k m A A' (Fm:real^1->complex->complex) G.
     p410a_wb rho B k m A Fm /\ p410a_wb rho B k m A' G
     ==> p410a_wb rho B k m (A + A') (\X z. Fm X z + G X z)`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((Fm:real^1->complex->complex) x w) + norm((G:real^1->complex->complex) x w)` THEN
  REWRITE_TAC[NORM_TRIANGLE] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_ARITH `(a + b) * c / d = a * c / d + b * c / d`] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[]);;

let NS_T46P410A_WB_NEG = prove
 (`!rho B k m A (Fm:real^1->complex->complex).
     p410a_wb rho B k m A Fm ==> p410a_wb rho B k m A (\X z. --(Fm X z))`,
  REWRITE_TAC[p410a_wb; NORM_NEG]);;

let NS_T46P410A_WB_ZERO = prove
 (`!rho B k m. p410a_wb rho B k m (&0) (\X:real^1 z:complex. Cx(&0))`,
  REWRITE_TAC[p410a_wb; COMPLEX_NORM_0; REAL_MUL_LZERO; real_div; REAL_LE_REFL]);;

let NS_T46P410A_WB_MUL = prove
 (`!rho B k1 m1 k2 m2 A1 A2 (Fm:real^1->complex->complex) G.
     p410a_wb rho B k1 m1 A1 Fm /\ p410a_wb rho B k2 m2 A2 G
     ==> p410a_wb rho B (k1 + k2) (m1 + m2) (A1 * A2) (\X z. Fm X z * G X z)`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(A1 * drop(x:real^1) pow k1 / (rho - s) pow m1) *
              (A2 * drop x pow k2 / (rho - s) pow m2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE];
    REWRITE_TAC[REAL_POW_ADD; real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC]);;

let NS_T46P410A_WB_COEF = prove
 (`!rho B k m A cb (c:complex->complex) (Fm:real^1->complex->complex).
     (!w. w IN p51_odom rho ==> norm(c w) <= cb) /\ p410a_wb rho B k m A Fm /\ &0 <= A
     ==> p410a_wb rho B k m (cb * A) (\X z. c z * Fm X z)`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom rho` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `rho:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(c * a) * b / d = c * (a * b / d)`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE]);;

let NS_T46P410A_WB_UPM = prove
 (`!rho B k m A (Fm:real^1->complex->complex).
     p410a_wb rho B k m A Fm /\ &0 <= A /\ &0 < rho
     ==> p410a_wb rho B k (m + 1) (rho * A) Fm`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `A * drop(x:real^1) pow k / (rho - s) pow m` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 <= A * drop(x:real^1) pow k / (rho - s) pow (m + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `a * b / c = a * (b / c)`] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_MESON_TAC[NS_T46P410A_WB_WEIGHT_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `A * drop(x:real^1) pow k / (rho - s) pow m =
                (A * drop x pow k / (rho - s) pow (m + 1)) * (rho - s)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    SUBGOAL_THEN `~(rho - s = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~((rho - s) pow m = &0)` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(rho * A) * x / d = (A * x / d) * rho`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410A_WB_DOWNK = prove
 (`!rho B k m A (Fm:real^1->complex->complex).
     p410a_wb rho B (k + 1) m A Fm /\ &0 <= A
     ==> p410a_wb rho B k m (B * A) Fm`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `A * drop(x:real^1) pow (k + 1) / (rho - s) pow m` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 <= A * drop(x:real^1) pow k / (rho - s) pow m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `a * b / c = a * (b / c)`] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_MESON_TAC[NS_T46P410A_WB_WEIGHT_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1;
              REAL_ARITH `A * (x * y) / d = (A * x / d) * y /\ (B * A) * x / d = (A * x / d) * B`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_T46P410A_IN_IB]);;

let NS_T46P410A_WB_FX = prove
 (`!rho B k m A (Fm:real^1->complex->complex).
     p410a_wb rho B k m A Fm /\ &0 <= A
     ==> p410a_wb rho B (k + 1) m A (p51_fX Fm)`,
  REWRITE_TAC[p410a_wb; p51_fX] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `&0 <= drop(x:real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46P410A_IN_IB]; ALL_TAC] THEN
  ASM_REWRITE_TAC[real_abs] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1;
              REAL_ARITH `A * (x * y) / d = y * (A * x / d)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]);;

let NS_T46P410A_WB_FM = prove
 (`!rho B j k m A (Fm:real^1->complex->complex).
     p51_fcont B (p51_odom rho) Fm /\ p410a_wb rho B k m A Fm
     ==> p410a_wb rho B k m (A / &(k + j + 1)) (p51_fM j Fm)`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom rho` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `rho:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom rho`; `j:num`; `Fm:real^1->complex->complex`;
                 `x:real^1`; `w:complex`; `A / (rho - s) pow m`; `k:num`]
                NS_P55L51_FM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `A * drop(y:real^1) pow k / (rho - s) pow m` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ARITH_RULE `k + j + 1 = k + j + 1`] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_T46P410A_WB_FZ = prove
 (`!rho B k m A (Fm:real^1->complex->complex).
     (!x. x IN interval[vec 0,lift B] ==> Fm x holomorphic_on p51_odom rho) /\
     p410a_wb rho B k m A Fm /\ &0 <= A
     ==> p410a_wb rho B k (m + 1) (&3 * &(m + 1) * A) (p51_fZ Fm)`,
  REWRITE_TAC[p410a_wb; p51_fZ] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(Fm:real^1->complex->complex) x`; `A * drop(x:real^1) pow k`; `m:num`;
                 `rho:real`; `s:real`] NS_P55L51_CAUCHY_NEST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_MESON_TAC[NS_T46P410A_IN_IB];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`s':real`; `x:real^1`; `w':complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC]];
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f3 (Prop B.2, part 3): termwise radial averages of series, and  *)
(* the resolvent R0 of the leading angular term: T c Fm = I M1 (c Fm) and   *)
(* R0 c H = sum over n of T^n H solves Phi = H + T c Phi (Volterra, no loss *)
(* of eta-derivatives, factorially convergent).                              *)
(* ========================================================================= *)

(* Termwise radial average of a pointwise convergent series of continuous   *)
(* families with bounded partial sums (dominated convergence).               *)
let NS_T46P410A_SERIES_FM = prove
 (`!B O k (G:num->real^1->complex->complex) (S:real^1->complex->complex) X z D.
     (!n. p51_fcont B O (G n)) /\ z IN O /\ X IN interval[vec 0,lift B] /\
     (!x. x IN interval[vec 0,lift B] ==> ((\n. G n x z) sums S x z) (from 0)) /\
     (!N x. x IN interval[vec 0,lift B] ==> norm(vsum(0..N) (\n. G n x z)) <= D)
     ==> ((\n. p51_fM k (G n) X z) sums p51_fM k S X z) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sums; FROM_0; INTER_UNIV] THEN
  SUBGOAL_THEN
   `!N. vsum(0..N) (\n. p51_fM k ((G:num->real^1->complex->complex) n) X z) =
        integral (interval[vec 0,vec 1])
          (\t. Cx(drop t pow k) * vsum(0..N) (\n. G n (drop t % X) z))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[p51_fM] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\n:num t:real^1. Cx(drop t pow k) * (G:num->real^1->complex->complex) n (drop t % X) z`;
      `interval[vec 0:real^1,vec 1]`; `0..N`] INTEGRAL_VSUM)) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG]];
    ALL_TAC] THEN
  REWRITE_TAC[p51_fM] THEN
  MP_TAC(ISPECL
   [`\N t. Cx(drop t pow k) * vsum(0..N) (\n. (G:num->real^1->complex->complex) n (drop t % X) z)`;
    `\t. Cx(drop t pow k) * (S:real^1->complex->complex) (drop t % X) z`;
    `\t:real^1. lift D`; `interval[vec 0:real^1,vec 1]`] DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN MATCH_MP_TAC INTEGRABLE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INTEGRABLE_CONST];
    MAP_EVERY X_GEN_TAC [`N:num`; `t:real^1`] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; LIFT_DROP] THEN
    SUBGOAL_THEN `&0 <= drop t /\ drop t <= &1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(t:real^1) IN interval[vec 0,vec 1]` THEN
      REWRITE_TAC[IN_INTERVAL_1; DROP_VEC]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 * norm(vsum(0..N) (\n. (G:num->real^1->complex->complex) n (drop t % X) z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POW] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_LID] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NS_P55L51_SCALE_IN_IB THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `drop t % (X:real^1)` o check (fun th ->
      is_forall(concl th) && can (find_term (aconv `S:real^1->complex->complex`)) (concl th))) THEN
    ASM_SIMP_TAC[NS_P55L51_SCALE_IN_IB] THEN REWRITE_TAC[sums; FROM_0; INTER_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* The operator T and its powers.                                            *)
(* ------------------------------------------------------------------------- *)

let p410a_T = new_definition
 `p410a_T (c:complex->complex) (Fm:real^1->complex->complex) =
    p51_famI (p51_fM 1 (\X z. c z * Fm X z))`;;

let p410a_Tn = define
 `(p410a_Tn (c:complex->complex) 0 (H:real^1->complex->complex) = H) /\
  (p410a_Tn c (SUC n) H = p410a_T c (p410a_Tn c n H))`;;

let NS_T46P410A_T_FCONT = prove
 (`!B O (c:complex->complex) (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ c holomorphic_on O /\ p51_fcont B O Fm
     ==> p51_fcont B O (p410a_T c Fm)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_T; p51_famI] THEN
  MATCH_MP_TAC NS_P55L51_FCONT_XM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_P55L51_FCONT_M THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN ASM_SIMP_TAC[NS_P55L51_FCONT_CONST]);;

let NS_T46P410A_TN_FCONT = prove
 (`!B O (c:complex->complex) (H:real^1->complex->complex) n.
     &0 < B /\ open O /\ c holomorphic_on O /\ p51_fcont B O H
     ==> p51_fcont B O (p410a_Tn c n H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[p410a_Tn; NS_T46P410A_T_FCONT]);;

(* Pointwise bound of T (fixed z): |c z| <= cb and |Fm x z| <= a x^m.        *)
let NS_T46P410A_T_PTBOUND = prove
 (`!B O (c:complex->complex) (Fm:real^1->complex->complex) z a cb m.
     &0 < B /\ open O /\ c holomorphic_on O /\ p51_fcont B O Fm /\ z IN O /\
     norm(c z) <= cb /\ &0 <= a /\
     (!x. x IN interval[vec 0,lift B] ==> norm(Fm x z) <= a * drop x pow m)
     ==> !X. X IN interval[vec 0,lift B]
             ==> norm(p410a_T c Fm X z) <= cb * a * drop X pow (m + 1) / &((m + 1) * (m + 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_T; p51_famI; p51_fX] THEN
  SUBGOAL_THEN `p51_fcont B O (\X z. (c:complex->complex) z * (Fm:real^1->complex->complex) X z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN ASM_SIMP_TAC[NS_P55L51_FCONT_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN interval[vec 0,lift B]
                    ==> norm(p51_fM 1 (\X z. (c:complex->complex) z *
                                          (Fm:real^1->complex->complex) X z) x z) <=
                        (cb * a) * drop x pow m / &(m + 1 + 1)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FM_BOUND THEN
    EXISTS_TAC `B:real` THEN EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(p51_fM 0 (p51_fM 1 (\X z. (c:complex->complex) z *
                                      (Fm:real^1->complex->complex) X z)) X z) <=
                ((cb * a) / &(m + 1 + 1)) * drop X pow m / &(m + 0 + 1)` MP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FM_BOUND THEN
    EXISTS_TAC `B:real` THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_M] THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real^1`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `&0 <= drop(X:real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46P410A_IN_IB]; ALL_TAC] THEN
  ASM_REWRITE_TAC[real_abs] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(X:real^1) * ((cb * a) / &(m + 1 + 1)) * drop X pow m / &(m + 0 + 1)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; real_div; REAL_INV_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN REAL_ARITH_TAC);;

let NS_T46P410A_TN_PTBOUND = prove
 (`!B O (c:complex->complex) (H:real^1->complex->complex) z a cb m.
     &0 < B /\ open O /\ c holomorphic_on O /\ p51_fcont B O H /\ z IN O /\
     norm(c z) <= cb /\ &0 <= a /\ &0 <= cb /\
     (!x. x IN interval[vec 0,lift B] ==> norm(H x z) <= a * drop x pow m)
     ==> !n x. x IN interval[vec 0,lift B]
               ==> norm(p410a_Tn c n H x z) <= a * cb pow n * drop x pow (m + n) / &(FACT n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[p410a_Tn; real_pow; FACT; ADD_CLAUSES; REAL_DIV_1; REAL_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_Tn] THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `c:complex->complex`;
                 `p410a_Tn c n (H:real^1->complex->complex)`; `z:complex`;
                 `a * cb pow n / &(FACT n)`; `cb:real`; `m + n:num`] NS_T46P410A_T_PTBOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410A_TN_FCONT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real^1`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^1`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  SUBGOAL_THEN `&0 <= drop(x:real^1)` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
    REWRITE_TAC[NS_T46P410A_IN_IB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a * cb pow (SUC n) * drop(x:real^1) pow (m + SUC n)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&(FACT n) = &0) /\ ~(&(((m + n) + 1) * ((m + n) + 2)) = &0) /\ ~(&(SUC n) = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ; FACT_NZ; MULT_EQ_0] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `cb * (a * cb pow n / &(FACT n)) * drop(x:real^1) pow ((m + n) + 1) / &(((m + n) + 1) * ((m + n) + 2)) =
    (a * cb pow (SUC n) * drop x pow (m + SUC n)) * inv(&(FACT n) * &(((m + n) + 1) * ((m + n) + 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(m + n) + 1 = m + SUC n`; real_pow] THEN
    UNDISCH_TAC `~(&(FACT n) = &0)` THEN UNDISCH_TAC `~(&(((m + n) + 1) * ((m + n) + 2)) = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a * cb pow (SUC n) * drop(x:real^1) pow (m + SUC n) / &(FACT(SUC n)) =
    (a * cb pow (SUC n) * drop x pow (m + SUC n)) * inv(&(SUC n) * &(FACT n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FACT; GSYM REAL_OF_NUM_MUL; real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LT] THEN
    MATCH_MP_TAC(ARITH_RULE `~(x = 0) ==> 0 < x`) THEN
    REWRITE_TAC[MULT_EQ_0; FACT_NZ] THEN ARITH_TAC;
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `FACT n * SUC n` THEN CONJ_TAC THENL
     [REWRITE_TAC[MULT_SYM; LE_REFL];
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `((m + n) + 1) * 1` THEN
      CONJ_TAC THENL [ARITH_TAC; MATCH_MP_TAC LE_MULT2 THEN ARITH_TAC]]]);;

(* The real exponential series in the form used by SERIES_BOUND.            *)
let NS_T46P410A_EXP_SUMS = prove
 (`!t. ((\n. lift(t pow n / &(FACT n))) sums lift(exp t)) (from 0)`,
  GEN_TAC THEN MP_TAC(SPEC `Cx t` CEXP_CONVERGES) THEN
  SUBGOAL_THEN `linear (\z:complex. lift(Re z))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; RE_ADD; RE_CMUL; LIFT_ADD; LIFT_CMUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C CONJ (ASSUME `linear (\z:complex. lift(Re z))`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP SERIES_LINEAR) THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_DIV; RE_CX; GSYM CX_EXP]);;

(* Partial sums of a nonnegative real series are bounded by its sum.         *)
let NS_T46P410A_PARTIAL_LE = prove
 (`!(g:num->real) S. (!n. &0 <= g n) /\ ((lift o g) sums lift S) (from 0)
                     ==> !N. sum(0..N) g <= S`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[sums; FROM_0; INTER_UNIV]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`sequentially`; `\n. vsum(0..n) (lift o (g:num->real))`; `lift S`;
                 `sum(0..N) (g:num->real)`] LIM_DROP_LBOUND) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `M:num` THEN DISCH_TAC THEN
  REWRITE_TAC[DROP_VSUM; o_DEF; LIFT_DROP; ETA_AX] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_NUMSEG] THEN ASM_ARITH_TAC);;

let p410a_R0 = new_definition
 `p410a_R0 (c:complex->complex) (H:real^1->complex->complex) =
    \X z. infsum (from 0) (\n. p410a_Tn c n H X z)`;;

(* Pointwise facts on the resolvent series at one z.                         *)
let NS_T46P410A_R0_PT = prove
 (`!B O (c:complex->complex) (H:real^1->complex->complex) z a cb m.
     &0 < B /\ open O /\ c holomorphic_on O /\ p51_fcont B O H /\ z IN O /\
     norm(c z) <= cb /\ &0 <= a /\ &0 <= cb /\
     (!x. x IN interval[vec 0,lift B] ==> norm(H x z) <= a * drop x pow m)
     ==> !X. X IN interval[vec 0,lift B]
             ==> ((\n. p410a_Tn c n H X z) sums p410a_R0 c H X z) (from 0) /\
                 norm(p410a_R0 c H X z) <= a * exp(cb * B) * drop X pow m /\
                 (!N. norm(vsum(0..N) (\n. p410a_Tn c n H X z)) <=
                      a * exp(cb * B) * drop X pow m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `X:real^1` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `c:complex->complex`; `H:real^1->complex->complex`;
                 `z:complex`; `a:real`; `cb:real`; `m:num`] NS_T46P410A_TN_PTBOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= drop(X:real^1) /\ drop X <= B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46P410A_IN_IB]; ALL_TAC] THEN
  ABBREV_TAC `g = \n. a * drop(X:real^1) pow m * (cb * drop X) pow n / &(FACT n)` THEN
  SUBGOAL_THEN `!n. norm(p410a_Tn c n (H:real^1->complex->complex) X z) <= g n /\ &0 <= g n`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "g" THEN BETA_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `X:real^1`] o check (fun th ->
        is_forall(concl th) && can (find_term (aconv `FACT`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
      REWRITE_TAC[REAL_POW_ADD; REAL_POW_MUL] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `((lift o g) sums lift(a * drop(X:real^1) pow m * exp(cb * drop X))) (from 0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    MP_TAC(SPEC `cb * drop(X:real^1)` NS_T46P410A_EXP_SUMS) THEN
    DISCH_THEN(MP_TAC o SPEC `a * drop(X:real^1) pow m` o MATCH_MP SERIES_CMUL) THEN
    REWRITE_TAC[o_DEF; GSYM LIFT_CMUL] THEN REWRITE_TAC[REAL_MUL_ASSOC; real_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `a * drop(X:real^1) pow m * exp(cb * drop X) <= a * exp(cb * B) * drop X pow m`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(a * drop(X:real^1) pow m) * exp(cb * drop X) <=
                  (a * drop X pow m) * exp(cb * B)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE];
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\n. p410a_Tn c n (H:real^1->complex->complex) X z) sums p410a_R0 c H X z) (from 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410a_R0] THEN REWRITE_TAC[SUMS_INFSUM] THEN
    MATCH_MP_TAC SUMMABLE_COMPARISON THEN EXISTS_TAC `g:num->real` THEN
    REWRITE_TAC[summable] THEN
    CONJ_TAC THENL [EXISTS_TAC `lift(a * drop(X:real^1) pow m * exp(cb * drop X))` THEN
                    ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `0` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `a * drop(X:real^1) pow m * exp(cb * drop X)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SERIES_BOUND THEN
    MAP_EVERY EXISTS_TAC [`\n. p410a_Tn c n (H:real^1->complex->complex) X z`; `g:num->real`;
                          `from 0`] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `N:num` THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `a * drop(X:real^1) pow m * exp(cb * drop X)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum(0..N) (g:num->real)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[FINITE_NUMSEG];
      MP_TAC(ISPECL [`g:num->real`; `a * drop(X:real^1) pow m * exp(cb * drop X)`]
                    NS_T46P410A_PARTIAL_LE) THEN
      ASM_SIMP_TAC[]]]);;

let NS_T46P410A_FM_VSUM = prove
 (`!B O k (G:num->real^1->complex->complex) N X z.
     (!n. p51_fcont B O (G n)) /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fM k (\x z. vsum(0..N) (\n. G n x z)) X z = vsum(0..N) (\n. p51_fM k (G n) X z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fM] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\n:num t:real^1. Cx(drop t pow k) * (G:num->real^1->complex->complex) n (drop t % X) z`;
    `interval[vec 0:real^1,vec 1]`; `0..N`] INTEGRAL_VSUM)) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG]]);;

let NS_T46P410A_R0_FCONT = prove
 (`!B r0 (c:complex->complex) (H:real^1->complex->complex) a cb m.
     &0 < B /\ &0 < r0 /\ c holomorphic_on p51_odom r0 /\ p51_fcont B (p51_odom r0) H /\
     (!w. w IN p51_odom r0 ==> norm(c w) <= cb) /\ &0 <= a /\ &0 <= cb /\
     (!x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(H x w) <= a * drop x pow m)
     ==> p51_fcont B (p51_odom r0) (p410a_R0 c H)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_R0] THEN
  MATCH_MP_TAC NS_P55L51_LIMIT_FCONT THEN
  MAP_EVERY EXISTS_TAC [`a * B pow m`; `cb * r0 / &2`] THEN BETA_TAC THEN
  SUBGOAL_THEN `&0 <= a * B pow m /\ &0 <= cb * r0 / &2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. p51_fcont B (p51_odom r0) (p410a_Tn c n (H:real^1->complex->complex))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46P410A_TN_FCONT THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `s:real`; `x:real^1`; `w:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom r0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r0`; `c:complex->complex`; `H:real^1->complex->complex`;
                 `w:complex`; `a:real`; `cb:real`; `m:num`] NS_T46P410A_TN_PTBOUND) THEN
  ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `x:real^1`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  SUBGOAL_THEN `&0 <= drop(x:real^1) /\ drop x <= B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46P410A_IN_IB]; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_POW_ADD] THEN
  REWRITE_TAC[REAL_ARITH `a * c * (x * y) * f = (a * x) * (c * y) * f`;
              REAL_ARITH `(a * b) * p * f = (a * b) * p * f`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_LE_INV_EQ; REAL_POS];
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
    REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < r0 - s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&2 * (cb * r0 * inv(&2)) * B * inv(r0 - s) = (cb * B) * (r0 / (r0 - s))`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `cb * B` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC]]);;

(* The resolvent identity R0 H = H + T (R0 H).                                *)
let NS_T46P410A_R0_EQ = prove
 (`!B r0 (c:complex->complex) (H:real^1->complex->complex) a cb m.
     &0 < B /\ &0 < r0 /\ c holomorphic_on p51_odom r0 /\ p51_fcont B (p51_odom r0) H /\
     (!w. w IN p51_odom r0 ==> norm(c w) <= cb) /\ &0 <= a /\ &0 <= cb /\
     (!x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(H x w) <= a * drop x pow m)
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
               ==> p410a_R0 c H X z = H X z + p410a_T c (p410a_R0 c H) X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r0`; `c:complex->complex`; `H:real^1->complex->complex`;
                 `z:complex`; `a:real`; `cb:real`; `m:num`] NS_T46P410A_R0_PT) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x N. x IN interval[vec 0,lift B]
                      ==> norm(vsum(0..N) (\n. p410a_Tn c n (H:real^1->complex->complex) x z)) <= (a * exp(cb * B) * B pow m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `a * exp(cb * B) * drop(x:real^1) pow m` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_MESON_TAC[NS_T46P410A_IN_IB];
    ALL_TAC] THEN
  ABBREV_TAC `G = \n x w. (c:complex->complex) w * p410a_Tn c n (H:real^1->complex->complex) x w` THEN
  SUBGOAL_THEN `!n. p51_fcont B (p51_odom r0) ((G:num->real^1->complex->complex) n)` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "G" THEN MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_CONST; NS_T46P410A_TN_FCONT; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN interval[vec 0,lift B]
                    ==> ((\n. (G:num->real^1->complex->complex) n x z) sums
                         ((c:complex->complex) z * p410a_R0 c H x z)) (from 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN BETA_TAC THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N x. x IN interval[vec 0,lift B]
                      ==> norm(vsum(0..N) (\n. (G:num->real^1->complex->complex) n x z)) <= cb * (a * exp(cb * B) * B pow m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN BETA_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN interval[vec 0,lift B]
        ==> ((\n. p51_fM 1 ((G:num->real^1->complex->complex) n) x z) sums
             p51_fM 1 (\x w. (c:complex->complex) w * p410a_R0 c H x w) x z) (from 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_SERIES_FM THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `p51_odom r0`; `cb * (a * exp(cb * B) * B pow m)`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. p51_fM 0 (p51_fM 1 ((G:num->real^1->complex->complex) n)) X z) sums
     p51_fM 0 (p51_fM 1 (\x w. (c:complex->complex) w * p410a_R0 c H x w)) X z) (from 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_SERIES_FM THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `p51_odom r0`; `cb * (a * exp(cb * B) * B pow m)`] THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_M] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom r0`; `1`; `G:num->real^1->complex->complex`; `N:num`;
                   `x:real^1`; `z:complex`] NS_T46P410A_FM_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom r0`; `1`;
                   `\x w. vsum(0..N) (\n. (G:num->real^1->complex->complex) n x w)`;
                   `x:real^1`; `z:complex`; `cb * (a * exp(cb * B) * B pow m)`; `0`] NS_P55L51_FM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
      REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN MATCH_MP_TAC NS_P55L51_FC_VSUM THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; p51_fC];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID; ARITH] THEN
    SUBGOAL_THEN `&0 <= cb * (a * exp(cb * B) * B pow m)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\n. p410a_Tn c (n + 1) (H:real^1->complex->complex) X z) sums
                 p410a_T c (p410a_R0 c H) X z) (from 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ADD1; p410a_Tn; p410a_T; p51_famI; p51_fX] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SERIES_COMPLEX_LMUL) THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(drop(X:real^1))`) THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\n. p410a_Tn c (n + 1) (H:real^1->complex->complex) X z) sums
                 (p410a_R0 c H X z - H X z)) (from 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`1`; `\n. p410a_Tn c n (H:real^1->complex->complex) X z`;
                   `p410a_R0 c H X z - H X z`; `0`] SUMS_REINDEX) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\n. p410a_Tn c n (H:real^1->complex->complex) X z`;
                   `p410a_R0 c H X z`; `0`; `1`] SUMS_OFFSET) THEN
    ASM_SIMP_TAC[ARITH; NUMSEG_SING; VSUM_SING; p410a_Tn];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. p410a_Tn c (n + 1) (H:real^1->complex->complex) X z`;
                 `p410a_T c (p410a_R0 c H) X z`; `p410a_R0 c H X z - H X z`; `from 0`]
                SERIES_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let NS_T46P410A_R0_RR = prove
 (`!B r0 (c:complex->complex) (H:real^1->complex->complex) a cb m.
     &0 < B /\ &0 < r0 /\ c holomorphic_on p51_odom r0 /\ p51_fcont B (p51_odom r0) H /\
     (!w. w IN p51_odom r0 ==> norm(c w) <= cb) /\ &0 <= a /\ &0 <= cb /\
     (!x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(H x w) <= a * drop x pow m) /\
     p51_rr B H /\ (!t. abs t < &1 ==> real(c(Cx t)))
     ==> p51_rr B (p410a_R0 c H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0) /\ (!t. abs t < &1 ==> Cx t IN p51_odom r0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`r0:real`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_rr B (\X:real^1 z. (c:complex->complex) z)` ASSUME_TAC THENL
   [REWRITE_TAC[p51_rr] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. p51_rr B (p410a_Tn c n (H:real^1->complex->complex))` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[p410a_Tn] THEN
    REWRITE_TAC[p410a_T; p51_famI] THEN MATCH_MP_TAC NS_P55L51_RR_FX THEN
    MATCH_MP_TAC NS_P55L51_RR_FM THEN EXISTS_TAC `p51_odom r0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `p51_fcont B (p51_odom r0)
                    (\X z. (c:complex->complex) z * p410a_Tn c n (H:real^1->complex->complex) X z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN
      ASM_SIMP_TAC[NS_P55L51_FCONT_CONST; NS_T46P410A_TN_FCONT; ETA_AX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_M] THEN
    MATCH_MP_TAC NS_P55L51_RR_FM THEN EXISTS_TAC `p51_odom r0` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_P55L51_RR_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[p51_rr] THEN MAP_EVERY X_GEN_TAC [`X:real^1`; `t:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r0`; `c:complex->complex`; `H:real^1->complex->complex`;
                 `Cx t`; `a:real`; `cb:real`; `m:num`] NS_T46P410A_R0_PT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `X:real^1`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_SERIES THEN
  MAP_EVERY EXISTS_TAC [`\n. p410a_Tn c n (H:real^1->complex->complex) X (Cx t)`; `from 0`] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p51_rr]) THEN ASM_SIMP_TAC[]);;

let NS_T46P410A_R0_WB = prove
 (`!rho B (c:complex->complex) (H:real^1->complex->complex) k m A cb.
     &0 < B /\ &0 < rho /\ c holomorphic_on p51_odom rho /\ p51_fcont B (p51_odom rho) H /\
     (!w. w IN p51_odom rho ==> norm(c w) <= cb) /\ &0 <= A /\ &0 <= cb /\
     p410a_wb rho B k m A H
     ==> p410a_wb rho B k m (A * exp(cb * B)) (p410a_R0 c H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p410a_wb] THEN
  MAP_EVERY X_GEN_TAC [`s:real`; `x:real^1`; `w:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom rho` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `rho:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (rho - s) pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom rho`; `c:complex->complex`; `H:real^1->complex->complex`;
                 `w:complex`; `A / (rho - s) pow m`; `cb:real`; `k:num`] NS_T46P410A_R0_PT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN; REAL_LE_DIV; REAL_LT_IMP_LE] THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    UNDISCH_TAC `p410a_wb rho B k m A (H:real^1->complex->complex)` THEN
    REWRITE_TAC[p410a_wb] THEN DISCH_THEN(MP_TAC o SPECL [`s:real`; `y:real^1`; `w:complex`]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^1`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* Integrals of monomials, and the powers of T on the constant 1.             *)
let NS_T46P410A_INT01_CX_POW = prove
 (`!n. ((\t. Cx(drop t pow n)) has_integral Cx(inv(&(n + 1)))) (interval[vec 0,vec 1])`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` NS_P55L51_HAS_INTEGRAL_POW01) THEN
  SUBGOAL_THEN `linear (\v:real^1. Cx(drop v))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C CONJ (ASSUME `linear (\v:real^1. Cx(drop v))`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_LINEAR) THEN
  REWRITE_TAC[o_DEF; LIFT_DROP]);;

let NS_T46P410A_FM_MONO = prove
 (`!k j (q:complex->complex) x z.
     p51_fM k (\X z. Cx(drop X pow j) * q z) x z = Cx(drop x pow j / &(j + k + 1)) * q z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_fM; DROP_CMUL] THEN
  SUBGOAL_THEN
   `(\t:real^1. Cx(drop t pow k) * Cx((drop t * drop x) pow j) * (q:complex->complex) z) =
    (\t. Cx(drop t pow (j + k)) * (Cx(drop x pow j) * q z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; REAL_POW_MUL; REAL_POW_ADD; CX_MUL] THEN
    X_GEN_TAC `t:real^1` THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  SUBGOAL_THEN `Cx(drop x pow j / &(j + k + 1)) * (q:complex->complex) z =
                Cx(inv(&((j + k) + 1))) * (Cx(drop x pow j) * q z)` SUBST1_TAC THENL
   [REWRITE_TAC[ADD_ASSOC; real_div; CX_MUL; CX_INV] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_RMUL THEN REWRITE_TAC[NS_T46P410A_INT01_CX_POW]);;

let NS_T46P410A_FM_MONO_FUN = prove
 (`!k j (q:complex->complex).
     p51_fM k (\X z. Cx(drop X pow j) * q z) = (\x z. Cx(drop x pow j / &(j + k + 1)) * q z)`,
  REWRITE_TAC[FUN_EQ_THM; NS_T46P410A_FM_MONO]);;

let NS_T46P410A_FACT1 = prove
 (`FACT 1 = 1`, REWRITE_TAC[num_CONV `1`; FACT] THEN ARITH_TAC);;

let NS_T46P410A_TN_ONE = prove
 (`!(c:complex->complex) n X z.
     p410a_Tn c n (\X z. Cx(&1)) X z =
     Cx(drop X pow n / (&(FACT n) * &(FACT(n + 1)))) * c z pow n`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[p410a_Tn; real_pow; complex_pow; ADD_CLAUSES; NS_T46P410A_FACT1; FACT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_DIV_1; REAL_MUL_LID; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN
  REWRITE_TAC[p410a_Tn; p410a_T; p51_famI; p51_fX] THEN
  SUBGOAL_THEN
   `(\X z. (c:complex->complex) z * p410a_Tn c n (\X z. Cx(&1)) X z) =
    (\X z. Cx(drop X pow n) * (c z pow (n + 1) / Cx(&(FACT n) * &(FACT(n + 1)))))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[real_div; CX_MUL; CX_INV; complex_div; GSYM ADD1; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[NS_T46P410A_FM_MONO_FUN] THEN
  SUBGOAL_THEN
   `(\x z. Cx(drop x pow n / &(n + 1 + 1)) *
           ((c:complex->complex) z pow (n + 1) / Cx(&(FACT n) * &(FACT(n + 1))))) =
    (\x z. Cx(drop x pow n) *
           (Cx(inv(&(n + 1 + 1))) * (c z pow (n + 1) / Cx(&(FACT n) * &(FACT(n + 1))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; real_div; CX_MUL] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[NS_T46P410A_FM_MONO] THEN
  SUBGOAL_THEN
   `drop(X:real^1) * drop X pow n / &(n + 0 + 1) * inv(&(n + 1 + 1)) *
    inv(&(FACT n) * &(FACT(n + 1))) =
    drop X pow SUC n / (&(FACT(SUC n)) * &(FACT(SUC n + 1)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; GSYM ADD1; FACT; real_pow; GSYM REAL_OF_NUM_MUL] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    SUBGOAL_THEN `~(&(FACT n) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ; FACT_NZ]; ALL_TAC] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[CX_MUL; CX_INV; real_div; complex_div; GSYM ADD1; complex_pow] THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Fragment f4 (Prop B.2, part 4): generic tools for the order recursion:    *)
(* uniform limits of families are families (fcont), and the resolvent R0 of *)
(* f3 is a smooth family (p51_fam) solving R0 H = H + T(R0 H) on odom r0     *)
(* when the coefficient is bounded and H is a family on odom r0.             *)
(* ========================================================================= *)

(* A locally uniform limit of continuous families is a continuous family.  *)
(* (Adapted from NS_P55L51_LIMIT_FCONT, with the limit S given explicitly.)  *)
let NS_T46P410A_LIMIT_FCONT_U = prove
 (`!(W:num->real^1->complex->complex) (S:real^1->complex->complex) B r0.
     &0 < B /\ &0 < r0 /\
     (!m. p51_fcont B (p51_odom r0) (W m)) /\
     (!s. &0 < s /\ s < r0
          ==> !e. &0 < e
                  ==> ?N. !n x w. N <= n /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                                  ==> norm(vsum(0..n) (\m. W m x w) - S x w) < e)
     ==> p51_fcont B (p51_odom r0) S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. p51_fcont B (p51_odom r0)
          (\X z. vsum(0..n) (\m. (W:num->real^1->complex->complex) m X z))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    MATCH_MP_TAC NS_P55L51_FC_VSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; p51_fC];
    ALL_TAC] THEN
  REWRITE_TAC[p51_fcont] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_CONT_ON_LOCAL THEN REWRITE_TAC[FORALL_IN_PCROSS] THEN
    MAP_EVERY X_GEN_TAC [`X0:real^1`; `z0:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r0:real`; `z0:complex`] NS_P55L51_ODOM_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `d:real` THEN EXISTS_TAC `interval[vec 0,lift B] PCROSS cball(z0:complex,d)` THEN
    ASM_REWRITE_TAC[PASTECART_IN_PCROSS; CENTRE_IN_CBALL] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_BALL] THEN
      MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_CBALL] THEN
      MP_TAC(ISPECL [`pastecart (X0:real^1) (z0:complex)`;
                     `pastecart (X:real^1) (z:complex)`] DIST_SNDCART) THEN
      REWRITE_TAC[SNDCART_PASTECART] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `sequentially` CONTINUOUS_UNIFORM_LIMIT) THEN
    EXISTS_TAC `\n (p:real^(1,2)finite_sum).
                  vsum(0..n) (\m. (W:num->real^1->complex->complex) m (fstcart p) (sndcart p))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0,lift B] PCROSS p51_odom r0` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN SIMP_TAC[p51_fcont];
        MATCH_MP_TAC PCROSS_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL]];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `X:real^1` THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_UNIFORM_SEQUENCE THEN
  EXISTS_TAC `\n z. vsum(0..n) (\m. (W:num->real^1->complex->complex) m X z)` THEN
  REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[p51_fcont] THEN DISCH_THEN(MP_TAC o SPEC `X:real^1` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `z0:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r0:real`; `z0:complex`] NS_P55L51_ODOM_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `y:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM SET_TAC[]);;

(* A continuous family is bounded on [0,B] x cdom s for s < r0.             *)
let NS_T46P410A_FCONT_CDOM_BOUND = prove
 (`!B r0 s (Fm:real^1->complex->complex).
     p51_fcont B (p51_odom r0) Fm /\ &0 <= s /\ s < r0
     ==> ?a. &0 <= a /\
             !x w. x IN interval[vec 0,lift B] /\ w IN p51_cdom s ==> norm(Fm x w) <= a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FCONT_BOUNDED THEN
  EXISTS_TAC `p51_odom r0` THEN ASM_SIMP_TAC[NS_P55L51_CDOM_COMPACT; NS_P55L51_CDOM_ODOM]);;

(* The resolvent R0 c H is a continuous family on odom r0 when c is bounded *)
(* there and H is a continuous family on odom r0.                            *)
let NS_T46P410A_R0_FCONT2 = prove
 (`!B r0 (c:complex->complex) (H:real^1->complex->complex) cb.
     &0 < B /\ &0 < r0 /\ c holomorphic_on p51_odom r0 /\
     (!w. w IN p51_odom r0 ==> norm(c w) <= cb) /\ &0 <= cb /\
     p51_fcont B (p51_odom r0) H
     ==> p51_fcont B (p51_odom r0) (p410a_R0 c H)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_LIMIT_FCONT_U THEN
  EXISTS_TAC `\n. p410a_Tn (c:complex->complex) n (H:real^1->complex->complex)` THEN
  ASM_SIMP_TAC[NS_T46P410A_TN_FCONT; NS_P55L51_ODOM_OPEN] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `s:real`; `H:real^1->complex->complex`]
               NS_T46P410A_FCONT_CDOM_BOUND) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\n. p410a_Tn (c:complex->complex) n (H:real^1->complex->complex)`;
                 `B:real`; `p51_cdom s`; `a:real`; `cb * B`] NS_P55L51_SUM_UNIFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `x:real^1`; `w:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:complex) IN p51_odom r0` ASSUME_TAC THENL
     [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom r0`; `c:complex->complex`; `H:real^1->complex->complex`;
                   `w:complex`; `a:real`; `cb:real`; `0`] NS_T46P410A_TN_PTBOUND) THEN
    ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN; real_pow; REAL_MUL_RID; ADD_CLAUSES] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`; `x:real^1`]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    REWRITE_TAC[real_div; REAL_POW_MUL; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_MESON_TAC[NS_T46P410A_IN_IB];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[p410a_R0]);;

(* The resolvent equation R0 H = H + T(R0 H) on all of odom r0.             *)
let NS_T46P410A_R0_EQ2 = prove
 (`!B r0 (c:complex->complex) (H:real^1->complex->complex) cb.
     &0 < B /\ &0 < r0 /\ c holomorphic_on p51_odom r0 /\
     (!w. w IN p51_odom r0 ==> norm(c w) <= cb) /\ &0 <= cb /\
     p51_fcont B (p51_odom r0) H
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
               ==> p410a_R0 c H X z = H X z + p410a_T c (p410a_R0 c H) X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`r0:real`; `z:complex`] NS_P55L51_ODOM_LOCAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(z:complex) IN p51_odom ((s + r0) / &2)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `(s + r0) / &2`] NS_P55L51_CDOM_ODOM) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`z:complex`; `d:real`] CENTRE_IN_CBALL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_odom ((s + r0) / &2) SUBSET p51_odom r0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `(s + r0) / &2`; `H:real^1->complex->complex`]
               NS_T46P410A_FCONT_CDOM_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`B:real`; `(s + r0) / &2`; `c:complex->complex`; `H:real^1->complex->complex`;
                 `a:real`; `cb:real`; `0`] NS_T46P410A_R0_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET];
      ASM_MESON_TAC[NS_P55L51_FCONT_MONO];
      ASM SET_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `(s + r0) / &2` NS_P55L51_ODOM_CDOM) THEN ASM SET_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The resolvent maps smooth families to smooth families.                   *)
let NS_T46P410A_R0_FAM = prove
 (`!B r0 (c:complex->complex) (H:real^1->complex->complex) cb.
     &0 < B /\ &0 < r0 /\ c holomorphic_on p51_odom r0 /\
     (!w. w IN p51_odom r0 ==> norm(c w) <= cb) /\ &0 <= cb /\
     p51_fam B (p51_odom r0) H
     ==> p51_fam B (p51_odom r0) (p410a_R0 c H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fcont B (p51_odom r0) (H:real^1->complex->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_P55L51_FAM_FCONT]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `c:complex->complex`; `H:real^1->complex->complex`;
                `cb:real`] NS_T46P410A_R0_EQ2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[p51_fam] THEN INDUCT_TAC THENL
   [REWRITE_TAC[p51_fC] THEN MATCH_MP_TAC NS_T46P410A_R0_FCONT2 THEN
    EXISTS_TAC `cb:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_FC_EQ THEN
  EXISTS_TAC `\X z. (H:real^1->complex->complex) X z +
                    p410a_T (c:complex->complex) (p410a_R0 c H) X z` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC NS_P55L51_FC_ADD THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[p51_fam]; ALL_TAC] THEN
  REWRITE_TAC[ETA_AX; p410a_T; p51_famI] THEN
  MATCH_MP_TAC NS_P55L51_FC_XM THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
  MATCH_MP_TAC NS_P55L51_FC_M THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
  MATCH_MP_TAC NS_P55L51_FC_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FC_CONST THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[ETA_AX]]);;

(* Realness of the resolvent on the real segment.                          *)
let NS_T46P410A_R0_RR2 = prove
 (`!B r0 (c:complex->complex) (H:real^1->complex->complex) cb.
     &0 < B /\ &0 < r0 /\ c holomorphic_on p51_odom r0 /\
     (!w. w IN p51_odom r0 ==> norm(c w) <= cb) /\ &0 <= cb /\
     p51_fcont B (p51_odom r0) H /\ p51_rr B H /\ (!t. abs t < &1 ==> real(c(Cx t)))
     ==> p51_rr B (p410a_R0 c H)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `r0 / &2`; `H:real^1->complex->complex`]
               NS_T46P410A_FCONT_CDOM_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `p51_odom (r0 / &2) SUBSET p51_odom r0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_R0_RR THEN
  MAP_EVERY EXISTS_TAC [`r0 / &2`; `a:real`; `cb:real`; `0`] THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET];
    ASM_MESON_TAC[NS_P55L51_FCONT_MONO];
    ASM SET_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `r0 / &2` NS_P55L51_ODOM_CDOM) THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The order recursion of the eps-expansion (eps = 1 / Lam) of Prop B.2.     *)
(* Order k state W k i: i = 0 Phi_k, 1 Psi_k = Y d_Y Phi_k, 2 u_k,           *)
(* 3 omega_k = Y d_Y u_k.  The coefficients are an indexed family kc         *)
(* (kc 0 = -chi/2, the Volterra coefficient; kc 14 = -Z_s/L, the source of   *)
(* u_0; the others the coefficients of the eps-terms of (B.15)), and q is    *)
(* the pressure coefficient (phi_s / C)^2.  Order k:                         *)
(*   Phi_k = R0(kc 0)(H_k),  H_0 = 1,  H_k = I M1(S1_k / 2),                  *)
(*   Psi_k = X M1(kc 0 Phi_k + S1_k / 2),                                    *)
(*   u_k = I M0(S2_k / 2),  omega_k = X M0(S2_k / 2),                          *)
(* with the sources S1_k, S2_k collecting the eps^(k-1) coefficients of the  *)
(* eps-terms (Cauchy products of the lower orders).                          *)
(* ------------------------------------------------------------------------- *)

let p410a_Bu = new_definition
 `p410a_Bu (kc:num->complex->complex) (u:real^1->complex->complex) =
    \X z. kc 8 z * p51_fM 0 u X z + kc 9 z * p51_fZ (p51_fM 0 u) X z`;;

let p410a_S1 = new_definition
 `p410a_S1 (kc:num->complex->complex) (W:num->num->real^1->complex->complex) k =
    if k = 0 then (\X:real^1 z:complex. Cx(&0))
    else \X z. kc 1 z * W (k - 1) 0 X z + kc 2 z * W (k - 1) 1 X z +
               kc 3 z * p51_fZ (W (k - 1) 0) X z +
               vsum(0..k-1) (\i. kc 4 z * W i 2 X z * W (k - 1 - i) 0 X z) +
               (if k = 1 then Cx(&0)
                else vsum(0..k-2)
                       (\i. kc 5 z * p410a_Bu kc (W i 2) X z *
                                     (W (k - 2 - i) 0 X z + W (k - 2 - i) 1 X z) +
                            kc 6 z * W i 2 X z * W (k - 2 - i) 0 X z +
                            kc 7 z * W i 2 X z * p51_fZ (W (k - 2 - i) 0) X z))`;;

let p410a_S2 = new_definition
 `p410a_S2 (kc:num->complex->complex) (q:complex->complex)
           (W:num->num->real^1->complex->complex) k =
    if k = 0 then (\X:real^1 z:complex. kc 14 z)
    else \X z. kc 2 z * W (k - 1) 3 X z + kc 10 z * W (k - 1) 2 X z +
               kc 3 z * p51_fZ (W (k - 1) 2) X z +
               vsum(0..k-1)
                 (\i. kc 7 z * p51_fZ (\X z. q z * p51_famI (\X z. W i 0 X z * W (k - 1 - i) 0 X z) X z) X z +
                      kc 11 z * q z * p51_famI (\X z. W i 0 X z * W (k - 1 - i) 0 X z) X z +
                      kc 12 z * q z * Cx(drop X) * W i 0 X z * W (k - 1 - i) 0 X z) +
               (if k = 1 then Cx(&0)
                else vsum(0..k-2)
                       (\i. kc 5 z * p410a_Bu kc (W i 2) X z * W (k - 2 - i) 3 X z +
                            kc 13 z * W i 2 X z * W (k - 2 - i) 2 X z +
                            kc 7 z * W i 2 X z * p51_fZ (W (k - 2 - i) 2) X z))`;;

let p410a_H = new_definition
 `p410a_H (kc:num->complex->complex) (W:num->num->real^1->complex->complex) k =
    if k = 0 then (\X:real^1 z:complex. Cx(&1))
    else p51_famI (p51_fM 1 (\X z. Cx(&1 / &2) * p410a_S1 kc W k X z))`;;

let p410a_step = new_definition
 `p410a_step (kc:num->complex->complex) (q:complex->complex)
             (W:num->num->real^1->complex->complex) k i =
    if i = 0 then p410a_R0 (kc 0) (p410a_H kc W k)
    else if i = 1 then p51_fX (p51_fM 1 (\X z. kc 0 z * p410a_R0 (kc 0) (p410a_H kc W k) X z +
                                             Cx(&1 / &2) * p410a_S1 kc W k X z))
    else if i = 2 then p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) * p410a_S2 kc q W k X z))
    else p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) * p410a_S2 kc q W k X z))`;;

let p410a_ord = new_definition
 `p410a_ord (kc:num->complex->complex) (q:complex->complex) =
    @W:num->num->real^1->complex->complex. !k. W k = p410a_step kc q W k`;;

let NS_T46P410A_LT_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_ARITH_TAC;;

let NS_T46P410A_STEP_CONG = prove
 (`!(kc:num->complex->complex) q (W1:num->num->real^1->complex->complex) W2 k.
     (!m. m < k ==> W1 m = W2 m) ==> p410a_step kc q W1 k = p410a_step kc q W2 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p410a_S1 kc (W1:num->num->real^1->complex->complex) k = p410a_S1 kc W2 k /\
                p410a_S2 kc q (W1:num->num->real^1->complex->complex) k = p410a_S2 kc q W2 k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p410a_S1; p410a_S2] THEN ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN
    NS_P55L51_CONG_TAC (FIRST_ASSUM MATCH_MP_TAC THEN NS_T46P410A_LT_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; p410a_step; p410a_H] THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_ORD_EQ = prove
 (`!(kc:num->complex->complex) q k.
     p410a_ord kc q k = p410a_step kc q (p410a_ord kc q) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410a_ord] THEN
  SUBGOAL_THEN `?W:num->num->real^1->complex->complex. !k. W k = p410a_step kc q W k`
  MP_TAC THENL
   [MATCH_MP_TAC WF_REC_num THEN REWRITE_TAC[NS_T46P410A_STEP_CONG]; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o SPEC `k:num` o SELECT_RULE));;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the orders: closure of p51_fam.                             *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_FAM_SUB = prove
 (`!B O (Fm:real^1->complex->complex) Gm.
     &0 < B /\ p51_fam B O Fm /\ p51_fam B O Gm ==> p51_fam B O (\X z. Fm X z - Gm X z)`,
  REWRITE_TAC[p51_fam] THEN MESON_TAC[NS_P55L51_FC_SUB]);;

let NS_T46P410A_FAM_NEG = prove
 (`!B O (Fm:real^1->complex->complex).
     &0 < B /\ p51_fam B O Fm ==> p51_fam B O (\X z. --(Fm X z))`,
  REWRITE_TAC[p51_fam] THEN MESON_TAC[NS_P55L51_FC_NEG]);;

let NS_T46P410A_FAM_VSUM = prove
 (`!B O (G:num->real^1->complex->complex) s.
     &0 < B /\ FINITE s /\ (!i. i IN s ==> p51_fam B O (G i))
     ==> p51_fam B O (\X z. vsum s (\i. G i X z))`,
  REWRITE_TAC[p51_fam] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FC_VSUM THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410A_FAM_FM = prove
 (`!B O k (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O Fm ==> p51_fam B O (p51_fM k Fm)`,
  REWRITE_TAC[p51_fam] THEN MESON_TAC[NS_P55L51_FC_M]);;

let NS_T46P410A_FAM_FX = prove
 (`!B O (Fm:real^1->complex->complex).
     &0 < B /\ p51_fam B O Fm ==> p51_fam B O (p51_fX Fm)`,
  REWRITE_TAC[p51_fam] THEN MESON_TAC[NS_P55L51_FC_XMUL]);;

let NS_T46P410A_FAM_FAMI = prove
 (`!B O (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O Fm ==> p51_fam B O (p51_famI Fm)`,
  REWRITE_TAC[p51_famI] THEN MESON_TAC[NS_T46P410A_FAM_FX; NS_T46P410A_FAM_FM]);;

let NS_T46P410A_ETA2_CONV = TRY_CONV(ABS_CONV ETA_CONV THENC ETA_CONV);;

(* Closure tactic for goals p51_fam B O F; leaf handles the atoms.          *)
let NS_T46P410A_FAM_TAC (extra:thm list) (leaf:tactic) =
  let rules = [NS_P55L51_FAM_ADD; NS_P55L51_FAM_MUL; NS_T46P410A_FAM_SUB; NS_T46P410A_FAM_NEG;
               NS_T46P410A_FAM_VSUM; NS_P55L51_FAM_CONST; NS_P55L51_FAM_XID;
               NS_P55L51_FAM_FZ; NS_T46P410A_FAM_FM; NS_T46P410A_FAM_FX;
               NS_T46P410A_FAM_FAMI] @ extra in
  REPEAT(CONV_TAC(RAND_CONV NS_T46P410A_ETA2_CONV) THEN
         FIRST [CONJ_TAC;
                ASM_REWRITE_TAC[FINITE_NUMSEG; HOLOMORPHIC_ON_CONST; ETA_AX] THEN NO_TAC;
                (fun (asl,w as g) ->
                   if is_forall w then (GEN_TAC THEN DISCH_TAC THEN BETA_TAC) g
                   else failwith "FAM_TAC");
                FIRST (map MATCH_MP_TAC rules);
                leaf]);;

let NS_T46P410A_FAM_BU = prove
 (`!(kc:num->complex->complex) B O (u:real^1->complex->complex).
     &0 < B /\ open O /\ (!i. kc i holomorphic_on O) /\ p51_fam B O u
     ==> p51_fam B O (p410a_Bu kc u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_Bu] THEN NS_T46P410A_FAM_TAC [] NO_TAC);;

let NS_T46P410A_FAM_S1 = prove
 (`!(kc:num->complex->complex) (W:num->num->real^1->complex->complex) B O k.
     &0 < B /\ open O /\ (!i. kc i holomorphic_on O) /\
     (!m i. m < k ==> p51_fam B O (W m i))
     ==> p51_fam B O (p410a_S1 kc W k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_S1] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [NS_T46P410A_FAM_TAC [] NO_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THEN ASM_REWRITE_TAC[] THEN
  NS_T46P410A_FAM_TAC [NS_T46P410A_FAM_BU]
    (FIRST_ASSUM MATCH_MP_TAC THEN NS_T46P410A_LT_TAC));;

let NS_T46P410A_FAM_S2 = prove
 (`!(kc:num->complex->complex) q (W:num->num->real^1->complex->complex) B O k.
     &0 < B /\ open O /\ (!i. kc i holomorphic_on O) /\ q holomorphic_on O /\
     (!m i. m < k ==> p51_fam B O (W m i))
     ==> p51_fam B O (p410a_S2 kc q W k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_S2] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [NS_T46P410A_FAM_TAC [] NO_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THEN ASM_REWRITE_TAC[] THEN
  NS_T46P410A_FAM_TAC [NS_T46P410A_FAM_BU]
    (FIRST_ASSUM MATCH_MP_TAC THEN NS_T46P410A_LT_TAC));;

let NS_T46P410A_FAM_H = prove
 (`!(kc:num->complex->complex) (W:num->num->real^1->complex->complex) B O k.
     &0 < B /\ open O /\ (!i. kc i holomorphic_on O) /\
     (!m i. m < k ==> p51_fam B O (W m i))
     ==> p51_fam B O (p410a_H kc W k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_H] THEN COND_CASES_TAC THEN
  NS_T46P410A_FAM_TAC [NS_T46P410A_FAM_S1] NO_TAC);;

let NS_T46P410A_FAM_STEP = prove
 (`!(kc:num->complex->complex) q (W:num->num->real^1->complex->complex) B r0 cb k.
     &0 < B /\ &0 < r0 /\ (!i. kc i holomorphic_on p51_odom r0) /\
     (!i w. w IN p51_odom r0 ==> norm(kc i w) <= cb) /\ &0 <= cb /\
     q holomorphic_on p51_odom r0 /\
     (!m i. m < k ==> p51_fam B (p51_odom r0) (W m i))
     ==> !i. p51_fam B (p51_odom r0) (p410a_step kc q W k i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B (p51_odom r0) (p410a_R0 (kc 0) (p410a_H kc W k))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_R0_FAM THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC NS_T46P410A_FAM_H THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_step] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  NS_T46P410A_FAM_TAC [NS_T46P410A_FAM_S1; NS_T46P410A_FAM_S2] NO_TAC);;

let NS_T46P410A_ORD_FAM = prove
 (`!(kc:num->complex->complex) q B r0 cb.
     &0 < B /\ &0 < r0 /\ (!i. kc i holomorphic_on p51_odom r0) /\
     (!i w. w IN p51_odom r0 ==> norm(kc i w) <= cb) /\ &0 <= cb /\
     q holomorphic_on p51_odom r0
     ==> !k i. p51_fam B (p51_odom r0) (p410a_ord kc q k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[NS_T46P410A_ORD_EQ] THEN
  MATCH_MP_TAC NS_T46P410A_FAM_STEP THEN EXISTS_TAC `cb:real` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM NS_T46P410A_ORD_EQ] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Realness of the orders on the real segment (p51_rr).                      *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_RR_VSUM = prove
 (`!B (G:num->real^1->complex->complex) s.
     FINITE s /\ (!i. i IN s ==> p51_rr B (G i))
     ==> p51_rr B (\X z. vsum s (\i. G i X z))`,
  REWRITE_TAC[p51_rr] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_VSUM THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410A_RR_FM = prove
 (`!B r0 k (Fm:real^1->complex->complex).
     &0 < r0 /\ p51_fcont B (p51_odom r0) Fm /\ p51_rr B Fm ==> p51_rr B (p51_fM k Fm)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_RR_FM THEN EXISTS_TAC `p51_odom r0` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r0:real`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NS_T46P410A_RR_FZ = prove
 (`!B r0 (Fm:real^1->complex->complex).
     &0 < r0 /\ p51_fcont B (p51_odom r0) Fm /\ p51_rr B Fm ==> p51_rr B (p51_fZ Fm)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_RR_FZ THEN EXISTS_TAC `p51_odom r0` THEN
  ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r0:real`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NS_T46P410A_RR_FAMI = prove
 (`!B r0 (Fm:real^1->complex->complex).
     &0 < r0 /\ p51_fcont B (p51_odom r0) Fm /\ p51_rr B Fm ==> p51_rr B (p51_famI Fm)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_famI] THEN MATCH_MP_TAC NS_P55L51_RR_FX THEN
  MATCH_MP_TAC NS_T46P410A_RR_FM THEN EXISTS_TAC `r0:real` THEN ASM_REWRITE_TAC[]);;

(* Closure tactic for goals p51_rr B F (the fcont side conditions are      *)
(* discharged by the family closure tactic).                                *)
let NS_T46P410A_RR_TAC (rrextra:thm list) (famextra:thm list) (leaf:tactic) =
  let rules = [NS_P55L51_RR_ADD; NS_P55L51_RR_MUL; NS_P55L51_RR_SUB; NS_P55L51_RR_NEG;
               NS_T46P410A_RR_VSUM; NS_P55L51_RR_CONST;
               NS_P55L51_RR_FX] in
  let rrz = [NS_T46P410A_RR_FZ; NS_T46P410A_RR_FM; NS_T46P410A_RR_FAMI] @ rrextra in
  REPEAT(CONV_TAC(RAND_CONV NS_T46P410A_ETA2_CONV) THEN
         FIRST [CONJ_TAC;
                ASM_REWRITE_TAC[FINITE_NUMSEG; ETA_AX] THEN NO_TAC;
                ASM_SIMP_TAC[] THEN NO_TAC;
                (fun (asl,w as g) ->
                   if is_forall w then (GEN_TAC THEN DISCH_TAC THEN BETA_TAC) g
                   else failwith "RR_TAC");
                MATCH_ACCEPT_TAC NS_P55L51_RR_XID; MATCH_ACCEPT_TAC NS_P55L51_RR_CX;
                FIRST (map MATCH_MP_TAC rules);
                FIRST (map (fun th -> MATCH_MP_TAC th THEN EXISTS_TAC `r0:real`) rrz);
                MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN NS_T46P410A_FAM_TAC famextra leaf THEN NO_TAC;
                leaf]);;

let NS_T46P410A_RR_BU = prove
 (`!(kc:num->complex->complex) B r0 (u:real^1->complex->complex).
     &0 < B /\ &0 < r0 /\ (!i. kc i holomorphic_on p51_odom r0) /\
     (!i t. abs t < &1 ==> real(kc i (Cx t))) /\
     p51_fam B (p51_odom r0) u /\ p51_rr B u
     ==> p51_rr B (p410a_Bu kc u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  REWRITE_TAC[p410a_Bu] THEN NS_T46P410A_RR_TAC [] [] NO_TAC);;

let NS_T46P410A_RR_S1 = prove
 (`!(kc:num->complex->complex) (W:num->num->real^1->complex->complex) B r0 k.
     &0 < B /\ &0 < r0 /\ (!i. kc i holomorphic_on p51_odom r0) /\
     (!i t. abs t < &1 ==> real(kc i (Cx t))) /\
     (!m i. m < k ==> p51_fam B (p51_odom r0) (W m i)) /\
     (!m i. m < k ==> p51_rr B (W m i))
     ==> p51_rr B (p410a_S1 kc W k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  REWRITE_TAC[p410a_S1] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [NS_T46P410A_RR_TAC [] [] NO_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THEN ASM_REWRITE_TAC[] THEN
  NS_T46P410A_RR_TAC [NS_T46P410A_RR_BU] [NS_T46P410A_FAM_BU]
    (FIRST_ASSUM MATCH_MP_TAC THEN NS_T46P410A_LT_TAC));;

let NS_T46P410A_RR_S2 = prove
 (`!(kc:num->complex->complex) q (W:num->num->real^1->complex->complex) B r0 k.
     &0 < B /\ &0 < r0 /\ (!i. kc i holomorphic_on p51_odom r0) /\
     (!i t. abs t < &1 ==> real(kc i (Cx t))) /\
     q holomorphic_on p51_odom r0 /\ (!t. abs t < &1 ==> real(q(Cx t))) /\
     (!m i. m < k ==> p51_fam B (p51_odom r0) (W m i)) /\
     (!m i. m < k ==> p51_rr B (W m i))
     ==> p51_rr B (p410a_S2 kc q W k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  REWRITE_TAC[p410a_S2] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [NS_T46P410A_RR_TAC [] [] NO_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THEN ASM_REWRITE_TAC[] THEN
  NS_T46P410A_RR_TAC [NS_T46P410A_RR_BU] [NS_T46P410A_FAM_BU]
    (FIRST_ASSUM MATCH_MP_TAC THEN NS_T46P410A_LT_TAC));;

let NS_T46P410A_RR_H = prove
 (`!(kc:num->complex->complex) (W:num->num->real^1->complex->complex) B r0 k.
     &0 < B /\ &0 < r0 /\ (!i. kc i holomorphic_on p51_odom r0) /\
     (!i t. abs t < &1 ==> real(kc i (Cx t))) /\
     (!m i. m < k ==> p51_fam B (p51_odom r0) (W m i)) /\
     (!m i. m < k ==> p51_rr B (W m i))
     ==> p51_rr B (p410a_H kc W k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_rr B (p410a_S1 kc (W:num->num->real^1->complex->complex) k) /\
                p51_fam B (p51_odom r0) (p410a_S1 kc W k)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_RR_S1 THEN EXISTS_TAC `r0:real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410A_FAM_S1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_H] THEN COND_CASES_TAC THEN NS_T46P410A_RR_TAC [] [] NO_TAC);;

let NS_T46P410A_RR_STEP = prove
 (`!(kc:num->complex->complex) q (W:num->num->real^1->complex->complex) B r0 cb k.
     &0 < B /\ &0 < r0 /\ (!i. kc i holomorphic_on p51_odom r0) /\
     (!i w. w IN p51_odom r0 ==> norm(kc i w) <= cb) /\ &0 <= cb /\
     (!i t. abs t < &1 ==> real(kc i (Cx t))) /\
     q holomorphic_on p51_odom r0 /\ (!t. abs t < &1 ==> real(q(Cx t))) /\
     (!m i. m < k ==> p51_fam B (p51_odom r0) (W m i)) /\
     (!m i. m < k ==> p51_rr B (W m i))
     ==> !i. p51_rr B (p410a_step kc q W k i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B (p51_odom r0) (p410a_H kc (W:num->num->real^1->complex->complex) k) /\
                p51_rr B (p410a_H kc W k) /\
                p51_fam B (p51_odom r0) (p410a_S1 kc W k) /\ p51_rr B (p410a_S1 kc W k) /\
                p51_fam B (p51_odom r0) (p410a_S2 kc q W k) /\ p51_rr B (p410a_S2 kc q W k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_FAM_H THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410A_RR_H THEN EXISTS_TAC `r0:real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410A_FAM_S1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410A_RR_S1 THEN EXISTS_TAC `r0:real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410A_FAM_S2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410A_RR_S2 THEN EXISTS_TAC `r0:real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B (p51_odom r0) (p410a_R0 (kc 0) (p410a_H kc W k)) /\
                p51_rr B (p410a_R0 (kc 0) (p410a_H kc W k))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_R0_FAM THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_T46P410A_R0_RR2 THEN MAP_EVERY EXISTS_TAC [`r0:real`; `cb:real`] THEN
      ASM_SIMP_TAC[NS_P55L51_FAM_FCONT]];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_step] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  NS_T46P410A_RR_TAC [] [] NO_TAC);;

let NS_T46P410A_ORD_RR = prove
 (`!(kc:num->complex->complex) q B r0 cb.
     &0 < B /\ &0 < r0 /\ (!i. kc i holomorphic_on p51_odom r0) /\
     (!i w. w IN p51_odom r0 ==> norm(kc i w) <= cb) /\ &0 <= cb /\
     (!i t. abs t < &1 ==> real(kc i (Cx t))) /\
     q holomorphic_on p51_odom r0 /\ (!t. abs t < &1 ==> real(q(Cx t)))
     ==> !k i. p51_rr B (p410a_ord kc q k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `B:real`; `r0:real`; `cb:real`]
               NS_T46P410A_ORD_FAM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[NS_T46P410A_ORD_EQ] THEN
  MATCH_MP_TAC NS_T46P410A_RR_STEP THEN MAP_EVERY EXISTS_TAC [`r0:real`; `cb:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM NS_T46P410A_ORD_EQ] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Fragment f5 (Prop B.2, part 5): weighted bounds of the orders.            *)
(* With a_j the constants of order j (Phi_j, Psi_j weight Y^j / (rho-s)^j,   *)
(* u_j, omega_j weight Y^(j+1) / (rho-s)^j), the sources S1_k and S2_k have *)
(* weights (k-1, k) and (k, k) with constants K1 (k a_(k-1) + conv + k conv)*)
(* (Nagumo bookkeeping: each z-derivative costs one power of 1/(rho-s) and  *)
(* a factor 3(m+1), compensated by the two radial integrations).            *)
(* ========================================================================= *)

let p410a_wball = new_definition
 `p410a_wball rho B j a (W:num->num->real^1->complex->complex) <=>
    p410a_wb rho B j j a (W j 0) /\ p410a_wb rho B j j a (W j 1) /\
    p410a_wb rho B (j + 1) j a (W j 2) /\ p410a_wb rho B (j + 1) j a (W j 3)`;;

(* Convolution of a sequence with itself.                                   *)
let p410a_cv = new_definition
 `p410a_cv (a:num->real) n = sum(0..n) (\i. a i * a(n - i))`;;

let NS_T46P410A_WB_MUL_GEN = prove
 (`!rho B k m k1 m1 k2 m2 A1 A2 (Fm:real^1->complex->complex) G.
     k = k1 + k2 /\ m = m1 + m2 /\
     p410a_wb rho B k1 m1 A1 Fm /\ p410a_wb rho B k2 m2 A2 G
     ==> p410a_wb rho B k m (A1 * A2) (\X z. Fm X z * G X z)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410A_WB_MUL THEN
  ASM_REWRITE_TAC[]);;

let NS_T46P410A_WB_VSUM = prove
 (`!rho B k m (A:num->real) (Fm:num->real^1->complex->complex) n.
     (!i. i <= n ==> p410a_wb rho B k m (A i) (Fm i))
     ==> p410a_wb rho B k m (sum(0..n) A) (\X z. vsum(0..n) (\i. Fm i X z))`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `a * b / c = a * (b / c)`; GSYM SUM_RMUL] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `a * (b / c) = a * b / c`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_WB_HALF = prove
 (`!rho B k m A (Fm:real^1->complex->complex).
     p410a_wb rho B k m A Fm
     ==> p410a_wb rho B k m (A / &2) (\X z. Cx(&1 / &2) * Fm X z)`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:real`; `x:real^1`; `w:complex`]) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_T46P410A_FAM_HOLO = prove
 (`!B O (Fm:real^1->complex->complex).
     p51_fam B O Fm ==> !x. x IN interval[vec 0,lift B] ==> Fm x holomorphic_on O`,
  MESON_TAC[NS_P55L51_FAM_FCONT; p51_fcont]);;

(* z-derivative of a family with a weighted bound (fam form).               *)
let NS_T46P410A_WB_FZF = prove
 (`!rho B k m A (Fm:real^1->complex->complex).
     p51_fam B (p51_odom rho) Fm /\ p410a_wb rho B k m A Fm /\ &0 <= A
     ==> p410a_wb rho B k (m + 1) (&3 * &(m + 1) * A) (p51_fZ Fm)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_FZ THEN
  ASM_MESON_TAC[NS_T46P410A_FAM_HOLO]);;

(* Radial average of a family with a weighted bound (fam form).             *)
let NS_T46P410A_WB_FMF = prove
 (`!rho B j k m A (Fm:real^1->complex->complex).
     p51_fam B (p51_odom rho) Fm /\ p410a_wb rho B k m A Fm
     ==> p410a_wb rho B k m (A / &(k + j + 1)) (p51_fM j Fm)`,
  MESON_TAC[NS_T46P410A_WB_FM; NS_P55L51_FAM_FCONT]);;

(* The correction B(u) = kc 8 M0 u + kc 9 d_z M0 u: weight (i+1, i+1).     *)
let NS_T46P410A_WB_BU = prove
 (`!(kc:num->complex->complex) rho B cb i A (u:real^1->complex->complex).
     &0 < B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\ &0 <= A /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     p51_fam B (p51_odom rho) u /\ p410a_wb rho B (i + 1) i A u
     ==> p410a_wb rho B (i + 1) (i + 1) (&3 * cb * A) (p410a_Bu kc u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fam B (p51_odom rho) (p51_fM 0 (u:real^1->complex->complex))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_FAM_FM THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `p410a_wb rho B (i + 1) i (A / &((i + 1) + 0 + 1)) (p51_fM 0 (u:real^1->complex->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_FMF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A / &((i + 1) + 0 + 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
  EXISTS_TAC `rho * cb * A / &((i + 1) + 0 + 1) +
              cb * &3 * &(i + 1) * A / &((i + 1) + 0 + 1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p410a_Bu] THEN MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_UPM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_WB_COEF THEN ASM_REWRITE_TAC[ETA_AX];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC NS_T46P410A_WB_COEF THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_WB_FZF THEN ASM_REWRITE_TAC[];
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS]]];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(i + 1) + 0 + 1 = i + 2`] THEN
  SUBGOAL_THEN `&0 < &(i + 2)` ASSUME_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `r * c * a / d + c * &3 * e * a / d = (c * a) * (r + &3 * e) / d`] THEN
  REWRITE_TAC[REAL_ARITH `&3 * cb * A = (cb * A) * &3`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC);;

(* Raising the Nagumo exponent m is free when rho <= 1.                     *)
let NS_T46P410A_WB_UPMN = prove
 (`!rho B k m m' A (Fm:real^1->complex->complex).
     m <= m' /\ rho <= &1 /\ &0 <= A /\ p410a_wb rho B k m A Fm
     ==> p410a_wb rho B k m' A Fm`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `A * drop(x:real^1) pow k / (rho - s) pow m` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_MESON_TAC[NS_T46P410A_IN_IB];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410A_WB_IDX = prove
 (`!rho B k m k' m' A (Fm:real^1->complex->complex).
     k = k' /\ m = m' /\ p410a_wb rho B k m A Fm ==> p410a_wb rho B k' m' A Fm`,
  MESON_TAC[]);;

let NS_T46P410A_WB_DOWNK1 = prove
 (`!rho B k k' m A (Fm:real^1->complex->complex).
     k = k' + 1 /\ p410a_wb rho B k m A Fm /\ &0 <= A
     ==> p410a_wb rho B k' m (B * A) Fm`,
  MESON_TAC[NS_T46P410A_WB_DOWNK]);;

let NS_T46P410A_WB_FXE = prove
 (`!rho B k m A (Fm:real^1->complex->complex).
     p410a_wb rho B k m A Fm /\ &0 <= A
     ==> p410a_wb rho B (k + 1) m A (\X z. Cx(drop X) * Fm X z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\X z. Cx(drop X) * (Fm:real^1->complex->complex) X z) = p51_fX Fm`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p51_fX]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_FX THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_WB_FAMI = prove
 (`!rho B k m A (Fm:real^1->complex->complex).
     p51_fam B (p51_odom rho) Fm /\ p410a_wb rho B k m A Fm /\ &0 <= A
     ==> p410a_wb rho B (k + 1) m (A / &(k + 0 + 1)) (p51_famI Fm)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_famI] THEN MATCH_MP_TAC NS_T46P410A_WB_FX THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_FMF THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_POS]]);;

let NS_T46P410A_WBALL_PARTS = prove
 (`!rho B j a (W:num->num->real^1->complex->complex).
     p410a_wball rho B j a W
     ==> p410a_wb rho B j j a (W j 0) /\ p410a_wb rho B j j a (W j 1) /\
         p410a_wb rho B (j + 1) j a (W j 2) /\ p410a_wb rho B (j + 1) j a (W j 3)`,
  REWRITE_TAC[p410a_wball]);;

(* Coefficient times family, with a free raise of the Nagumo exponent.      *)
let NS_T46P410A_WB_CU = prove
 (`!rho B k m m' A cb (c:complex->complex) (Fm:real^1->complex->complex).
     m <= m' /\ rho <= &1 /\ &0 <= A /\ &0 <= cb /\
     (!w. w IN p51_odom rho ==> norm(c w) <= cb) /\ p410a_wb rho B k m A Fm
     ==> p410a_wb rho B k m' (cb * A) (\X z. c z * Fm X z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_UPMN THEN EXISTS_TAC `m:num` THEN
  ASM_SIMP_TAC[REAL_LE_MUL] THEN MATCH_MP_TAC NS_T46P410A_WB_COEF THEN ASM_REWRITE_TAC[ETA_AX]);;

(* Leaf tactic: a weighted bound of W j c from the induction hypothesis     *)
(* labelled IHP:  !j. j <= n ==> (the four parts of p410a_wball at j).       *)
let NS_T46P410A_ETAF_TAC = CONV_TAC(RAND_CONV NS_T46P410A_ETA2_CONV);;

let NS_T46P410A_IHLEAF_TAC : tactic =
  NS_T46P410A_ETAF_TAC THEN
  fun (asl,w as g) ->
    let fm = rand w in
    let j = rand(rator fm) in
    USE_THEN "IHP" (fun ihp ->
      MP_TAC(SPEC j ihp) THEN ANTS_TAC THENL [NS_T46P410A_LT_TAC; SIMP_TAC[]]) g;;

let NS_T46P410A_CV_POS = prove
 (`!(a:num->real) n. (!j. &0 <= a j) ==> &0 <= p410a_cv a n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_cv] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
  ASM_SIMP_TAC[REAL_LE_MUL]);;

(* The quadratic shift-1 terms of S1 (order n >= 1, j = n - 1 - i).          *)
let NS_T46P410A_WB_S1Q = prove
 (`!(kc:num->complex->complex) (W:num->num->real^1->complex->complex) rho B cb (a:num->real) n i.
     (!j. j <= n ==> p410a_wb rho B j j (a j) (W j 0) /\ p410a_wb rho B j j (a j) (W j 1) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 2) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 3)) /\
     &0 < B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     (!m i. p51_fam B (p51_odom rho) (W m i)) /\ (!j. &0 <= a j) /\
     ~(n = 0) /\ i <= n - 1
     ==> p410a_wb rho B n (n + 1)
           (cb * (&3 * cb * a i) * (a (n - 1 - i) + a (n - 1 - i)) +
            cb * a i * a (n - 1 - i) +
            cb * a i * &3 * &(n - 1 - i + 1) * a (n - 1 - i))
           (\X z. kc 5 z * p410a_Bu kc (W i 2) X z *
                          (W (n - 1 - i) 0 X z + W (n - 1 - i) 1 X z) +
                  kc 6 z * W i 2 X z * W (n - 1 - i) 0 X z +
                  kc 7 z * W i 2 X z * p51_fZ (W (n - 1 - i) 0) X z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IHP") STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `j = n - 1 - i` THEN
  SUBGOAL_THEN `n = (i + 1) + j` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a(i:num) /\ &0 <= a(j:num)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `cb * a * &3 * e * b = cb * (a * (&3 * e * b))`;
              REAL_ARITH `cb * a * b = cb * (a * b)`] THEN
  MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`; REAL_LE_MUL; REAL_LE_ADD; REAL_POS] THEN
    MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
    MAP_EVERY EXISTS_TAC [`i + 1`; `i + 1`; `j:num`; `j:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_T46P410A_ETAF_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_BU THEN ASM_REWRITE_TAC[] THEN NS_T46P410A_IHLEAF_TAC;
      MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THEN NS_T46P410A_IHLEAF_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `(n:num) - 1` THEN
    ASM_SIMP_TAC[ARITH_RULE `n - 1 <= n + 1`; REAL_LE_MUL] THEN
    MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
    MAP_EVERY EXISTS_TAC [`i + 1`; `i:num`; `j:num`; `j:num`] THEN
    REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; NS_T46P410A_IHLEAF_TAC;
                           NS_T46P410A_IHLEAF_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`; REAL_LE_MUL; REAL_POS] THEN
  MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
  MAP_EVERY EXISTS_TAC [`i + 1`; `i:num`; `j:num`; `j + 1`] THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; NS_T46P410A_IHLEAF_TAC; ALL_TAC] THEN
  NS_T46P410A_ETAF_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_FZF THEN ASM_REWRITE_TAC[] THEN NS_T46P410A_IHLEAF_TAC);;

(* The constant bookkeeping for S1 and S2.                                  *)
let NS_T46P410A_SRC_CONST = prove
 (`!B cb (a:num->real) n c1 c4 (t:num->real).
     &0 <= B /\ &0 <= cb /\ (!j. &0 <= a j) /\
     c1 <= &5 * &(n + 1) * cb * a n /\
     c4 <= &5 * cb * (&1 + B) * p410a_cv a n /\
     (!i. i <= n - 1 ==> t i <= &(n + 1) * cb * (&6 * cb + &4) * a i * a(n - 1 - i))
     ==> c1 + c4 + (if n = 0 then &0 else sum(0..n-1) t) <=
         &9 * cb * (&1 + B + cb) *
         (&(n + 1) * a n + p410a_cv a n + (if n = 0 then &0 else &(n + 1) * p410a_cv a (n - 1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(if n = 0 then &0 else sum(0..n-1) t) <=
                &(n + 1) * cb * (&6 * cb + &4) * (if n = 0 then &0 else p410a_cv a (n - 1))`
  ASSUME_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL] THEN
    REWRITE_TAC[p410a_cv; GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= p410a_cv a n /\ &0 <= p410a_cv a (n - 1) /\ &0 <= a n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410A_CV_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= cb * a n /\ &0 <= cb * p410a_cv a n /\
                &0 <= &(n + 1) * cb * (if n = 0 then &0 else p410a_cv a (n - 1))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_MUL) THEN ASM_REWRITE_TAC[REAL_POS] THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL) THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&5 * &(n + 1) * cb * a n <= (&9 * (&1 + B + cb) * &(n + 1)) * (cb * a n)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&5 * &(n + 1) * cb * a n = (&5 * &(n + 1)) * (cb * a n)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= (B + cb) * &(n + 1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&5 * cb * (&1 + B) * p410a_cv a n <= (&9 * (&1 + B + cb)) * (cb * p410a_cv a n)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&5 * cb * (&1 + B) * p410a_cv a n = (&5 * (&1 + B)) * (cb * p410a_cv a n)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(n + 1) * cb * (&6 * cb + &4) * (if n = 0 then &0 else p410a_cv a (n - 1)) <=
                (&9 * (&1 + B + cb)) * (&(n + 1) * cb * (if n = 0 then &0 else p410a_cv a (n - 1)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&(n + 1) * cb * (&6 * cb + &4) * (if n = 0 then &0 else p410a_cv a (n - 1)) =
                  (&6 * cb + &4) * (&(n + 1) * cb * (if n = 0 then &0 else p410a_cv a (n - 1)))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`c1 <= &5 * &(n + 1) * cb * a n`; `c4 <= &5 * cb * (&1 + B) * p410a_cv a n`;
    `(if n = 0 then &0 else sum(0..n-1) t) <=
     &(n + 1) * cb * (&6 * cb + &4) * (if n = 0 then &0 else p410a_cv a (n - 1))`;
    `&5 * &(n + 1) * cb * a n <= (&9 * (&1 + B + cb) * &(n + 1)) * (cb * a n)`;
    `&5 * cb * (&1 + B) * p410a_cv a n <= (&9 * (&1 + B + cb)) * (cb * p410a_cv a n)`;
    `&(n + 1) * cb * (&6 * cb + &4) * (if n = 0 then &0 else p410a_cv a (n - 1)) <=
     (&9 * (&1 + B + cb)) * (&(n + 1) * cb * (if n = 0 then &0 else p410a_cv a (n - 1)))`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN REAL_ARITH_TAC);;

(* Per-term inequality for the shift-1 quadratic constants.                 *)
let NS_T46P410A_Q1_CONST = prove
 (`!cb (a:num->real) n i.
     &0 <= cb /\ (!j. &0 <= a j) /\ i <= n - 1
     ==> cb * (&3 * cb * a i) * (a (n - 1 - i) + a (n - 1 - i)) +
         cb * a i * a (n - 1 - i) +
         cb * a i * &3 * &(n - 1 - i + 1) * a (n - 1 - i)
         <= &(n + 1) * cb * (&6 * cb + &4) * a i * a (n - 1 - i)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `j = n - 1 - i` THEN
  SUBGOAL_THEN `&0 <= cb * a i * a(j:num)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(j + 1) <= &(n + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= cb * &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cb * (&3 * cb * a i) * (a j + a j) + cb * a i * a j + cb * a i * &3 * &(j + 1) * a j =
    (cb * a i * a(j:num)) * (&6 * cb + &1 + &3 * &(j + 1)) /\
    &(n + 1) * cb * (&6 * cb + &4) * a i * a j = (cb * a i * a j) * (&(n + 1) * (&6 * cb + &4))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [CONJ_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  UNDISCH_TAC `&(j + 1) <= &(n + 1)` THEN UNDISCH_TAC `&0 <= cb * &n` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410A_WB_S1 = prove
 (`!(kc:num->complex->complex) (W:num->num->real^1->complex->complex) rho B cb (a:num->real) n.
     (!j. j <= n ==> p410a_wb rho B j j (a j) (W j 0) /\ p410a_wb rho B j j (a j) (W j 1) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 2) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 3)) /\
     &0 < B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     (!m i. p51_fam B (p51_odom rho) (W m i)) /\ (!j. &0 <= a j)
     ==> p410a_wb rho B n (n + 1)
           (&9 * cb * (&1 + B + cb) *
            (&(n + 1) * a n + p410a_cv a n +
             (if n = 0 then &0 else &(n + 1) * p410a_cv a (n - 1))))
           (p410a_S1 kc W (n + 1))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IHP") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[p410a_S1; ARITH_RULE `~(n + 1 = 0)`; ARITH_RULE `(n + 1) - 1 = n`;
              ARITH_RULE `n + 1 = 1 <=> n = 0`; ARITH_RULE `(n + 1) - 2 = n - 1`] THEN
  MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
  EXISTS_TAC
   `cb * a n + cb * a n + cb * (&3 * &(n + 1) * a n) +
    sum(0..n) (\i. cb * (B * (a i * a(n - i)))) +
    (if n = 0 then &0 else
     sum(0..n-1) (\i. cb * (&3 * cb * a i) * (a (n - 1 - i) + a (n - 1 - i)) +
                      cb * a i * a (n - 1 - i) +
                      cb * a i * &3 * &(n - 1 - i + 1) * a (n - 1 - i)))` THEN
  SUBGOAL_THEN `&0 <= a(n:num)` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`] THEN NS_T46P410A_IHLEAF_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`] THEN NS_T46P410A_IHLEAF_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `(n:num) + 1` THEN
      ASM_SIMP_TAC[LE_REFL; REAL_LE_MUL; REAL_POS] THEN
      NS_T46P410A_ETAF_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_FZF THEN
      ASM_REWRITE_TAC[] THEN NS_T46P410A_IHLEAF_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_VSUM THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`; REAL_LE_MUL; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC NS_T46P410A_WB_DOWNK1 THEN EXISTS_TAC `(n:num) + 1` THEN
      ASM_SIMP_TAC[REAL_LE_MUL] THEN
      MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
      MAP_EVERY EXISTS_TAC [`i + 1`; `i:num`; `(n:num) - i`; `(n:num) - i`] THEN
      REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; NS_T46P410A_IHLEAF_TAC;
                             NS_T46P410A_IHLEAF_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[NS_T46P410A_WB_ZERO] THEN
    MATCH_MP_TAC NS_T46P410A_WB_VSUM THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_S1Q THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `cb:real`; `a:num->real`; `n:num`;
                `cb * a n + cb * a n + cb * (&3 * &(n + 1) * a n)`;
                `sum(0..n) (\i. cb * (B * (a i * a(n - i))))`;
                `\i. cb * (&3 * cb * a i) * (a (n - 1 - i) + a (n - 1 - i)) +
                     cb * a i * a (n - 1 - i) +
                     cb * a i * &3 * &(n - 1 - i + 1) * a (n - 1 - i)`]
               NS_T46P410A_SRC_CONST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `&0 <= (&(n + 1) - &1) * (cb * a n)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      REWRITE_TAC[REAL_ARITH `cb * (B * x) = (cb * B) * x`; SUM_LMUL; GSYM p410a_cv] THEN
      SUBGOAL_THEN `&0 <= cb * p410a_cv a n /\ &0 <= B * (cb * p410a_cv a n)` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; NS_T46P410A_CV_POS; REAL_LT_IMP_LE]; REAL_ARITH_TAC];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC NS_T46P410A_Q1_CONST THEN ASM_REWRITE_TAC[]];
    REAL_ARITH_TAC]);;

(* The quadratic shift-1 terms of S2 (order n >= 1, j = n - 1 - i).          *)
let NS_T46P410A_WB_S2Q = prove
 (`!(kc:num->complex->complex) (W:num->num->real^1->complex->complex) rho B cb (a:num->real) n i.
     (!j. j <= n ==> p410a_wb rho B j j (a j) (W j 0) /\ p410a_wb rho B j j (a j) (W j 1) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 2) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 3)) /\
     &0 < B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     (!m i. p51_fam B (p51_odom rho) (W m i)) /\ (!j. &0 <= a j) /\
     ~(n = 0) /\ i <= n - 1
     ==> p410a_wb rho B (n + 1) (n + 1)
           (cb * (&3 * cb * a i) * a (n - 1 - i) +
            cb * a i * a (n - 1 - i) +
            cb * a i * &3 * &(n - 1 - i + 1) * a (n - 1 - i))
           (\X z. kc 5 z * p410a_Bu kc (W i 2) X z * W (n - 1 - i) 3 X z +
                  kc 13 z * W i 2 X z * W (n - 1 - i) 2 X z +
                  kc 7 z * W i 2 X z * p51_fZ (W (n - 1 - i) 2) X z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IHP") STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `j = n - 1 - i` THEN
  SUBGOAL_THEN `n = (i + 1) + j` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a(i:num) /\ &0 <= a(j:num)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `cb * a * &3 * e * b = cb * (a * (&3 * e * b))`;
              REAL_ARITH `cb * a * b = cb * (a * b)`] THEN
  MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`; REAL_LE_MUL; REAL_LE_ADD; REAL_POS] THEN
    MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
    MAP_EVERY EXISTS_TAC [`i + 1`; `i + 1`; `j + 1`; `j:num`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_ARITH_TAC;
      NS_T46P410A_ETAF_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_BU THEN ASM_REWRITE_TAC[] THEN
      NS_T46P410A_IHLEAF_TAC;
      NS_T46P410A_IHLEAF_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `(n:num) - 1` THEN
    ASM_SIMP_TAC[ARITH_RULE `n - 1 <= n + 1`; REAL_LE_MUL] THEN
    MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
    MAP_EVERY EXISTS_TAC [`i + 1`; `i:num`; `j + 1`; `j:num`] THEN
    REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; NS_T46P410A_IHLEAF_TAC;
                           NS_T46P410A_IHLEAF_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`; REAL_LE_MUL; REAL_POS] THEN
  MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
  MAP_EVERY EXISTS_TAC [`i + 1`; `i:num`; `j + 1`; `j + 1`] THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; NS_T46P410A_IHLEAF_TAC; ALL_TAC] THEN
  NS_T46P410A_ETAF_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_FZF THEN ASM_REWRITE_TAC[] THEN
  NS_T46P410A_IHLEAF_TAC);;

(* The pressure terms of S2 (shift 0, i <= n).                               *)
let NS_T46P410A_WB_S2P = prove
 (`!(kc:num->complex->complex) q (W:num->num->real^1->complex->complex) rho B cb (a:num->real) n i.
     (!j. j <= n ==> p410a_wb rho B j j (a j) (W j 0) /\ p410a_wb rho B j j (a j) (W j 1) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 2) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 3)) /\
     &0 < B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     q holomorphic_on p51_odom rho /\ (!w. w IN p51_odom rho ==> norm(q w) <= &1) /\
     (!m i. p51_fam B (p51_odom rho) (W m i)) /\ (!j. &0 <= a j) /\ i <= n
     ==> p410a_wb rho B (n + 1) (n + 1) (&5 * cb * (a i * a (n - i)))
           (\X z. kc 7 z * p51_fZ (\X z. q z * p51_famI (\X z. W i 0 X z * W (n - i) 0 X z) X z) X z +
                  kc 11 z * q z * p51_famI (\X z. W i 0 X z * W (n - i) 0 X z) X z +
                  kc 12 z * q z * Cx(drop X) * W i 0 X z * W (n - i) 0 X z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IHP") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `open(p51_odom rho)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  ABBREV_TAC `P = \X z. (W:num->num->real^1->complex->complex) i 0 X z * W (n - i) 0 X z` THEN
  SUBGOAL_THEN `p51_fam B (p51_odom rho) (P:real^1->complex->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN NS_T46P410A_FAM_TAC [] NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a(i:num) * a(n - i)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `p410a_wb rho B n n (a i * a(n - i)) (P:real^1->complex->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
    MAP_EVERY EXISTS_TAC [`i:num`; `i:num`; `(n:num) - i`; `(n:num) - i`] THEN
    REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; NS_T46P410A_IHLEAF_TAC;
                           NS_T46P410A_IHLEAF_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(n + 0 + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (a i * a(n - i)) / &(n + 0 + 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `p410a_wb rho B (n + 1) n (&1 * ((a i * a(n - i)) / &(n + 0 + 1)))
                  (\X z. q z * p51_famI (P:real^1->complex->complex) X z)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_COEF THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_T46P410A_WB_FAMI THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B (p51_odom rho) (\X z. q z * p51_famI (P:real^1->complex->complex) X z)`
  ASSUME_TAC THENL [NS_T46P410A_FAM_TAC [] NO_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
  EXISTS_TAC `cb * (&3 * &(n + 1) * (&1 * ((a i * a(n - i)) / &(n + 0 + 1)))) +
              cb * (&1 * ((a i * a(n - i)) / &(n + 0 + 1))) +
              cb * (&1 * (a i * a(n - i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `(n:num) + 1` THEN
      ASM_SIMP_TAC[LE_REFL; REAL_LE_MUL; REAL_POS] THEN
      NS_T46P410A_ETAF_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_FZF THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`; REAL_LE_MUL; REAL_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`; REAL_LE_MUL; REAL_POS] THEN
    MATCH_MP_TAC NS_T46P410A_WB_COEF THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `p410a_wb rho B n n (a i * a(n - i)) (P:real^1->complex->complex)` THEN
    EXPAND_TAC "P" THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rho:real`; `B:real`; `n:num`; `n:num`; `(a:num->real) i * a((n:num) - i)`;
                   `\X z. (W:num->num->real^1->complex->complex) i 0 X z * W (n - i) 0 X z`]
                  NS_T46P410A_WB_FXE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 * &(n + 1) * (&1 * ((a i * a(n - i)) / &(n + 0 + 1))) = &3 * (a i * a(n - i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `n + 0 + 1 = n + 1`] THEN
    SUBGOAL_THEN `~(&(n + 1) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a i * a(n - i)) / &(n + 0 + 1) <= a i * a(n - i)` MP_TAC THENL
   [REWRITE_TAC[real_div] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= cb * ((a:num->real) i * a((n:num) - i))` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `cb * ((a i * a(n - i)) / &(n + 0 + 1)) <= cb * (a i * a(n - i))` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46P410A_WB_S2 = prove
 (`!(kc:num->complex->complex) q (W:num->num->real^1->complex->complex) rho B cb (a:num->real) n.
     (!j. j <= n ==> p410a_wb rho B j j (a j) (W j 0) /\ p410a_wb rho B j j (a j) (W j 1) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 2) /\
                     p410a_wb rho B (j + 1) j (a j) (W j 3)) /\
     &0 < B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     q holomorphic_on p51_odom rho /\ (!w. w IN p51_odom rho ==> norm(q w) <= &1) /\
     (!m i. p51_fam B (p51_odom rho) (W m i)) /\ (!j. &0 <= a j)
     ==> p410a_wb rho B (n + 1) (n + 1)
           (&9 * cb * (&1 + B + cb) *
            (&(n + 1) * a n + p410a_cv a n +
             (if n = 0 then &0 else &(n + 1) * p410a_cv a (n - 1))))
           (p410a_S2 kc q W (n + 1))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IHP") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[p410a_S2; ARITH_RULE `~(n + 1 = 0)`; ARITH_RULE `(n + 1) - 1 = n`;
              ARITH_RULE `n + 1 = 1 <=> n = 0`; ARITH_RULE `(n + 1) - 2 = n - 1`] THEN
  MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
  EXISTS_TAC
   `cb * (a:num->real) n + cb * a n + cb * (&3 * &(n + 1) * a n) +
    sum(0..n) (\i. &5 * cb * (a i * a(n - i))) +
    (if n = 0 then &0 else
     sum(0..n-1) (\i. cb * (&3 * cb * a i) * a (n - 1 - i) +
                      cb * a i * a (n - 1 - i) +
                      cb * a i * &3 * &(n - 1 - i + 1) * a (n - 1 - i)))` THEN
  SUBGOAL_THEN `&0 <= (a:num->real) n` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`] THEN NS_T46P410A_IHLEAF_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[ARITH_RULE `n <= n + 1`] THEN NS_T46P410A_IHLEAF_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_CU THEN EXISTS_TAC `(n:num) + 1` THEN
      ASM_SIMP_TAC[LE_REFL; REAL_LE_MUL; REAL_POS] THEN
      NS_T46P410A_ETAF_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_FZF THEN
      ASM_REWRITE_TAC[] THEN NS_T46P410A_IHLEAF_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_VSUM THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_S2P THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[NS_T46P410A_WB_ZERO] THEN
    MATCH_MP_TAC NS_T46P410A_WB_VSUM THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_S2Q THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `cb:real`; `a:num->real`; `n:num`;
                `cb * (a:num->real) n + cb * a n + cb * (&3 * &(n + 1) * a n)`;
                `sum(0..n) (\i. &5 * cb * ((a:num->real) i * a(n - i)))`;
                `\i. cb * (&3 * cb * (a:num->real) i) * a (n - 1 - i) +
                     cb * a i * a (n - 1 - i) +
                     cb * a i * &3 * &(n - 1 - i + 1) * a (n - 1 - i)`]
               NS_T46P410A_SRC_CONST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `&0 <= (&(n + 1) - &1) * (cb * (a:num->real) n)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      REWRITE_TAC[SUM_LMUL; GSYM p410a_cv] THEN
      SUBGOAL_THEN `&0 <= cb * p410a_cv a n /\ &0 <= B * (cb * p410a_cv a n)` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; NS_T46P410A_CV_POS; REAL_LT_IMP_LE]; REAL_ARITH_TAC];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `cb * (&3 * cb * (a:num->real) i) * (a (n - 1 - i) + a (n - 1 - i)) +
                  cb * a i * a (n - 1 - i) +
                  cb * a i * &3 * &(n - 1 - i + 1) * a (n - 1 - i)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `x <= y ==> x + z <= y + z`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS]; ALL_TAC] THEN
        MP_TAC(SPEC `n - 1 - i` (ASSUME `!j. &0 <= (a:num->real) j`)) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC NS_T46P410A_Q1_CONST THEN ASM_REWRITE_TAC[]]];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The four components of order n + 1 from the bounds of S1, S2.             *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_WB_ORDS = prove
 (`!(kc:num->complex->complex) q rho B cb (a:num->real) n.
     (!j. j <= n ==> p410a_wball rho B j (a j) (p410a_ord kc q)) /\
     &0 < B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\
     (!j. kc j holomorphic_on p51_odom rho) /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     q holomorphic_on p51_odom rho /\ (!w. w IN p51_odom rho ==> norm(q w) <= &1) /\
     (!j. &0 <= a j)
     ==> p410a_wball rho B (n + 1)
           ((&1 + exp(cb * B) + B * cb * exp(cb * B)) *
            (&9 * cb * (&1 + B + cb) *
             (&(n + 1) * a n + p410a_cv a n +
              (if n = 0 then &0 else &(n + 1) * p410a_cv a (n - 1)))) / &(n + 2))
           (p410a_ord kc q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `W = p410a_ord (kc:num->complex->complex) q` THEN
  SUBGOAL_THEN `!k. (W:num->num->real^1->complex->complex) k = p410a_step kc q W k`
  (LABEL_TAC "WEQ") THENL
   [EXPAND_TAC "W" THEN MATCH_ACCEPT_TAC NS_T46P410A_ORD_EQ; ALL_TAC] THEN
  SUBGOAL_THEN `!m i. p51_fam B (p51_odom rho) ((W:num->num->real^1->complex->complex) m i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_T46P410A_ORD_FAM THEN EXISTS_TAC `cb:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= n ==> p410a_wb rho B j j (a j) ((W:num->num->real^1->complex->complex) j 0) /\
                   p410a_wb rho B j j (a j) (W j 1) /\
                   p410a_wb rho B (j + 1) j (a j) (W j 2) /\
                   p410a_wb rho B (j + 1) j (a j) (W j 3)`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_T46P410A_WBALL_PARTS]; ALL_TAC] THEN
  ABBREV_TAC `AA = &9 * cb * (&1 + B + cb) *
                   (&(n + 1) * (a:num->real) n + p410a_cv a n +
                    (if n = 0 then &0 else &(n + 1) * p410a_cv a (n - 1)))` THEN
  ABBREV_TAC `E = exp(cb * B)` THEN
  SUBGOAL_THEN `&1 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 + cb * B` THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= AA` ASSUME_TAC THENL
   [EXPAND_TAC "AA" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(ASM_REAL_ARITH_TAC) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; NS_T46P410A_CV_POS] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL; REAL_LE_MUL; REAL_POS; NS_T46P410A_CV_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_wb rho B n (n + 1) AA (p410a_S1 kc (W:num->num->real^1->complex->complex) (n + 1)) /\
                p410a_wb rho B (n + 1) (n + 1) AA (p410a_S2 kc q W (n + 1))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "AA" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_S1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410A_WB_S2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B (p51_odom rho) (p410a_S1 kc (W:num->num->real^1->complex->complex) (n + 1)) /\
                p51_fam B (p51_odom rho) (p410a_S2 kc q W (n + 1))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_FAM_S1; MATCH_MP_TAC NS_T46P410A_FAM_S2] THEN
    ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
    ALL_TAC] THEN
  (* the half sources *)
  SUBGOAL_THEN `p51_fam B (p51_odom rho)
                  (\X z. Cx(&1 / &2) * p410a_S1 kc (W:num->num->real^1->complex->complex) (n + 1) X z) /\
                p51_fam B (p51_odom rho) (\X z. Cx(&1 / &2) * p410a_S2 kc q W (n + 1) X z)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `open(p51_odom rho)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
    CONJ_TAC THEN NS_T46P410A_FAM_TAC [] NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(n + 2) /\ &0 < &(n + 1)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  (* H = famI M1 (S1 / 2) and Phi *)
  SUBGOAL_THEN `p410a_wb rho B (n + 1) (n + 1) (((AA / &2) / &(n + 1 + 1)) / &(n + 0 + 1))
                  (p410a_H kc (W:num->num->real^1->complex->complex) (n + 1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410a_H; ARITH_RULE `~(n + 1 = 0)`] THEN
    MATCH_MP_TAC NS_T46P410A_WB_FAMI THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_FAM_FM THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
      MATCH_MP_TAC NS_T46P410A_WB_FMF THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410A_WB_HALF THEN ASM_REWRITE_TAC[ETA_AX];
      REPEAT(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  ABBREV_TAC `Pc = (((AA / &2) / &(n + 1 + 1)) / &(n + 0 + 1)) * E` THEN
  SUBGOAL_THEN `&0 <= Pc /\ Pc <= AA * E / &(n + 2)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Pc" THEN REWRITE_TAC[ARITH_RULE `n + 1 + 1 = n + 2`; ARITH_RULE `n + 0 + 1 = n + 1`] THEN
    SUBGOAL_THEN `((AA / &2) / &(n + 2)) / &(n + 1) * E =
                  (AA * E / &(n + 2)) * (inv(&(n + 1)) / &2)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= AA * E / &(n + 2) /\ &0 <= inv(&(n + 1)) /\ inv(&(n + 1)) <= &1`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_INV_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_wb rho B (n + 1) (n + 1) Pc ((W:num->num->real^1->complex->complex) (n + 1) 0)`
  ASSUME_TAC THENL
   [USE_THEN "WEQ" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[p410a_step] THEN EXPAND_TAC "Pc" THEN EXPAND_TAC "E" THEN
    MATCH_MP_TAC NS_T46P410A_R0_WB THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN MATCH_MP_TAC NS_T46P410A_FAM_H THEN
      ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
      REPEAT(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_wball] THEN
  ABBREV_TAC `K2 = &1 + E + B * cb * E` THEN
  SUBGOAL_THEN `&0 <= B * cb * E` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= AA * inv(&((n:num) + 2))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (AA * inv(&((n:num) + 2))) * (B * cb * E) /\ &0 <= (AA * inv(&((n:num) + 2))) * E`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `AA * E / &(n + 2) <= K2 * AA / &(n + 2) /\ AA / &(n + 2) <= K2 * AA / &(n + 2) /\
                (B * cb * (AA * E) + AA) / &(n + 2) <= K2 * AA / &(n + 2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K2" THEN REWRITE_TAC[real_div] THEN
    UNDISCH_TAC `&0 <= AA * inv(&((n:num) + 2))` THEN
    UNDISCH_TAC `&0 <= (AA * inv(&((n:num) + 2))) * (B * cb * E)` THEN
    UNDISCH_TAC `&0 <= (AA * inv(&((n:num) + 2))) * E` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_MONO THEN EXISTS_TAC `Pc:real` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    (* Psi *)
    USE_THEN "WEQ" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[p410a_step; ARITH_RULE `~(1 = 0)`] THEN
    MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
    EXISTS_TAC `(B * (cb * Pc) + AA / &2) / &((n:num) + 1 + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_FX THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_WB_FMF THEN CONJ_TAC THENL
         [SUBGOAL_THEN `open(p51_odom rho)` ASSUME_TAC THENL
           [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
          SUBGOAL_THEN `p51_fam B (p51_odom rho)
                          (p410a_R0 (kc 0) (p410a_H kc (W:num->num->real^1->complex->complex) (n + 1)))`
          ASSUME_TAC THENL
           [UNDISCH_TAC `!m i. p51_fam B (p51_odom rho) ((W:num->num->real^1->complex->complex) m i)` THEN
            DISCH_THEN(MP_TAC o SPECL [`n + 1`; `0`]) THEN
            USE_THEN "WEQ" (fun th -> ONCE_REWRITE_TAC[th]) THEN
            REWRITE_TAC[p410a_step];
            ALL_TAC] THEN
          NS_T46P410A_FAM_TAC [] NO_TAC;
          ALL_TAC] THEN
        MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_T46P410A_WB_DOWNK1 THEN EXISTS_TAC `(n:num) + 1` THEN
          ASM_SIMP_TAC[REAL_LE_MUL] THEN MATCH_MP_TAC NS_T46P410A_WB_COEF THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `p410a_wb rho B (n + 1) (n + 1) Pc ((W:num->num->real^1->complex->complex) (n + 1) 0)` THEN
          USE_THEN "WEQ" (fun th -> ONCE_REWRITE_TAC[th]) THEN
          REWRITE_TAC[p410a_step; ETA_AX];
          MATCH_MP_TAC NS_T46P410A_WB_HALF THEN ASM_REWRITE_TAC[ETA_AX]];
        MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
         [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(B * cb * (AA * E) + AA) / &((n:num) + 2)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `n + 1 + 1 = n + 2`; real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `(B:real) * cb * Pc <= B * cb * (AA * E)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `AA * E / &((n:num) + 2)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[real_div] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    (* u *)
    USE_THEN "WEQ" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[p410a_step; ARITH_RULE `~(2 = 0) /\ ~(2 = 1)`] THEN
    MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
    EXISTS_TAC `((AA / &2) / &(((n:num) + 1) + 0 + 1)) / &(((n:num) + 1) + 0 + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_FAMI THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_FAM_FM THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
        MATCH_MP_TAC NS_T46P410A_WB_FMF THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_T46P410A_WB_HALF THEN ASM_REWRITE_TAC[ETA_AX];
        REPEAT(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `AA / &((n:num) + 2)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `(n + 1) + 0 + 1 = n + 2`; real_div; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `inv(&((n:num) + 2)) <= &1 /\ &0 <= inv(&((n:num) + 2))` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `t = inv(&((n:num) + 2))` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:real) * t <= &1 * t` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    (* omega *)
    USE_THEN "WEQ" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[p410a_step; ARITH_RULE `~(3 = 0) /\ ~(3 = 1) /\ ~(3 = 2)`] THEN
    MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
    EXISTS_TAC `(AA / &2) / &(((n:num) + 1) + 0 + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_FX THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_WB_FMF THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_T46P410A_WB_HALF THEN ASM_REWRITE_TAC[ETA_AX];
        REPEAT(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `AA / &((n:num) + 2)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `(n + 1) + 0 + 1 = n + 2`; real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46P410A_WB_CONST = prove
 (`!rho B cb (c:complex->complex).
     (!w. w IN p51_odom rho ==> norm(c w) <= cb)
     ==> p410a_wb rho B 0 0 cb (\X:real^1 z. c z)`,
  REWRITE_TAC[p410a_wb; real_pow; real_div; REAL_INV_1; REAL_MUL_RID] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPECL [`s:real`; `rho:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]);;

(* Order 0: Phi_0 = R0(kc 0)(1), Psi_0, u_0 = I M0(kc 14 / 2), omega_0.      *)
let NS_T46P410A_WB_ORD0 = prove
 (`!(kc:num->complex->complex) q rho B cb.
     &0 < B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\
     (!j. kc j holomorphic_on p51_odom rho) /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     q holomorphic_on p51_odom rho
     ==> p410a_wball rho B 0 (exp(cb * B) + B * cb * exp(cb * B) + cb) (p410a_ord kc q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `W = p410a_ord (kc:num->complex->complex) q` THEN
  SUBGOAL_THEN `!k. (W:num->num->real^1->complex->complex) k = p410a_step kc q W k`
  (LABEL_TAC "WEQ") THENL
   [EXPAND_TAC "W" THEN MATCH_ACCEPT_TAC NS_T46P410A_ORD_EQ; ALL_TAC] THEN
  ABBREV_TAC `E = exp(cb * B)` THEN
  SUBGOAL_THEN `&1 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 + cb * B` THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B * cb * E` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `open(p51_odom rho)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B (p51_odom rho) (p410a_R0 (kc 0) (\X:real^1 z:complex. Cx(&1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_R0_FAM THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[] THEN
    NS_T46P410A_FAM_TAC [] NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_wb rho B 0 0 (&1 * E) (p410a_R0 (kc 0) (\X:real^1 z:complex. Cx(&1)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC NS_T46P410A_R0_WB THEN ASM_SIMP_TAC[REAL_POS] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST];
      MATCH_MP_TAC NS_T46P410A_WB_CONST THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_wb rho B 0 0 (cb / &2) (\X:real^1 z. Cx(&1 / &2) * kc 14 z)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_HALF THEN MATCH_MP_TAC NS_T46P410A_WB_CONST THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B (p51_odom rho) (\X:real^1 z. Cx(&1 / &2) * kc 14 z)` ASSUME_TAC THENL
   [NS_T46P410A_FAM_TAC [] NO_TAC; ALL_TAC] THEN
  REWRITE_TAC[p410a_wball] THEN
  USE_THEN "WEQ" (fun th -> ONCE_REWRITE_TAC[th]) THEN
  REWRITE_TAC[p410a_step; p410a_H; p410a_S1; p410a_S2; ARITH_RULE `~(1 = 0) /\ ~(2 = 0) /\
              ~(2 = 1) /\ ~(3 = 0) /\ ~(3 = 1) /\ ~(3 = 2)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_MONO THEN EXISTS_TAC `&1 * E` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
    EXISTS_TAC `B * ((cb * (&1 * E) + &0 / &2) / &(0 + 1 + 1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_DOWNK1 THEN EXISTS_TAC `0 + 1` THEN REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_WB_FX THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_T46P410A_WB_FMF THEN CONJ_TAC THENL
           [NS_T46P410A_FAM_TAC [] NO_TAC; ALL_TAC] THEN
          MATCH_MP_TAC NS_T46P410A_WB_ADD THEN CONJ_TAC THENL
           [MATCH_MP_TAC NS_T46P410A_WB_COEF THEN ASM_SIMP_TAC[ETA_AX] THEN ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC NS_T46P410A_WB_HALF THEN REWRITE_TAC[NS_T46P410A_WB_ZERO]];
          ALL_TAC];
        ALL_TAC] THEN
      (MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
       MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
        [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);
      ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `B * (cb * (&1 * E) + &0 / &2) / &2 = (B * cb * E) / &2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
    EXISTS_TAC `((cb / &2) / &(0 + 0 + 1)) / &(0 + 0 + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_FAMI THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_FAM_FM THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_T46P410A_WB_FMF THEN ASM_REWRITE_TAC[];
        REPEAT(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC];
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
    EXISTS_TAC `(cb / &2) / &(0 + 0 + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_FX THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_WB_FMF THEN ASM_REWRITE_TAC[];
        REPEAT(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC];
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The majorant a_j = M K^j / (j+1)^2: convolution estimate.                 *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_BASEL = prove
 (`!n. sum(0..n) (\i. inv(&(i + 1) pow 2)) <= &2 - inv(&(n + 1))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN `inv(&(SUC n + 1) pow 2) <= inv(&(n + 1)) - inv(&(SUC n + 1))` MP_TAC THENL
   [ALL_TAC; UNDISCH_TAC `sum(0..n) (\i. inv(&(i + 1) pow 2)) <= &2 - inv(&(n + 1))` THEN
    REAL_ARITH_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_SUC] THEN
  ABBREV_TAC `x = &n + &1` THEN
  SUBGOAL_THEN `&1 <= x` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&n + &1) + &1 = x + &1` SUBST1_TAC THENL [EXPAND_TAC "x" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv x - inv(x + &1) = inv(x * (x + &1))` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(x = &0) /\ ~(x + &1 = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410A_INVSQ_TERM = prove
 (`!x y. &0 < x /\ &0 < y
         ==> inv(x pow 2 * y pow 2) <= &2 / (x + y) pow 2 * (inv(x pow 2) + inv(y pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(x pow 2 * y pow 2) = inv(x pow 2 + y pow 2) * (inv(x pow 2) + inv(y pow 2))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(x pow 2 = &0) /\ ~(y pow 2 = &0) /\ ~(x pow 2 + y pow 2 = &0)` MP_TAC THENL
     [SUBGOAL_THEN `&0 < x pow 2 /\ &0 < y pow 2` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_POW_LT]; REAL_ARITH_TAC];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `&2 / (x + y) pow 2 = inv((x + y) pow 2 / &2)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `x - y` REAL_LE_POW_2) THEN REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC]);;

let NS_T46P410A_CONV_INVSQ = prove
 (`!n. sum(0..n) (\i. inv(&(i + 1) pow 2 * &(n - i + 1) pow 2)) <= &8 / &(n + 2) pow 2`,
  GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(0..n) (\i. &2 / &(n + 2) pow 2 *
                             (inv(&(i + 1) pow 2) + inv(&(n - i + 1) pow 2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `&(n + 2) = &(i + 1) + &(n - i + 1)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_INVSQ_TERM THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL; SUM_ADD_NUMSEG] THEN
  SUBGOAL_THEN `sum(0..n) (\i. inv(&(n - i + 1) pow 2)) = sum(0..n) (\i. inv(&(i + 1) pow 2))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\i. inv(&(i + 1) pow 2)`; `0`; `n:num`] SUM_REFLECT) THEN
    REWRITE_TAC[LT; SUB_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` NS_T46P410A_BASEL) THEN
  SUBGOAL_THEN `&0 <= inv(&(n + 1)) /\ &0 < &(n + 2) pow 2` MP_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
      MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `S = sum(0..n) (\i. inv(&(i + 1) pow 2))` THEN
  ABBREV_TAC `D = &(n + 2) pow 2` THEN STRIP_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[real_div] THEN
  SUBGOAL_THEN `(&2 * inv D) * (S + S) <= (&2 * inv D) * &4` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

let NS_T46P410A_CV_MAJ = prove
 (`!M K n. &0 <= M /\ &0 <= K
           ==> p410a_cv (\j. M * K pow j / &(j + 1) pow 2) n <=
               (M * (M * K pow n)) * (&8 / &(n + 2) pow 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_cv] THEN
  SUBGOAL_THEN
   `sum(0..n) (\i. (M * K pow i / &(i + 1) pow 2) * (M * K pow (n - i) / &(n - i + 1) pow 2)) =
    (M * (M * K pow n)) * sum(0..n) (\i. inv(&(i + 1) pow 2 * &(n - i + 1) pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `K pow n = K pow i * K pow (n - i)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NS_T46P410A_CONV_INVSQ] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_POW_LE]);;

(* The majorant inequality: the order-(n+1) constant produced by WB_ORDS   *)
(* from a_j = M K^j / (j+1)^2 (j <= n) is at most a_(n+1).                   *)
let NS_T46P410A_MAJ = prove
 (`!C M K n.
     &1 <= M /\ &16 * M <= K /\ C * (&3 + &8 * M) <= K /\ &0 <= C
     ==> C * ((&(n + 1) * (\j. M * K pow j / &(j + 1) pow 2) n +
               p410a_cv (\j. M * K pow j / &(j + 1) pow 2) n +
               (if n = 0 then &0
                else &(n + 1) * p410a_cv (\j. M * K pow j / &(j + 1) pow 2) (n - 1))) / &(n + 2))
         <= (\j. M * K pow j / &(j + 1) pow 2) (n + 1)`,
  REPEAT STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(n + 1) /\ &0 < &(n + 2) /\ &(n + 1) + &1 = &(n + 2) /\ &1 <= &(n + 1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; REAL_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(n + 1) + 1 = n + 2`] THEN
  ABBREV_TAC `x = &(n + 1)` THEN ABBREV_TAC `y = &(n + 2)` THEN
  ABBREV_TAC `P = M * K pow n` THEN
  SUBGOAL_THEN `&0 <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the three pieces of A *)
  SUBGOAL_THEN `x * M * K pow n / x pow 2 = P / x` SUBST1_TAC THENL
   [EXPAND_TAC "P" THEN UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `p410a_cv (\j. M * K pow j / &(j + 1) pow 2) n <= &8 * M * P / y pow 2`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:real`; `K:real`; `n:num`] NS_T46P410A_CV_MAJ) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `T3 = if n = 0 then &0
                   else x * p410a_cv (\j. M * K pow j / &(j + 1) pow 2) (n - 1)` THEN
  SUBGOAL_THEN `T3 * K <= &8 * M * P / x /\ &0 <= T3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "T3" THEN COND_CASES_TAC THENL
     [REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL; real_div] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:real`; `K:real`; `n - 1`] NS_T46P410A_CV_MAJ) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(n - 1) + 2 = n + 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `K pow (n - 1) * K = K pow n` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= p410a_cv (\j. M * K pow j / &(j + 1) pow 2) (n - 1)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_CV_POS THEN GEN_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_POW_2];
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(x * (M * (M * K pow (n - 1)) * (&8 / x pow 2))) * K` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN EXPAND_TAC "P" THEN
      UNDISCH_TAC `K pow (n - 1) * K = K pow n` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  (* the final estimate, with r = y / x <= 2 and t = 1 / y <= 1 *)
  SUBGOAL_THEN `y <= &2 * x /\ &1 <= y` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `M * K pow (n + 1) / y pow 2 = (M * K pow n * K) / y pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < y pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `(C * ((P / x + p410a_cv (\j. M * K pow j / &(j + 1) pow 2) n + T3) / y)) * y pow 2 =
                C * ((P / x + p410a_cv (\j. M * K pow j / &(j + 1) pow 2) n + T3) * y)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `(P / x + p410a_cv (\j. M * K pow j / &(j + 1) pow 2) n + T3) * y <=
                &2 * P + &8 * M * P + T3 * y` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `a * y <= a' /\ b * y <= b' ==> (a + b + c) * y <= a' + b' + c * y`) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `P / x * y = P * (y / x) /\ &2 * P = P * &2` (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&8 * M * P / y pow 2) * y` THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(&8 * M * P / y pow 2) * y = (&8 * M * P) * inv y` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `T3 * y * K <= &16 * M * P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&8 * M * P / x) * y` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `T3 * y * K = (T3 * K) * y` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&8 * M * P / x) * y = (&8 * M * P) * (y / x)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&16 * M * P = (&8 * M * P) * &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `C * T3 * y <= C * P` ASSUME_TAC THENL
   [ASM_CASES_TAC `K = &0` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `T3 * y <= P` ASSUME_TAC THENL
     [SUBGOAL_THEN `(T3 * y) * K <= P * K` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&16 * M * P` THEN CONJ_TAC THENL
         [UNDISCH_TAC `T3 * y * K <= &16 * M * P` THEN REAL_ARITH_TAC;
          REWRITE_TAC[REAL_ARITH `&16 * M * P = (&16 * M) * P`] THEN
          GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_REAL_ARITH_TAC];
        ASM_SIMP_TAC[REAL_LE_RMUL_EQ]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `C * (&2 * P + &8 * M * P + T3 * y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `C * (&2 * P + &8 * M * P + T3 * y) = (C * (&2 + &8 * M)) * P + C * T3 * y`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(C * (&2 + &8 * M)) * P + C * P <= K * P` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_ADD_RDISTRIB; REAL_ARITH `c * (&2 + e) + c = c * (&3 + e)`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `C * T3 * y <= C * P` THEN EXPAND_TAC "P" THEN REAL_ARITH_TAC);;

let NS_T46P410A_WBALL_MONO = prove
 (`!rho B j a a' (W:num->num->real^1->complex->complex).
     p410a_wball rho B j a W /\ a <= a' ==> p410a_wball rho B j a' W`,
  REWRITE_TAC[p410a_wball] THEN MESON_TAC[NS_T46P410A_WB_MONO]);;

let p410a_maj = new_definition
 `p410a_maj M K (j:num) = M * K pow j / &(j + 1) pow 2`;;

let NS_T46P410A_MAJ_EQ = prove
 (`!M K. p410a_maj M K = (\j. M * K pow j / &(j + 1) pow 2)`,
  REWRITE_TAC[FUN_EQ_THM; p410a_maj]);;

let NS_T46P410A_MAJ2 = prove
 (`!C M K n.
     &1 <= M /\ &16 * M <= K /\ C * (&3 + &8 * M) <= K /\ &0 <= C
     ==> C * ((&(n + 1) * p410a_maj M K n + p410a_cv (p410a_maj M K) n +
               (if n = 0 then &0 else &(n + 1) * p410a_cv (p410a_maj M K) (n - 1))) / &(n + 2))
         <= p410a_maj M K (n + 1)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`C:real`; `M:real`; `K:real`; `n:num`] NS_T46P410A_MAJ) THEN
  REWRITE_TAC[NS_T46P410A_MAJ_EQ]);;

(* Weighted bounds of all orders with the majorant M K^k / (k+1)^2.         *)
let NS_T46P410A_WB_ORD = prove
 (`!rho B cb.
     &0 < B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb
     ==> ?M K. &1 <= M /\ &1 <= K /\
               !(kc:num->complex->complex) q.
                 (!j. kc j holomorphic_on p51_odom rho) /\
                 (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
                 q holomorphic_on p51_odom rho /\ (!w. w IN p51_odom rho ==> norm(q w) <= &1)
                 ==> !k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `E = exp(cb * B)` THEN
  SUBGOAL_THEN `&1 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 + cb * B` THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B * cb * E` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `M = E + B * cb * E + cb` THEN
  SUBGOAL_THEN `&1 <= M` ASSUME_TAC THENL [EXPAND_TAC "M" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `C = (&1 + E + B * cb * E) * (&9 * cb * (&1 + B + cb))` THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`M:real`; `C * (&3 + &8 * M) + &16 * M + &1`] THEN
  ABBREV_TAC `K = C * (&3 + &8 * M) + &16 * M + &1` THEN
  SUBGOAL_THEN `&0 <= C * (&3 + &8 * M)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= K /\ &16 * M <= K /\ C * (&3 + &8 * M) <= K` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!j. &0 <= p410a_maj M K j` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[p410a_maj] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`kc:num->complex->complex`; `q:complex->complex`] THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410A_WBALL_MONO THEN
    EXISTS_TAC `exp(cb * B) + B * cb * exp(cb * B) + cb` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_ORD0 THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[p410a_maj] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[real_pow; REAL_DIV_1; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `k = (k - 1) + 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `n = k - 1` THEN
  MATCH_MP_TAC NS_T46P410A_WBALL_MONO THEN
  EXISTS_TAC `(&1 + E + B * cb * E) *
              (&9 * cb * (&1 + B + cb) *
               (&(n + 1) * p410a_maj M K n + p410a_cv (p410a_maj M K) n +
                (if n = 0 then &0 else &(n + 1) * p410a_cv (p410a_maj M K) (n - 1)))) /
              &(n + 2)` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC NS_T46P410A_WB_ORDS THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `AA = &(n + 1) * p410a_maj M K n + p410a_cv (p410a_maj M K) n +
                   (if n = 0 then &0 else &(n + 1) * p410a_cv (p410a_maj M K) (n - 1))` THEN
  SUBGOAL_THEN `(&1 + E + B * cb * E) * (&9 * cb * (&1 + B + cb) * AA) / &(n + 2) =
                C * (AA / &(n + 2))` SUBST1_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXPAND_TAC "AA" THEN MATCH_MP_TAC NS_T46P410A_MAJ2 THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f6 (Prop B.2, part 6): geometrically dominated series of        *)
(* families (p410a_gs B r0 th G: |G n| <= A th^n on [0,B] x cdom s for every *)
(* s < r0) and their sums p410a_gsum G: pointwise and uniform convergence,  *)
(* continuity, termwise z-derivative and radial averages, closure under     *)
(* sums, coefficients, d_z, M_j, X and Cauchy products.                      *)
(* ========================================================================= *)

let p410a_gs = new_definition
 `p410a_gs B r0 th (G:num->real^1->complex->complex) <=>
    (!n. p51_fcont B (p51_odom r0) (G n)) /\
    (!s. &0 < s /\ s < r0
         ==> ?A. &0 <= A /\
                 !n x w. x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                         ==> norm(G n x w) <= A * th pow n)`;;

let p410a_gsum = new_definition
 `p410a_gsum (G:num->real^1->complex->complex) = \X z. infsum (from 0) (\n. G n X z)`;;

let NS_T46P410A_GEOM_SUMS = prove
 (`!A th. &0 <= th /\ th < &1
          ==> ((lift o (\n. A * th pow n)) sums lift(A / (&1 - th))) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_SUMS] THEN
  MP_TAC(SPECL [`0`; `th:real`] REAL_SUMS_GP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `A:real` o MATCH_MP REAL_SERIES_LMUL) THEN
  REWRITE_TAC[real_pow; real_div; REAL_MUL_LID; REAL_MUL_ASSOC]);;

let NS_T46P410A_GEOM_PARTIAL = prove
 (`!A th N. &0 <= A /\ &0 <= th /\ th < &1
            ==> sum(0..N) (\n. A * th pow n) <= A / (&1 - th)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`N:num`,`N:num`) THEN
  MATCH_MP_TAC NS_T46P410A_PARTIAL_LE THEN
  ASM_SIMP_TAC[NS_T46P410A_GEOM_SUMS] THEN GEN_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE]);;

(* Points of odom r0 lie in some cdom s with s < r0.                         *)
let NS_T46P410A_ODOM_IN_CDOM = prove
 (`!r0 w. w IN p51_odom r0 ==> ?s. &0 < s /\ s < r0 /\ w IN p51_cdom s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r0:real`; `w:complex`] NS_P55L51_ODOM_LOCAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `s:real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`w:complex`; `d:real`] CENTRE_IN_CBALL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM SET_TAC[]);;

let NS_T46P410A_GS_ABS = prove
 (`!B r0 th (G:num->real^1->complex->complex) x w.
     p410a_gs B r0 th G /\ &0 <= th /\ th < &1 /\
     x IN interval[vec 0,lift B] /\ w IN p51_odom r0
     ==> summable (from 0) (\n. lift(norm(G n x w))) /\
         ((\n. G n x w) sums p410a_gsum G x w) (from 0)`,
  REWRITE_TAC[p410a_gs] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r0:real`; `w:complex`] NS_T46P410A_ODOM_IN_CDOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `summable (from 0) (lift o (\n. A * th pow n))` ASSUME_TAC THENL
   [REWRITE_TAC[summable] THEN EXISTS_TAC `lift(A / (&1 - th))` THEN
    MATCH_MP_TAC NS_T46P410A_GEOM_SUMS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUMMABLE_COMPARISON THEN EXISTS_TAC `\n. A * th pow n` THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[NORM_LIFT; REAL_ABS_NORM];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_gsum; SUMS_INFSUM] THEN
  MATCH_MP_TAC SUMMABLE_COMPARISON THEN EXISTS_TAC `\n. A * th pow n` THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN ASM_SIMP_TAC[]);;

let NS_T46P410A_GS_UNIF = prove
 (`!B r0 th (G:num->real^1->complex->complex) s.
     p410a_gs B r0 th G /\ &0 <= th /\ th < &1 /\ &0 < s /\ s < r0
     ==> !e. &0 < e
             ==> ?N. !n x w. N <= n /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                             ==> norm(vsum(0..n) (\m. G m x w) - p410a_gsum G x w) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [p410a_gs]) THEN
  DISCH_THEN(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\(p:real^1#complex) n. (G:num->real^1->complex->complex) n (FST p) (SND p)`;
                 `\n. A * th pow n`;
                 `\p:real^1#complex. FST p IN interval[vec 0,lift B] /\ SND p IN p51_cdom s`;
                 `from 0`] SERIES_COMPARISON_UNIFORM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `lift(A / (&1 - th))` THEN MATCH_MP_TAC NS_T46P410A_GEOM_SUMS THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `0` THEN REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FROM_0; INTER_UNIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:real^1#complex->complex`) THEN
  SUBGOAL_THEN `!x w. x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                      ==> p410a_gsum (G:num->real^1->complex->complex) x w = l(x,w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:complex) IN p51_odom r0` ASSUME_TAC THENL
     [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`B:real`; `r0:real`; `th:real`; `G:num->real^1->complex->complex`;
                  `x:real^1`; `w:complex`] NS_T46P410A_GS_ABS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[sums; FROM_0; INTER_UNIV] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC `\n. vsum(0..n) (\m. (G:num->real^1->complex->complex) m x w)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; LIM_SEQUENTIALLY] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `(x:real^1,w:complex)`]) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `(x:real^1,w:complex)`]) THEN
  ASM_SIMP_TAC[FST; SND; dist]);;

let NS_T46P410A_GS_FCONT = prove
 (`!B r0 th (G:num->real^1->complex->complex).
     &0 < B /\ &0 < r0 /\ p410a_gs B r0 th G /\ &0 <= th /\ th < &1
     ==> p51_fcont B (p51_odom r0) (p410a_gsum G)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_LIMIT_FCONT_U THEN
  EXISTS_TAC `G:num->real^1->complex->complex` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[p410a_gs]; ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_GS_UNIF THEN
  ASM_MESON_TAC[]);;

(* Termwise z-derivative of a dominated series of families.                 *)
let NS_T46P410A_GS_FZ = prove
 (`!B r0 th (G:num->real^1->complex->complex).
     &0 < r0 /\ p410a_gs B r0 th G /\ &0 <= th /\ th < &1
     ==> !x z. x IN interval[vec 0,lift B] /\ z IN p51_odom r0
               ==> ((\n. p51_fZ (G n) x z) sums p51_fZ (p410a_gsum G) x z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`x:real^1`; `z:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (G:num->real^1->complex->complex) n x holomorphic_on p51_odom r0` ASSUME_TAC THENL
   [ASM_MESON_TAC[p410a_gs; p51_fcont]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. (G:num->real^1->complex->complex) n x`;
                 `\n w. complex_derivative ((G:num->real^1->complex->complex) n x) w`;
                 `p51_odom r0`; `from 0`] SERIES_AND_DERIVATIVE_COMPARISON_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `p51_odom r0` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`r0:real`; `w:complex`] NS_P55L51_ODOM_LOCAL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:real` o CONJUNCT2 o GEN_REWRITE_RULE I [p410a_gs]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`d:real`; `\n. A * th pow n`; `0`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `lift(A / (&1 - th))` THEN MATCH_MP_TAC NS_T46P410A_GEOM_SUMS THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`w:complex`; `d:real`] BALL_SUBSET_CBALL) THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` (ASSUME_TAC o BETA_RULE))) THEN
  SUBGOAL_THEN `!w. w IN p51_odom r0 ==> p410a_gsum (G:num->real^1->complex->complex) x w = g w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\n. (G:num->real^1->complex->complex) n x w`; `from 0`] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`B:real`; `r0:real`; `th:real`; `G:num->real^1->complex->complex`;
                    `x:real^1`; `w:complex`] NS_T46P410A_GS_ABS) THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fZ (p410a_gsum (G:num->real^1->complex->complex)) x z = g' z` SUBST1_TAC THENL
   [REWRITE_TAC[p51_fZ] THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC `g:complex->complex` THEN
    SUBGOAL_THEN `?d. &0 < d /\ ball(z:complex,d) SUBSET p51_odom r0` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_CONTAINS_BALL]; ALL_TAC] THEN
    EXISTS_TAC `d:real` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ball(z:complex,d) SUBSET p51_odom r0` THEN
    REWRITE_TAC[SUBSET; IN_BALL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[DIST_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[p51_fZ] THEN ASM_SIMP_TAC[]);;

(* Termwise radial averages of a dominated series of families.              *)
let NS_T46P410A_GS_FM = prove
 (`!B r0 th (G:num->real^1->complex->complex) j.
     p410a_gs B r0 th G /\ &0 <= th /\ th < &1
     ==> !x z. x IN interval[vec 0,lift B] /\ z IN p51_odom r0
               ==> ((\n. p51_fM j (G n) x z) sums p51_fM j (p410a_gsum G) x z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`r0:real`; `z:complex`] NS_T46P410A_ODOM_IN_CDOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:real` o CONJUNCT2 o GEN_REWRITE_RULE I [p410a_gs]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NS_T46P410A_SERIES_FM THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `p51_odom r0`; `A / (&1 - th)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[p410a_gs];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`B:real`; `r0:real`; `th:real`; `G:num->real^1->complex->complex`;
                  `x:real^1`; `z:complex`] NS_T46P410A_GS_ABS) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(0..N) (\n. A * th pow n)` THEN
    ASM_SIMP_TAC[NS_T46P410A_GEOM_PARTIAL] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[FINITE_NUMSEG]]);;

(* ------------------------------------------------------------------------- *)
(* Closure of dominated series.                                              *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_GS_ADD = prove
 (`!B r0 th (G:num->real^1->complex->complex) H.
     p410a_gs B r0 th G /\ p410a_gs B r0 th H
     ==> p410a_gs B r0 th (\n X z. G n X z + H n X z)`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FCONT_ADD THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `A2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A1 + A2:real` THEN ASM_SIMP_TAC[REAL_LE_ADD] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(NORM_ARITH `norm(a:complex) <= x /\ norm(b) <= y ==> norm(a + b) <= x + y`) THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410A_GS_CMUL = prove
 (`!B r0 th (c:complex->complex) cb (G:num->real^1->complex->complex).
     c holomorphic_on p51_odom r0 /\ (!w. w IN p51_odom r0 ==> norm(c w) <= cb) /\
     p410a_gs B r0 th G
     ==> p410a_gs B r0 th (\n X z. c z * G n X z)`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN ASM_SIMP_TAC[NS_P55L51_FCONT_CONST; ETA_AX];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `abs cb * A` THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom r0` MP_TAC THENL
   [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN REAL_ARITH_TAC);;

let NS_T46P410A_GS_SCAL = prove
 (`!B r0 th a (G:num->real^1->complex->complex).
     p410a_gs B r0 th G ==> p410a_gs B r0 th (\n X z. a * G n X z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN
  EXISTS_TAC `norm(a:complex)` THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; REAL_LE_REFL]);;

let NS_T46P410A_GS_FZG = prove
 (`!B r0 th (G:num->real^1->complex->complex).
     &0 < r0 /\ p410a_gs B r0 th G ==> p410a_gs B r0 th (\n. p51_fZ (G n))`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FCONT_Z THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(s + r0) / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A / ((s + r0) / &2 - s)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fZ] THEN
  REWRITE_TAC[REAL_ARITH `A / d * t = (A * t) / d`] THEN
  MATCH_MP_TAC NS_P55L51_CAUCHY_D1 THEN EXISTS_TAC `p51_odom r0` THEN
  REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
  SUBGOAL_THEN `cball(w:complex,(s + r0) / &2 - s) SUBSET p51_cdom((s + r0) / &2)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `(s + r0) / &2 - s`; `w:complex`] NS_P55L51_CBALL_CDOM) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_ARITH `s + (a - s) = a`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[p51_fcont];
    ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`(s + r0) / &2`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM SET_TAC[]];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]);;

let NS_T46P410A_GS_FMG = prove
 (`!B r0 th j (G:num->real^1->complex->complex).
     p410a_gs B r0 th G /\ &0 <= th ==> p410a_gs B r0 th (\n. p51_fM j (G n))`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FCONT_M THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom r0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r0`; `j:num`; `(G:num->real^1->complex->complex) n`;
                 `x:real^1`; `w:complex`; `A * th pow n`; `0`] NS_P55L51_FM_BOUND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[real_pow; REAL_MUL_RID]; ALL_TAC] THEN
  REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= a ==> x <= b ==> x <= a`) THEN
  REWRITE_TAC[real_div; REAL_MUL_LID] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE];
    MATCH_MP_TAC REAL_INV_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC]);;

let NS_T46P410A_GS_FXG = prove
 (`!B r0 th (G:num->real^1->complex->complex).
     &0 < B /\ p410a_gs B r0 th G ==> p410a_gs B r0 th (\n. p51_fX (G n))`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN MATCH_MP_TAC NS_P55L51_FC_XMUL THEN
    ASM_REWRITE_TAC[p51_fC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B * A` THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[p51_fX; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
  UNDISCH_TAC `x IN interval[vec 0,lift B]` THEN REWRITE_TAC[NS_T46P410A_IN_IB] THEN
  REAL_ARITH_TAC);;

let NS_T46P410A_GS_MONO = prove
 (`!B r0 th th' (G:num->real^1->complex->complex).
     p410a_gs B r0 th G /\ &0 <= th /\ th <= th' ==> p410a_gs B r0 th' G`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `A * th pow n` THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE2]);;

let NS_T46P410A_SUC_LE_POW2 = prove
 (`!n. &(n + 1) <= &2 pow n`,
  INDUCT_TAC THEN REWRITE_TAC[real_pow] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_LE_REFL] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_SUC] THEN
  MP_TAC(SPEC `n:num` REAL_POS) THEN
  UNDISCH_TAC `&(n + 1) <= &2 pow n` THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REAL_ARITH_TAC);;

(* Cauchy products: the ratio doubles.                                        *)
let NS_T46P410A_GS_PROD = prove
 (`!B r0 th (G:num->real^1->complex->complex) H.
     &0 < B /\ p410a_gs B r0 th G /\ p410a_gs B r0 th H /\ &0 <= th
     ==> p410a_gs B r0 (&2 * th) (\n X z. vsum(0..n) (\i. G i X z * H (n - i) X z))`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN MATCH_MP_TAC NS_P55L51_FC_VSUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_P55L51_FC_MUL THEN ASM_REWRITE_TAC[p51_fC; ETA_AX];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `A2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A2 * A1:real` THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum(0..n) (\i. (A2 * A1) * th pow n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    SUBGOAL_THEN `(A2 * A1) * th pow n = (A1 * th pow i) * (A2 * th pow (n - i))` SUBST1_TAC THENL
     [SUBGOAL_THEN `th pow n = th pow i * th pow (n - i)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_CONST_NUMSEG; SUB_0; REAL_POW_MUL] THEN
  REWRITE_TAC[REAL_ARITH `n1 * (a * t) <= a * (b * t) <=> &0 <= (b - n1) * (a * t)`] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [MP_TAC(SPEC `n:num` NS_T46P410A_SUC_LE_POW2) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE]]);;

(* Pointwise: the product of two dominated sums is the sum of the Cauchy    *)
(* product series.                                                           *)
let NS_T46P410A_GS_CAUCHY = prove
 (`!B r0 th (G:num->real^1->complex->complex) H x w.
     p410a_gs B r0 th G /\ p410a_gs B r0 th H /\ &0 <= th /\ th < &1 /\
     x IN interval[vec 0,lift B] /\ w IN p51_odom r0
     ==> ((\n. vsum(0..n) (\i. G i x w * H (n - i) x w)) sums
          (p410a_gsum G x w * p410a_gsum H x w)) (from 0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_COMPLEX_MUL THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `th:real`; `G:num->real^1->complex->complex`;
                `x:real^1`; `w:complex`] NS_T46P410A_GS_ABS) THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `th:real`; `H:num->real^1->complex->complex`;
                `x:real^1`; `w:complex`] NS_T46P410A_GS_ABS) THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410A_GS_EQ = prove
 (`!B r0 th (G:num->real^1->complex->complex) G'.
     p410a_gs B r0 th G /\
     (!n x z. x IN interval[vec 0,lift B] /\ z IN p51_odom r0 ==> G n x z = G' n x z)
     ==> p410a_gs B r0 th G'`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FCONT_EQ THEN EXISTS_TAC `(G:num->real^1->complex->complex) n` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom r0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(G':num->real^1->complex->complex) n x w = G n x w` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ASM_SIMP_TAC[]]);;

let NS_T46P410A_FZ_SCAL = prove
 (`!(Fm:real^1->complex->complex) c X z O.
     open O /\ Fm X holomorphic_on O /\ z IN O
     ==> p51_fZ (\X z. c * Fm X z) X z = c * p51_fZ Fm X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fZ] THEN
  MATCH_MP_TAC COMPLEX_DERIVATIVE_LMUL THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[ETA_AX]);;

let NS_T46P410A_SUMS_SHIFT1 = prove
 (`!(a:num->complex) L.
     (a sums L) (from 0)
     ==> ((\n. if n = 0 then Cx(&0) else a(n - 1)) sums L) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. if n = 0 then Cx(&0) else (a:num->complex)(n - 1)`; `L:complex`; `1`; `0`]
                SUMS_OFFSET_REV) THEN
  REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING; COMPLEX_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`1`; `\n. if n = 0 then Cx(&0) else (a:num->complex)(n - 1)`; `L:complex`;
                 `0`] SUMS_REINDEX) THEN
  REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `~(n + 1 = 0) /\ (n + 1) - 1 = n`; ETA_AX] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The eps-series of the orders.                                             *)
(* ------------------------------------------------------------------------- *)

let p410a_ser = new_definition
 `p410a_ser eps (W:num->num->real^1->complex->complex) i =
    \n X z. Cx(eps pow n) * W n i X z`;;

let p410a_serz = new_definition
 `p410a_serz eps (W:num->num->real^1->complex->complex) i =
    \n X z. Cx(eps pow n) * p51_fZ (W n i) X z`;;

let p410a_serbu = new_definition
 `p410a_serbu (kc:num->complex->complex) eps (W:num->num->real^1->complex->complex) =
    \n X z. Cx(eps pow n) * p410a_Bu kc (W n 2) X z`;;

let NS_T46P410A_ORD_GS_ARITH = prove
 (`!M K B rho s eps x n k.
     &0 <= M /\ &0 <= K /\ &1 <= B /\ &0 < rho /\ &0 < s /\ s < rho / &2 /\ &0 < eps /\
     &0 <= x /\ x <= B /\ k <= n + 1
     ==> eps pow n * (p410a_maj M K n * x pow k / (rho - s) pow n) <=
         (M * B) * (&2 * eps * K * B / rho) pow n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_maj] THEN
  SUBGOAL_THEN `&0 < rho - s /\ rho / &2 <= rho - s` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x pow k <= B pow (n + 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B pow k` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv((rho - s) pow n) <= (&2 / rho) pow n` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_INV] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      SUBGOAL_THEN `&2 / rho = inv(rho / &2)` SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&(n + 1) pow 2) <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(M * B) * (&2 * eps * K * B / rho) pow n =
                (M * (eps * K) pow n) * &1 * B pow (n + 1) * (&2 / rho) pow n` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; REAL_POW_MUL; real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `eps pow n * ((M * K pow n / &(n + 1) pow 2) * x pow k / (rho - s) pow n) =
                (M * (eps * K) pow n) * inv(&(n + 1) pow 2) * x pow k * inv((rho - s) pow n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE]]);;

(* The eps-series of the orders are dominated, ratio 2 eps K B / rho.       *)
let NS_T46P410A_ORD_GS = prove
 (`!(W:num->num->real^1->complex->complex) rho B M K eps.
     &1 <= B /\ &0 < rho /\ &0 < eps /\ &0 <= M /\ &0 <= K /\
     (!m i. p51_fam B (p51_odom rho) (W m i)) /\
     (!k. p410a_wball rho B k (p410a_maj M K k) W)
     ==> !i. i <= 3 ==> p410a_gs B (rho / &2) (&2 * eps * K * B / rho) (p410a_ser eps W i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[p410a_gs; p410a_ser] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FCONT_MONO THEN EXISTS_TAC `p51_odom rho` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST];
        REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN EXISTS_TAC `M * B:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^1`; `w:complex`] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_POW] THEN
  SUBGOAL_THEN `abs eps = eps` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl)) THEN
  REWRITE_TAC[p410a_wball; p410a_wb] THEN
  SUBGOAL_THEN `s < rho` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= drop x /\ drop x <= B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46P410A_IN_IB]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?k. k <= n + 1 /\
                    norm((W:num->num->real^1->complex->complex) n i x w) <=
                    p410a_maj M K n * drop x pow k / (rho - s) pow n`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `n:num`; EXISTS_TAC `n:num`; EXISTS_TAC `n + 1`; EXISTS_TAC `n + 1`] THEN
    REWRITE_TAC[LE_REFL; ARITH_RULE `n <= n + 1`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `eps pow n * (p410a_maj M K n * drop x pow k / (rho - s) pow n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    MATCH_MP_TAC NS_T46P410A_ORD_GS_ARITH THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The eps-series of the sources, pointwise: eps^n S1_n = eps T1_(n-1).      *)
(* ------------------------------------------------------------------------- *)

let p410a_c1 = new_definition
 `p410a_c1 (kc:num->complex->complex) eps (W:num->num->real^1->complex->complex) p X z =
    vsum(0..p) (\i. kc 5 z * p410a_serbu kc eps W i X z *
                     (p410a_ser eps W 0 (p - i) X z + p410a_ser eps W 1 (p - i) X z) +
                     kc 6 z * p410a_ser eps W 2 i X z * p410a_ser eps W 0 (p - i) X z +
                     kc 7 z * p410a_ser eps W 2 i X z * p410a_serz eps W 0 (p - i) X z)`;;

let p410a_t1 = new_definition
 `p410a_t1 (kc:num->complex->complex) eps (W:num->num->real^1->complex->complex) m X z =
    kc 1 z * p410a_ser eps W 0 m X z + kc 2 z * p410a_ser eps W 1 m X z +
    kc 3 z * p410a_serz eps W 0 m X z +
    kc 4 z * vsum(0..m) (\i. p410a_ser eps W 2 i X z * p410a_ser eps W 0 (m - i) X z) +
    (if m = 0 then Cx(&0) else Cx eps * p410a_c1 kc eps W (m - 1) X z)`;;

let NS_T46P410A_POW_SPLIT = prove
 (`!eps m i. i <= m ==> Cx(eps pow m) = Cx(eps pow i) * Cx(eps pow (m - i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CX_MUL; GSYM REAL_POW_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let NS_T46P410A_SER_S1 = prove
 (`!(kc:num->complex->complex) eps (W:num->num->real^1->complex->complex) n X z.
     Cx(eps pow n) * p410a_S1 kc W n X z =
     (if n = 0 then Cx(&0) else Cx eps * p410a_t1 kc eps W (n - 1) X z)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[p410a_S1; COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN `n = (n - 1) + 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `~((m + 1) = 0) /\ (m + 1) - 1 = m /\ (m + 1 = 1 <=> m = 0) /\
                          (m + 1) - 2 = m - 1`] THEN
  ABBREV_TAC `m = n - 1` THEN
  REWRITE_TAC[p410a_t1; p410a_c1; p410a_ser; p410a_serz; p410a_serbu] THEN
  SUBGOAL_THEN `Cx(eps pow (m + 1)) = Cx eps * Cx(eps pow m)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; REAL_POW_ADD; REAL_POW_1] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(eps pow m) * vsum(0..m) (\i. (kc:num->complex->complex) 4 (z:complex) * (W:num->num->real^1->complex->complex) i 2 (X:real^1) z * W (m - i) 0 X z) =
    kc 4 z * vsum(0..m) (\i. (Cx(eps pow i) * W i 2 X z) * (Cx(eps pow (m - i)) * W (m - i) 0 X z))`
  ASSUME_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`eps:real`; `m:num`; `i:num`] NS_T46P410A_POW_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(m = 0)
    ==> Cx(eps pow m) *
        vsum(0..m-1) (\i. (kc:num->complex->complex) 5 (z:complex) * p410a_Bu kc ((W:num->num->real^1->complex->complex) i 2) (X:real^1) z * (W (m - 1 - i) 0 X z + W (m - 1 - i) 1 X z) +
                          kc 6 z * W i 2 X z * W (m - 1 - i) 0 X z +
                          kc 7 z * W i 2 X z * p51_fZ (W (m - 1 - i) 0) X z) =
        Cx eps *
        vsum(0..m-1) (\i. kc 5 z * (Cx(eps pow i) * p410a_Bu kc (W i 2) X z) *
                             (Cx(eps pow (m - 1 - i)) * W (m - 1 - i) 0 X z +
                              Cx(eps pow (m - 1 - i)) * W (m - 1 - i) 1 X z) +
                          kc 6 z * (Cx(eps pow i) * W i 2 X z) *
                             (Cx(eps pow (m - 1 - i)) * W (m - 1 - i) 0 X z) +
                          kc 7 z * (Cx(eps pow i) * W i 2 X z) *
                             (Cx(eps pow (m - 1 - i)) * p51_fZ (W (m - 1 - i) 0) X z))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `Cx(eps pow m) = Cx eps * Cx(eps pow (m - 1))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`eps:real`; `m - 1`; `i:num`] NS_T46P410A_POW_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL; real_pow; COMPLEX_MUL_RID] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `Cx(eps pow m) * vsum(0..m) (\i. (kc:num->complex->complex) 4 (z:complex) * (W:num->num->real^1->complex->complex) i 2 (X:real^1) z * W (m - i) 0 X z) =
               kc 4 z * vsum(0..m) (\i. (Cx(eps pow i) * W i 2 X z) *
                                        (Cx(eps pow (m - i)) * W (m - i) 0 X z))` THEN
  CONV_TAC COMPLEX_RING);;

let NS_T46P410A_GS_SHIFT = prove
 (`!B r0 th (G:num->real^1->complex->complex).
     &0 < th /\ p410a_gs B r0 th G
     ==> p410a_gs B r0 th (\n X z. if n = 0 then Cx(&0) else G (n - 1) X z)`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THENL
   [ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A / th` THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_0] THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POW_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A * th pow (n - 1)` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `th pow n = th * th pow (n - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < th` THEN CONV_TAC REAL_FIELD);;

(* Hypotheses on the coefficients, packaged.                                 *)
let p410a_hyp = new_definition
 `p410a_hyp (kc:num->complex->complex) q rho B cb <=>
    &1 <= B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\
    (!j. kc j holomorphic_on p51_odom rho) /\
    (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
    q holomorphic_on p51_odom rho /\ (!w. w IN p51_odom rho ==> norm(q w) <= &1)`;;

let NS_T46P410A_HYP_HALF = prove
 (`!(kc:num->complex->complex) q rho B cb.
     p410a_hyp kc q rho B cb
     ==> &0 < B /\ &0 < rho / &2 /\
         (!j. kc j holomorphic_on p51_odom (rho / &2)) /\
         (!j w. w IN p51_odom (rho / &2) ==> norm(kc j w) <= cb) /\
         q holomorphic_on p51_odom (rho / &2) /\
         (!w. w IN p51_odom (rho / &2) ==> norm(q w) <= &1) /\
         p51_odom (rho / &2) SUBSET p51_odom rho /\ open(p51_odom (rho / &2))`,
  REWRITE_TAC[p410a_hyp] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_odom (rho / &2) SUBSET p51_odom rho` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET];
    ASM SET_TAC[];
    ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET];
    ASM SET_TAC[]]);;

(* z-derivative of the scaled order families.                               *)
let NS_T46P410A_SER_FZ = prove
 (`!(W:num->num->real^1->complex->complex) rho B eps i n X z.
     &0 < rho /\ (!m i. p51_fam B (p51_odom rho) (W m i)) /\
     X IN interval[vec 0,lift B] /\ z IN p51_odom rho
     ==> p51_fZ (p410a_ser eps W i n) X z = p410a_serz eps W i n X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_ser; p410a_serz] THEN
  MATCH_MP_TAC NS_T46P410A_FZ_SCAL THEN EXISTS_TAC `p51_odom rho` THEN
  ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN ASM_MESON_TAC[NS_T46P410A_FAM_HOLO]);;

let NS_T46P410A_SER_FM0 = prove
 (`!(W:num->num->real^1->complex->complex) rho B eps i n X z.
     (!m i. p51_fam B (p51_odom rho) (W m i)) /\
     X IN interval[vec 0,lift B] /\ z IN p51_odom rho
     ==> p51_fM 0 (p410a_ser eps W i n) X z = Cx(eps pow n) * p51_fM 0 (W n i) X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_ser] THEN
  MATCH_MP_TAC NS_P55L51_FM_CMUL THEN MAP_EVERY EXISTS_TAC [`B:real`; `p51_odom rho`] THEN
  ASM_MESON_TAC[NS_P55L51_FAM_FCONT]);;

let NS_T46P410A_SER_BU = prove
 (`!(kc:num->complex->complex) (W:num->num->real^1->complex->complex) rho B eps n X z.
     &0 < B /\ &0 < rho /\ (!m i. p51_fam B (p51_odom rho) (W m i)) /\
     X IN interval[vec 0,lift B] /\ z IN p51_odom rho
     ==> p410a_serbu kc eps W n X z =
         kc 8 z * p51_fM 0 (p410a_ser eps W 2 n) X z +
         kc 9 z * p51_fZ (p51_fM 0 (p410a_ser eps W 2 n)) X z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom rho)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_fZ (p51_fM 0 (p410a_ser eps (W:num->num->real^1->complex->complex) 2 n)) X z =
                p51_fZ (\X z. Cx(eps pow n) * p51_fM 0 (W n 2) X z) X z` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FZ_CONG THEN EXISTS_TAC `p51_odom rho` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_T46P410A_SER_FM0 THEN MAP_EVERY EXISTS_TAC [`rho:real`; `B:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fZ (\X z. Cx(eps pow n) * p51_fM 0 ((W:num->num->real^1->complex->complex) n 2) X z) X z =
                Cx(eps pow n) * p51_fZ (p51_fM 0 (W n 2)) X z` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_FZ_SCAL THEN EXISTS_TAC `p51_odom rho` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom rho`;
                   `p51_fM 0 ((W:num->num->real^1->complex->complex) n 2)`] NS_T46P410A_FAM_HOLO) THEN
    ASM_SIMP_TAC[NS_T46P410A_FAM_FM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:num->num->real^1->complex->complex`; `rho:real`; `B:real`; `eps:real`;
                 `2`; `n:num`; `X:real^1`; `z:complex`] NS_T46P410A_SER_FM0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[p410a_serbu; p410a_Bu] THEN
  CONV_TAC COMPLEX_RING);;

(* The basic dominated series of the orders.                                 *)
let NS_T46P410A_SER_GS = prove
 (`!(kc:num->complex->complex) q rho B cb M K eps th.
     p410a_hyp kc q rho B cb /\ &0 <= M /\ &0 <= K /\ &0 < eps /\
     th = &2 * eps * K * B / rho /\
     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q))
     ==> (!i. i <= 3 ==> p410a_gs B (rho / &2) th (p410a_ser eps (p410a_ord kc q) i)) /\
         (!i. i <= 3 ==> p410a_gs B (rho / &2) th (p410a_serz eps (p410a_ord kc q) i)) /\
         p410a_gs B (rho / &2) th (p410a_serbu kc eps (p410a_ord kc q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `th = &2 * eps * K * B / rho` THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410A_HYP_HALF) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
  ABBREV_TAC `W = p410a_ord (kc:num->complex->complex) q` THEN
  SUBGOAL_THEN `!m i. p51_fam B (p51_odom rho) ((W:num->num->real^1->complex->complex) m i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_T46P410A_ORD_FAM THEN EXISTS_TAC `cb:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i <= 3 ==> p410a_gs B (rho / &2) (&2 * eps * K * B / rho)
                                 (p410a_ser eps (W:num->num->real^1->complex->complex) i)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_ORD_GS THEN EXISTS_TAC `M:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410A_GS_EQ THEN
    EXISTS_TAC `\n. p51_fZ (p410a_ser eps (W:num->num->real^1->complex->complex) i n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_GS_FZG THEN ASM_SIMP_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC NS_T46P410A_SER_FZ THEN
      EXISTS_TAC `rho:real` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_GS_EQ THEN
  EXISTS_TAC `\n X z. (kc:num->complex->complex) 8 z * p51_fM 0 (p410a_ser eps W 2 n) X z +
                      kc 9 z * p51_fZ (p51_fM 0 (p410a_ser eps W 2 n)) X z` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&0 <= &2 * eps * K * B / rho` ASSUME_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      TRY(MATCH_MP_TAC REAL_LE_DIV) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `p410a_gs B (rho / &2) (&2 * eps * K * B / rho)
                    (\n. p51_fM 0 (p410a_ser eps (W:num->num->real^1->complex->complex) 2 n))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_GS_FMG THEN ASM_SIMP_TAC[ARITH_RULE `2 <= 3`; ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[ETA_AX] THEN
    SUBGOAL_THEN `(\n. p51_fZ (p51_fM 0 (p410a_ser eps (W:num->num->real^1->complex->complex) 2 n))) =
                  (\n. p51_fZ ((\n. p51_fM 0 (p410a_ser eps W 2 n)) n))` SUBST1_TAC THENL
     [REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_FZG THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_T46P410A_SER_BU THEN EXISTS_TAC `rho:real` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

(* Pointwise sums of the basic series.                                       *)
let NS_T46P410A_SER_SUMS = prove
 (`!(kc:num->complex->complex) q rho B cb M K eps X z.
     p410a_hyp kc q rho B cb /\ &0 <= M /\ &0 <= K /\ &0 < eps /\
     &2 * eps * K * B / rho < &1 /\
     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q)) /\
     X IN interval[vec 0,lift B] /\ z IN p51_odom (rho / &2)
     ==> (!i. i <= 3
              ==> ((\n. p410a_ser eps (p410a_ord kc q) i n X z) sums
                   p410a_gsum (p410a_ser eps (p410a_ord kc q) i) X z) (from 0) /\
                  ((\n. p410a_serz eps (p410a_ord kc q) i n X z) sums
                   p51_fZ (p410a_gsum (p410a_ser eps (p410a_ord kc q) i)) X z) (from 0)) /\
         ((\n. p410a_serbu kc eps (p410a_ord kc q) n X z) sums
          p410a_Bu kc (p410a_gsum (p410a_ser eps (p410a_ord kc q) 2)) X z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                `cb:real`; `M:real`; `K:real`; `eps:real`; `&2 * eps * K * B / rho`]
               NS_T46P410A_SER_GS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410A_HYP_HALF) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
  ABBREV_TAC `W = p410a_ord (kc:num->complex->complex) q` THEN
  SUBGOAL_THEN `!m i. p51_fam B (p51_odom rho) ((W:num->num->real^1->complex->complex) m i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_T46P410A_ORD_FAM THEN EXISTS_TAC `cb:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `th = &2 * eps * K * B / rho` THEN
  SUBGOAL_THEN `&0 <= th` ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_DIV) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:complex) IN p51_odom rho` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`B:real`; `rho / &2`; `th:real`;
                    `p410a_ser eps (W:num->num->real^1->complex->complex) i`;
                    `X:real^1`; `z:complex`] NS_T46P410A_GS_ABS) THEN ASM_SIMP_TAC[];
      MP_TAC(SPECL [`B:real`; `rho / &2`; `th:real`;
                    `p410a_ser eps (W:num->num->real^1->complex->complex) i`]
                   NS_T46P410A_GS_FZ) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC NS_T46P410A_SER_FZ THEN
      MAP_EVERY EXISTS_TAC [`rho:real`; `B:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_gs B (rho / &2) th
                  (\n. p51_fM 0 (p410a_ser eps (W:num->num->real^1->complex->complex) 2 n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_GS_FMG THEN ASM_SIMP_TAC[ARITH_RULE `2 <= 3`; ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x w. x IN interval[vec 0,lift B] /\ w IN p51_odom (rho / &2)
          ==> p410a_gsum (\n. p51_fM 0 (p410a_ser eps (W:num->num->real^1->complex->complex) 2 n)) x w =
              p51_fM 0 (p410a_gsum (p410a_ser eps W 2)) x w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_gsum] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC(SPECL [`B:real`; `rho / &2`; `th:real`;
                  `p410a_ser eps (W:num->num->real^1->complex->complex) 2`; `0`]
                 NS_T46P410A_GS_FM) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= 3`; p410a_gsum];
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\n. (kc:num->complex->complex) 8 z * p51_fM 0 (p410a_ser eps W 2 n) X z +
                  kc 9 z * p51_fZ (p51_fM 0 (p410a_ser eps W 2 n)) X z` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_FROM] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_T46P410A_SER_BU THEN MAP_EVERY EXISTS_TAC [`rho:real`; `B:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_Bu] THEN MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THENL
   [MP_TAC(SPECL [`B:real`; `rho / &2`; `th:real`;
                  `p410a_ser eps (W:num->num->real^1->complex->complex) 2`; `0`]
                 NS_T46P410A_GS_FM) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= 3`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `rho / &2`; `th:real`;
                `\n. p51_fM 0 (p410a_ser eps (W:num->num->real^1->complex->complex) 2 n)`]
               NS_T46P410A_GS_FZ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_P55L51_FZ_CONG THEN EXISTS_TAC `p51_odom (rho / &2)` THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410A_GS_SUM_EQ = prove
 (`!B r0 th (G:num->real^1->complex->complex) x w L.
     p410a_gs B r0 th G /\ &0 <= th /\ th < &1 /\
     x IN interval[vec 0,lift B] /\ w IN p51_odom r0 /\
     ((\n. G n x w) sums L) (from 0)
     ==> p410a_gsum G x w = L`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\n. (G:num->real^1->complex->complex) n x w`; `from 0`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `th:real`; `G:num->real^1->complex->complex`;
                `x:real^1`; `w:complex`] NS_T46P410A_GS_ABS) THEN ASM_SIMP_TAC[]);;

(* The eps-series of the S1 sources.                                         *)
let p410a_ser1 = new_definition
 `p410a_ser1 (kc:num->complex->complex) eps (W:num->num->real^1->complex->complex) =
    \n X z. Cx(eps pow n) * p410a_S1 kc W n X z`;;

let NS_T46P410A_C1_SPLIT = prove
 (`!(kc:num->complex->complex) eps (W:num->num->real^1->complex->complex) p X z.
     p410a_c1 kc eps W p X z =
     kc 5 z * vsum(0..p) (\i. p410a_serbu kc eps W i X z *
                              (p410a_ser eps W 0 (p - i) X z + p410a_ser eps W 1 (p - i) X z)) +
     kc 6 z * vsum(0..p) (\i. p410a_ser eps W 2 i X z * p410a_ser eps W 0 (p - i) X z) +
     kc 7 z * vsum(0..p) (\i. p410a_ser eps W 2 i X z * p410a_serz eps W 0 (p - i) X z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410a_c1] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
  CONV_TAC COMPLEX_RING);;

let p410a_sv = new_definition
 `p410a_sv eps (W:num->num->real^1->complex->complex) i = p410a_gsum (p410a_ser eps W i)`;;

let p410a_R1 = new_definition
 `p410a_R1 (kc:num->complex->complex) eps (S:num->real^1->complex->complex) X z =
    kc 1 z * S 0 X z + kc 2 z * S 1 X z + kc 3 z * p51_fZ (S 0) X z +
    kc 4 z * S 2 X z * S 0 X z +
    Cx eps * (kc 5 z * p410a_Bu kc (S 2) X z * (S 0 X z + S 1 X z) +
              kc 6 z * S 2 X z * S 0 X z + kc 7 z * S 2 X z * p51_fZ (S 0) X z)`;;

(* The S1-series: dominated with ratio 4 eps K B / rho, summing to eps R1(S). *)
let NS_T46P410A_SER1 = prove
 (`!(kc:num->complex->complex) q rho B cb M K eps.
     p410a_hyp kc q rho B cb /\ &0 <= M /\ &1 <= K /\ &0 < eps /\
     &4 * eps * K * B / rho < &1 /\
     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q))
     ==> p410a_gs B (rho / &2) (&2 * (&2 * eps * K * B / rho)) (p410a_ser1 kc eps (p410a_ord kc q)) /\
         !X z. X IN interval[vec 0,lift B] /\ z IN p51_odom (rho / &2)
               ==> ((\n. p410a_ser1 kc eps (p410a_ord kc q) n X z) sums
                    Cx eps * p410a_R1 kc eps (p410a_sv eps (p410a_ord kc q)) X z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= eps * K * B / rho` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X z. X IN interval[vec 0,lift B] /\ z IN p51_odom (rho / &2)
          ==> (!i. i <= 3
                   ==> ((\n. p410a_ser eps (p410a_ord kc q) i n X z) sums
                        p410a_gsum (p410a_ser eps (p410a_ord kc q) i) X z) (from 0) /\
                       ((\n. p410a_serz eps (p410a_ord kc q) i n X z) sums
                        p51_fZ (p410a_gsum (p410a_ser eps (p410a_ord kc q) i)) X z) (from 0)) /\
              ((\n. p410a_serbu kc eps (p410a_ord kc q) n X z) sums
               p410a_Bu kc (p410a_gsum (p410a_ser eps (p410a_ord kc q) 2)) X z) (from 0)`
  (LABEL_TAC "SUMS") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                  `cb:real`; `M:real`; `K:real`; `eps:real`; `X:real^1`; `z:complex`]
                 NS_T46P410A_SER_SUMS) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&4 * eps * K * B / rho < &1` THEN UNDISCH_TAC `&0 <= eps * K * B / rho` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `th = &2 * eps * K * B / rho` THEN
  SUBGOAL_THEN `&0 <= th /\ th < &1 /\ &2 * th < &1 /\ &0 < th` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
    SUBGOAL_THEN `&0 < &2 * eps * K * B / rho` MP_TAC THENL
     [ALL_TAC; UNDISCH_TAC `&4 * eps * K * B / rho < &1` THEN REWRITE_TAC[real_div] THEN
      REAL_ARITH_TAC] THEN
    REWRITE_TAC[real_div] THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LT_INV) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                `cb:real`; `M:real`; `K:real`; `eps:real`; `th:real`] NS_T46P410A_SER_GS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410A_HYP_HALF) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
  ABBREV_TAC `W = p410a_ord (kc:num->complex->complex) q` THEN
  (* gs of the pieces at ratio 2 th *)
  SUBGOAL_THEN `!G. p410a_gs B (rho / &2) th (G:num->real^1->complex->complex)
                    ==> p410a_gs B (rho / &2) (&2 * th) G` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_GS_MONO THEN EXISTS_TAC `th:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_gs B (rho / &2) th
                  (\n X z. p410a_ser eps (W:num->num->real^1->complex->complex) 0 n X z +
                           p410a_ser eps W 1 n X z)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_GS_ADD THEN ASM_SIMP_TAC[ETA_AX; ARITH_RULE `0 <= 3 /\ 1 <= 3`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_gs B (rho / &2) (&2 * th)
                  (\m X z. p410a_t1 kc eps (W:num->num->real^1->complex->complex) m X z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410a_t1] THEN
    REPEAT(MATCH_MP_TAC NS_T46P410A_GS_ADD THEN CONJ_TAC) THENL
     [MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN
      ASM_SIMP_TAC[ETA_AX; ARITH_RULE `0 <= 3`];
      MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN
      ASM_SIMP_TAC[ETA_AX; ARITH_RULE `1 <= 3`];
      MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN
      ASM_SIMP_TAC[ETA_AX; ARITH_RULE `0 <= 3`];
      MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_T46P410A_GS_PROD THEN ASM_SIMP_TAC[ETA_AX; ARITH_RULE `0 <= 3 /\ 2 <= 3`];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_SHIFT THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_SCAL THEN REWRITE_TAC[NS_T46P410A_C1_SPLIT] THEN
    REPEAT(MATCH_MP_TAC NS_T46P410A_GS_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_T46P410A_GS_PROD THEN ASM_SIMP_TAC[ETA_AX; ARITH_RULE `0 <= 3 /\ 2 <= 3`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_GS_EQ THEN
    EXISTS_TAC `\n X z. if n = 0 then Cx(&0)
                        else Cx eps * p410a_t1 kc eps (W:num->num->real^1->complex->complex) (n - 1) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_GS_SHIFT THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410A_GS_SCAL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[p410a_ser1; NS_T46P410A_SER_S1]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
  USE_THEN "SUMS" (MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `p410a_ord (kc:num->complex->complex) q = W`] THEN STRIP_TAC THEN
  REWRITE_TAC[p410a_ser1; NS_T46P410A_SER_S1] THEN
  MATCH_MP_TAC NS_T46P410A_SUMS_SHIFT1 THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  REWRITE_TAC[p410a_t1; p410a_R1; p410a_sv] THEN
  REPEAT(MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC) THENL
   [MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[ARITH_RULE `0 <= 3`];
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[ARITH_RULE `1 <= 3`];
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[ARITH_RULE `0 <= 3`];
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    MATCH_MP_TAC NS_T46P410A_GS_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 3 /\ 2 <= 3`];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_SUMS_SHIFT1 THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  REWRITE_TAC[NS_T46P410A_C1_SPLIT] THEN
  REPEAT(MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC) THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THENL
   [SUBGOAL_THEN `p410a_Bu kc (p410a_gsum (p410a_ser eps (W:num->num->real^1->complex->complex) 2)) X z =
                  p410a_gsum (p410a_serbu kc eps W) X z /\
                  p410a_gsum (p410a_ser eps W 0) X z + p410a_gsum (p410a_ser eps W 1) X z =
                  p410a_gsum (\n X z. p410a_ser eps W 0 n X z + p410a_ser eps W 1 n X z) X z`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_T46P410A_GS_SUM_EQ THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC SERIES_ADD THEN ASM_SIMP_TAC[ARITH_RULE `0 <= 3 /\ 1 <= 3`];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`B:real`; `rho / &2`; `th:real`; `p410a_serbu kc eps (W:num->num->real^1->complex->complex)`;
       `\n X z. p410a_ser eps (W:num->num->real^1->complex->complex) 0 n X z + p410a_ser eps W 1 n X z`;
       `X:real^1`; `z:complex`] NS_T46P410A_GS_CAUCHY)) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_T46P410A_GS_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 3 /\ 2 <= 3`];
    SUBGOAL_THEN `p51_fZ (p410a_gsum (p410a_ser eps (W:num->num->real^1->complex->complex) 0)) X z =
                  p410a_gsum (p410a_serz eps W 0) X z` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_T46P410A_GS_SUM_EQ THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
      ASM_SIMP_TAC[ARITH_RULE `0 <= 3`];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 3 /\ 2 <= 3`]]);;

(* ------------------------------------------------------------------------- *)
(* Linearity of d_z and of the integrals over finite sums.                  *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_FZ_VSUM = prove
 (`!(H:num->real^1->complex->complex) m X z O.
     open O /\ z IN O /\ (!i. i <= m ==> H i X holomorphic_on O)
     ==> p51_fZ (\X z. vsum(0..m) (\i. H i X z)) X z = vsum(0..m) (\i. p51_fZ (H i) X z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fZ] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`\i:num. (H:num->real^1->complex->complex) i X`;
                                  `at (z:complex)`; `0..m`] HAS_COMPLEX_DERIVATIVE_VSUM)) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN EXISTS_TAC `O:complex->bool` THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410A_FAMI_VSUM = prove
 (`!B O (G:num->real^1->complex->complex) (c:num->complex) m X z.
     (!n. p51_fcont B O (G n)) /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_famI (\X z. vsum(0..m) (\i. c i * G i X z)) X z =
         vsum(0..m) (\i. c i * p51_famI (G i) X z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_famI; p51_fX] THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `0`;
                 `\n X z. (c:num->complex) n * (G:num->real^1->complex->complex) n X z`;
                 `m:num`; `X:real^1`; `z:complex`] NS_T46P410A_FM_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN BETA_TAC THEN MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN
    ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `0`; `(c:num->complex) i`;
                 `(G:num->real^1->complex->complex) i`; `X:real^1`; `z:complex`]
                NS_P55L51_FM_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The eps-series of the S2 sources.                                         *)
(* ------------------------------------------------------------------------- *)

let p410a_pm = new_definition
 `p410a_pm eps (W:num->num->real^1->complex->complex) m =
    \X z. vsum(0..m) (\i. p410a_ser eps W 0 i X z * p410a_ser eps W 0 (m - i) X z)`;;

let p410a_c2 = new_definition
 `p410a_c2 (kc:num->complex->complex) eps (W:num->num->real^1->complex->complex) p X z =
    vsum(0..p) (\i. kc 5 z * p410a_serbu kc eps W i X z * p410a_ser eps W 3 (p - i) X z +
                     kc 13 z * p410a_ser eps W 2 i X z * p410a_ser eps W 2 (p - i) X z +
                     kc 7 z * p410a_ser eps W 2 i X z * p410a_serz eps W 2 (p - i) X z)`;;

let p410a_t2 = new_definition
 `p410a_t2 (kc:num->complex->complex) (q:complex->complex) eps
           (W:num->num->real^1->complex->complex) m X z =
    kc 2 z * p410a_ser eps W 3 m X z + kc 10 z * p410a_ser eps W 2 m X z +
    kc 3 z * p410a_serz eps W 2 m X z +
    kc 7 z * p51_fZ (\X z. q z * p51_famI (p410a_pm eps W m) X z) X z +
    kc 11 z * q z * p51_famI (p410a_pm eps W m) X z +
    kc 12 z * q z * Cx(drop X) * p410a_pm eps W m X z +
    (if m = 0 then Cx(&0) else Cx eps * p410a_c2 kc eps W (m - 1) X z)`;;

(* The pressure part: eps^m times the sum of the pressure terms of S2.       *)
let NS_T46P410A_SER_PRESS = prove
 (`!(kc:num->complex->complex) q eps (W:num->num->real^1->complex->complex) B rho m X z.
     &0 < B /\ &0 < rho /\ (!m i. p51_fam B (p51_odom rho) (W m i)) /\
     q holomorphic_on p51_odom rho /\
     X IN interval[vec 0,lift B] /\ z IN p51_odom rho
     ==> Cx(eps pow m) *
         vsum(0..m) (\i. kc 7 z * p51_fZ (\X z. q z * p51_famI (\X z. W i 0 X z * W (m - i) 0 X z) X z) X z +
                         kc 11 z * q z * p51_famI (\X z. W i 0 X z * W (m - i) 0 X z) X z +
                         kc 12 z * q z * Cx(drop X) * W i 0 X z * W (m - i) 0 X z) =
         kc 7 z * p51_fZ (\X z. q z * p51_famI (p410a_pm eps W m) X z) X z +
         kc 11 z * q z * p51_famI (p410a_pm eps W m) X z +
         kc 12 z * q z * Cx(drop X) * p410a_pm eps W m X z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom rho)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  ABBREV_TAC `G = \i X z. (W:num->num->real^1->complex->complex) i 0 X z * W (m - i) 0 X z` THEN
  SUBGOAL_THEN `!i. p51_fam B (p51_odom rho) ((G:num->real^1->complex->complex) i)` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "G" THEN NS_T46P410A_FAM_TAC [] NO_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i. p51_fcont B (p51_odom rho) ((G:num->real^1->complex->complex) i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_P55L51_FAM_FCONT]; ALL_TAC] THEN
  SUBGOAL_THEN `p410a_pm eps (W:num->num->real^1->complex->complex) m =
                (\X z. vsum(0..m) (\i. Cx(eps pow m) * (G:num->real^1->complex->complex) i X z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410a_pm; p410a_ser; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN EXPAND_TAC "G" THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`eps:real`; `m:num`; `i:num`] NS_T46P410A_POW_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = \X z. vsum(0..m) (\i. Cx(eps pow m) * (G:num->real^1->complex->complex) i X z)` THEN
  SUBGOAL_THEN
   `!x w. x IN interval[vec 0,lift B] /\ w IN p51_odom rho
          ==> p51_famI (P:real^1->complex->complex) x w =
              vsum(0..m) (\i. Cx(eps pow m) * p51_famI ((G:num->real^1->complex->complex) i) x w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN
    MP_TAC(BETA_RULE(ISPECL [`B:real`; `p51_odom rho`; `G:num->real^1->complex->complex`;
                   `\i:num. Cx(eps pow m)`; `m:num`; `x:real^1`; `w:complex`]
                  NS_T46P410A_FAMI_VSUM)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_fZ (\X z. q z * p51_famI (P:real^1->complex->complex) X z) X z =
    vsum(0..m) (\i. Cx(eps pow m) * p51_fZ (\X z. q z * p51_famI ((G:num->real^1->complex->complex) i) X z) X z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fZ (\X z. vsum(0..m) (\i. Cx(eps pow m) *
                         (q z * p51_famI ((G:num->real^1->complex->complex) i) X z))) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FZ_CONG THEN EXISTS_TAC `p51_odom rho` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[] THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\i X z. Cx(eps pow m) * ((q:complex->complex) z *
                             p51_famI ((G:num->real^1->complex->complex) i) X z)`;
                   `m:num`; `X:real^1`; `z:complex`; `p51_odom rho`] NS_T46P410A_FZ_VSUM) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MP_TAC(ISPECL [`B:real`; `p51_odom rho`; `p51_famI ((G:num->real^1->complex->complex) i)`]
                    NS_T46P410A_FAM_HOLO) THEN
      ASM_SIMP_TAC[NS_T46P410A_FAM_FAMI; ETA_AX];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_T46P410A_FZ_SCAL THEN EXISTS_TAC `p51_odom rho` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom rho`; `p51_famI ((G:num->real^1->complex->complex) i)`]
                  NS_T46P410A_FAM_HOLO) THEN
    ASM_SIMP_TAC[NS_T46P410A_FAM_FAMI; ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "P" THEN
  SUBGOAL_THEN `!i. p51_famI (\X z. (W:num->num->real^1->complex->complex) i 0 X z * W (m - i) 0 X z) =
                    p51_famI ((G:num->real^1->complex->complex) i)` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
  EXPAND_TAC "G" THEN BETA_TAC THEN CONV_TAC COMPLEX_RING);;

let NS_T46P410A_SER_S2 = prove
 (`!(kc:num->complex->complex) q eps (W:num->num->real^1->complex->complex) B rho n X z.
     &0 < B /\ &0 < rho /\ (!m i. p51_fam B (p51_odom rho) (W m i)) /\
     q holomorphic_on p51_odom rho /\
     X IN interval[vec 0,lift B] /\ z IN p51_odom rho
     ==> Cx(eps pow n) * p410a_S2 kc q W n X z =
         (if n = 0 then kc 14 z else Cx eps * p410a_t2 kc q eps W (n - 1) X z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[p410a_S2; real_pow; COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN `n = (n - 1) + 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `~((m + 1) = 0) /\ (m + 1) - 1 = m /\ (m + 1 = 1 <=> m = 0) /\
                          (m + 1) - 2 = m - 1`] THEN
  ABBREV_TAC `m = n - 1` THEN
  MP_TAC(ISPECL [`kc:num->complex->complex`; `q:complex->complex`; `eps:real`;
                 `W:num->num->real^1->complex->complex`; `B:real`; `rho:real`; `m:num`;
                 `X:real^1`; `z:complex`] NS_T46P410A_SER_PRESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(m = 0)
    ==> Cx(eps pow m) *
        vsum(0..m-1) (\i. (kc:num->complex->complex) 5 (z:complex) *
                          p410a_Bu kc ((W:num->num->real^1->complex->complex) i 2) (X:real^1) z *
                          W (m - 1 - i) 3 X z +
                          kc 13 z * W i 2 X z * W (m - 1 - i) 2 X z +
                          kc 7 z * W i 2 X z * p51_fZ (W (m - 1 - i) 2) X z) =
        Cx eps * p410a_c2 kc eps W (m - 1) X z`
  ASSUME_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[p410a_c2; p410a_ser; p410a_serz; p410a_serbu] THEN
    SUBGOAL_THEN `Cx(eps pow m) = Cx eps * Cx(eps pow (m - 1))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`eps:real`; `m - 1`; `i:num`] NS_T46P410A_POW_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[p410a_t2; p410a_ser; p410a_serz] THEN
  SUBGOAL_THEN `Cx(eps pow (m + 1)) = Cx eps * Cx(eps pow m)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; REAL_POW_ADD; REAL_POW_1] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `Cx(eps pow m) *
      vsum(0..m) (\i. (kc:num->complex->complex) 7 (z:complex) *
                      p51_fZ (\X z. q z * p51_famI (\X z. (W:num->num->real^1->complex->complex) i 0 X z *
                                                           W (m - i) 0 X z) X z) (X:real^1) z +
                      kc 11 z * q z * p51_famI (\X z. W i 0 X z * W (m - i) 0 X z) X z +
                      kc 12 z * q z * Cx(drop X) * W i 0 X z * W (m - i) 0 X z) =
      kc 7 z * p51_fZ (\X z. q z * p51_famI (p410a_pm eps W m) X z) X z +
      kc 11 z * q z * p51_famI (p410a_pm eps W m) X z +
      kc 12 z * q z * Cx(drop X) * p410a_pm eps W m X z` THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `PV = vsum(0..0) (\i. (kc:num->complex->complex) 7 (z:complex) *
                      p51_fZ (\X z. q z * p51_famI (\X z. (W:num->num->real^1->complex->complex) i 0 X z *
                                                           W (0 - i) 0 X z) X z) (X:real^1) z +
                      kc 11 z * q z * p51_famI (\X z. W i 0 X z * W (0 - i) 0 X z) X z +
                      kc 12 z * q z * Cx(drop X) * W i 0 X z * W (0 - i) 0 X z)` THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `Cx(eps pow m) *
    vsum(0..m) (\i. (kc:num->complex->complex) 7 (z:complex) *
                    p51_fZ (\X z. q z * p51_famI (\X z. (W:num->num->real^1->complex->complex) i 0 X z *
                                                         W (m - i) 0 X z) X z) (X:real^1) z +
                    kc 11 z * q z * p51_famI (\X z. W i 0 X z * W (m - i) 0 X z) X z +
                    kc 12 z * q z * Cx(drop X) * W i 0 X z * W (m - i) 0 X z) =
    kc 7 z * p51_fZ (\X z. q z * p51_famI (p410a_pm eps W m) X z) X z +
    kc 11 z * q z * p51_famI (p410a_pm eps W m) X z +
    kc 12 z * q z * Cx(drop X) * p410a_pm eps W m X z` THEN
  ABBREV_TAC `PV = vsum(0..m) (\i. (kc:num->complex->complex) 7 (z:complex) *
                    p51_fZ (\X z. q z * p51_famI (\X z. (W:num->num->real^1->complex->complex) i 0 X z *
                                                         W (m - i) 0 X z) X z) (X:real^1) z +
                    kc 11 z * q z * p51_famI (\X z. W i 0 X z * W (m - i) 0 X z) X z +
                    kc 12 z * q z * Cx(drop X) * W i 0 X z * W (m - i) 0 X z)` THEN
  ABBREV_TAC `QV = vsum(0..m-1) (\i. (kc:num->complex->complex) 5 (z:complex) *
                          p410a_Bu kc ((W:num->num->real^1->complex->complex) i 2) (X:real^1) z *
                          W (m - 1 - i) 3 X z +
                          kc 13 z * W i 2 X z * W (m - 1 - i) 2 X z +
                          kc 7 z * W i 2 X z * p51_fZ (W (m - 1 - i) 2) X z)` THEN
  CONV_TAC COMPLEX_RING);;

let NS_T46P410A_SUMS_DELTA0 = prove
 (`!a:complex. ((\n. if n = 0 then a else Cx(&0)) sums a) (from 0)`,
  GEN_TAC THEN REWRITE_TAC[sums; FROM_0; INTER_UNIV; COMPLEX_VEC_0] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA; IN_NUMSEG; LE_0; LIM_CONST]);;

let NS_T46P410A_GS_FAMIG = prove
 (`!B r0 th (G:num->real^1->complex->complex).
     &0 < B /\ p410a_gs B r0 th G /\ &0 <= th ==> p410a_gs B r0 th (\n. p51_famI (G n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_famI] THEN
  SUBGOAL_THEN `(\n. p51_fX (p51_fM 0 ((G:num->real^1->complex->complex) n))) =
                (\n. p51_fX ((\n. p51_fM 0 (G n)) n))` SUBST1_TAC THENL
   [REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_GS_FXG THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410A_GS_FMG THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_GS_DELTA0 = prove
 (`!B r0 th (c:complex->complex) cb.
     c holomorphic_on p51_odom r0 /\ (!w. w IN p51_odom r0 ==> norm(c w) <= cb) /\ &0 <= th
     ==> p410a_gs B r0 th (\n X z. if n = 0 then c z else Cx(&0))`,
  REWRITE_TAC[p410a_gs] THEN REPEAT STRIP_TAC THENL
   [ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX];
    ALL_TAC] THEN
  EXISTS_TAC `abs cb` THEN REWRITE_TAC[REAL_ABS_POS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[real_pow; REAL_MUL_RID; COMPLEX_NORM_0] THENL
   [SUBGOAL_THEN `(w:complex) IN p51_odom r0` MP_TAC THENL
     [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410A_C2_SPLIT = prove
 (`!(kc:num->complex->complex) eps (W:num->num->real^1->complex->complex) p X z.
     p410a_c2 kc eps W p X z =
     kc 5 z * vsum(0..p) (\i. p410a_serbu kc eps W i X z * p410a_ser eps W 3 (p - i) X z) +
     kc 13 z * vsum(0..p) (\i. p410a_ser eps W 2 i X z * p410a_ser eps W 2 (p - i) X z) +
     kc 7 z * vsum(0..p) (\i. p410a_ser eps W 2 i X z * p410a_serz eps W 2 (p - i) X z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410a_c2] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
  CONV_TAC COMPLEX_RING);;

let p410a_R2 = new_definition
 `p410a_R2 (kc:num->complex->complex) (q:complex->complex) eps
           (S:num->real^1->complex->complex) X z =
    kc 2 z * S 3 X z + kc 10 z * S 2 X z + kc 3 z * p51_fZ (S 2) X z +
    kc 7 z * p51_fZ (\X z. q z * p51_famI (\X z. S 0 X z * S 0 X z) X z) X z +
    kc 11 z * q z * p51_famI (\X z. S 0 X z * S 0 X z) X z +
    kc 12 z * q z * Cx(drop X) * S 0 X z * S 0 X z +
    Cx eps * (kc 5 z * p410a_Bu kc (S 2) X z * S 3 X z + kc 13 z * S 2 X z * S 2 X z +
              kc 7 z * S 2 X z * p51_fZ (S 2) X z)`;;

let p410a_ser2 = new_definition
 `p410a_ser2 (kc:num->complex->complex) (q:complex->complex) eps
             (W:num->num->real^1->complex->complex) =
    \n X z. Cx(eps pow n) * p410a_S2 kc q W n X z`;;

(* The S2-series: dominated with ratio 4 eps K B / rho, summing to          *)
(* kc 14 + eps R2(S).                                                         *)
let NS_T46P410A_SER2 = prove
 (`!(kc:num->complex->complex) q rho B cb M K eps.
     p410a_hyp kc q rho B cb /\ &0 <= M /\ &1 <= K /\ &0 < eps /\
     &4 * eps * K * B / rho < &1 /\
     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q))
     ==> p410a_gs B (rho / &2) (&2 * (&2 * eps * K * B / rho))
                  (p410a_ser2 kc q eps (p410a_ord kc q)) /\
         !X z. X IN interval[vec 0,lift B] /\ z IN p51_odom (rho / &2)
               ==> ((\n. p410a_ser2 kc q eps (p410a_ord kc q) n X z) sums
                    (kc 14 z + Cx eps * p410a_R2 kc q eps (p410a_sv eps (p410a_ord kc q)) X z))
                   (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= eps * K * B / rho` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X z. X IN interval[vec 0,lift B] /\ z IN p51_odom (rho / &2)
          ==> (!i. i <= 3
                   ==> ((\n. p410a_ser eps (p410a_ord kc q) i n X z) sums
                        p410a_gsum (p410a_ser eps (p410a_ord kc q) i) X z) (from 0) /\
                       ((\n. p410a_serz eps (p410a_ord kc q) i n X z) sums
                        p51_fZ (p410a_gsum (p410a_ser eps (p410a_ord kc q) i)) X z) (from 0)) /\
              ((\n. p410a_serbu kc eps (p410a_ord kc q) n X z) sums
               p410a_Bu kc (p410a_gsum (p410a_ser eps (p410a_ord kc q) 2)) X z) (from 0)`
  (LABEL_TAC "SUMS") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                  `cb:real`; `M:real`; `K:real`; `eps:real`; `X:real^1`; `z:complex`]
                 NS_T46P410A_SER_SUMS) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&4 * eps * K * B / rho < &1` THEN UNDISCH_TAC `&0 <= eps * K * B / rho` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `th = &2 * eps * K * B / rho` THEN
  SUBGOAL_THEN `&0 <= th /\ th < &1 /\ &2 * th < &1 /\ &0 < th` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
    SUBGOAL_THEN `&0 < &2 * eps * K * B / rho` MP_TAC THENL
     [ALL_TAC; UNDISCH_TAC `&4 * eps * K * B / rho < &1` THEN REWRITE_TAC[real_div] THEN
      REAL_ARITH_TAC] THEN
    REWRITE_TAC[real_div] THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LT_INV) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                `cb:real`; `M:real`; `K:real`; `eps:real`; `th:real`] NS_T46P410A_SER_GS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410A_HYP_HALF) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
  ABBREV_TAC `W = p410a_ord (kc:num->complex->complex) q` THEN
  SUBGOAL_THEN `!m i. p51_fam B (p51_odom rho) ((W:num->num->real^1->complex->complex) m i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_T46P410A_ORD_FAM THEN EXISTS_TAC `cb:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!G. p410a_gs B (rho / &2) th (G:num->real^1->complex->complex)
                    ==> p410a_gs B (rho / &2) (&2 * th) G` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_GS_MONO THEN EXISTS_TAC `th:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the Cauchy square of Phi and the pressure series *)
  SUBGOAL_THEN `p410a_gs B (rho / &2) (&2 * th) (p410a_pm eps (W:num->num->real^1->complex->complex))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `p410a_pm eps (W:num->num->real^1->complex->complex) =
                  (\m X z. vsum(0..m) (\i. p410a_ser eps W 0 i X z * p410a_ser eps W 0 (m - i) X z))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p410a_pm]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_PROD THEN ASM_SIMP_TAC[ETA_AX; ARITH_RULE `0 <= 3`];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_gs B (rho / &2) (&2 * th)
                  (\m X z. (q:complex->complex) z *
                           p51_famI (p410a_pm eps (W:num->num->real^1->complex->complex) m) X z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `&1` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(\n X z. p51_famI (p410a_pm eps (W:num->num->real^1->complex->complex) n) X z) =
                  (\n. p51_famI (p410a_pm eps W n))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_FAMIG THEN ASM_REWRITE_TAC[ETA_AX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_gs B (rho / &2) (&2 * th)
                  (\m X z. p410a_t2 kc q eps (W:num->num->real^1->complex->complex) m X z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410a_t2] THEN
    REPEAT(MATCH_MP_TAC NS_T46P410A_GS_ADD THEN CONJ_TAC) THENL
     [MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN
      ASM_SIMP_TAC[ETA_AX; ARITH_RULE `3 <= 3`];
      MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN
      ASM_SIMP_TAC[ETA_AX; ARITH_RULE `2 <= 3`];
      MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN
      ASM_SIMP_TAC[ETA_AX; ARITH_RULE `2 <= 3`];
      MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[ETA_AX] THEN
      SUBGOAL_THEN `(\n X z. p51_fZ (\X z. (q:complex->complex) z *
                       p51_famI (p410a_pm eps (W:num->num->real^1->complex->complex) n) X z) X z) =
                    (\n. p51_fZ ((\m X z. q z * p51_famI (p410a_pm eps W m) X z) n))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410A_GS_FZG THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `&1` THEN ASM_SIMP_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_T46P410A_GS_EQ THEN
      EXISTS_TAC `\n. p51_fX (p410a_pm eps (W:num->num->real^1->complex->complex) n)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_GS_FXG THEN ASM_REWRITE_TAC[ETA_AX];
        REWRITE_TAC[p51_fX]];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_SHIFT THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_SCAL THEN REWRITE_TAC[NS_T46P410A_C2_SPLIT] THEN
    REPEAT(MATCH_MP_TAC NS_T46P410A_GS_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_T46P410A_GS_PROD THEN ASM_SIMP_TAC[ETA_AX; ARITH_RULE `2 <= 3 /\ 3 <= 3`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n X z. X IN interval[vec 0,lift B] /\ z IN p51_odom (rho / &2)
            ==> p410a_ser2 kc q eps (W:num->num->real^1->complex->complex) n X z =
                (\n X z. if n = 0 then kc 14 z else Cx(&0)) n X z +
                (\n X z. if n = 0 then Cx(&0) else Cx eps * p410a_t2 kc q eps W (n - 1) X z) n X z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_ser2] THEN
    MP_TAC(ISPECL [`kc:num->complex->complex`; `q:complex->complex`; `eps:real`;
                   `W:num->num->real^1->complex->complex`; `B:real`; `rho:real`; `n:num`;
                   `X:real^1`; `z:complex`] NS_T46P410A_SER_S2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_GS_EQ THEN
    EXISTS_TAC `\n X z. (\n X z. if n = 0 then (kc:num->complex->complex) 14 z else Cx(&0)) n X z +
                        (\n X z. if n = 0 then Cx(&0)
                                 else Cx eps * p410a_t2 kc q eps (W:num->num->real^1->complex->complex) (n - 1) X z) n X z` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC NS_T46P410A_GS_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_GS_DELTA0 THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[ETA_AX] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46P410A_GS_SHIFT THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46P410A_GS_SCAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
  USE_THEN "SUMS" (MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `p410a_ord (kc:num->complex->complex) q = W`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\n. (\n X z. if n = 0 then (kc:num->complex->complex) 14 z else Cx(&0)) n X z +
                  (\n X z. if n = 0 then Cx(&0)
                           else Cx eps * p410a_t2 kc q eps (W:num->num->real^1->complex->complex) (n - 1) X z) n X z` THEN
  CONJ_TAC THENL [REWRITE_TAC[IN_FROM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC SERIES_ADD THEN REWRITE_TAC[NS_T46P410A_SUMS_DELTA0] THEN
  MATCH_MP_TAC NS_T46P410A_SUMS_SHIFT1 THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  SUBGOAL_THEN
   `!y w. y IN interval[vec 0,lift B] /\ w IN p51_odom (rho / &2)
          ==> p410a_gsum (p410a_pm eps (W:num->num->real^1->complex->complex)) y w =
              p410a_gsum (p410a_ser eps W 0) y w * p410a_gsum (p410a_ser eps W 0) y w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_GS_SUM_EQ THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `&2 * th`] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= th ==> &0 <= &2 * th`] THEN
    REWRITE_TAC[p410a_pm] THEN MATCH_MP_TAC NS_T46P410A_GS_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 3`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y w. y IN interval[vec 0,lift B] /\ w IN p51_odom (rho / &2)
          ==> ((\m. p51_famI (p410a_pm eps (W:num->num->real^1->complex->complex) m) y w) sums
               p51_famI (\X z. p410a_gsum (p410a_ser eps W 0) X z * p410a_gsum (p410a_ser eps W 0) X z) y w)
              (from 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p51_famI; p51_fX] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    SUBGOAL_THEN `p51_fM 0 (\X z. p410a_gsum (p410a_ser eps (W:num->num->real^1->complex->complex) 0) X z *
                                  p410a_gsum (p410a_ser eps W 0) X z) y w =
                  p51_fM 0 (p410a_gsum (p410a_pm eps W)) y w` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`B:real`; `rho / &2`; `&2 * th`;
                  `p410a_pm eps (W:num->num->real^1->complex->complex)`; `0`] NS_T46P410A_GS_FM) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`y:real^1`; `w:complex`]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_t2; p410a_R2; p410a_sv] THEN
  REPEAT(MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC) THENL
   [MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[ARITH_RULE `3 <= 3`];
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[ARITH_RULE `2 <= 3`];
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[ARITH_RULE `2 <= 3`];
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    MP_TAC(SPECL [`B:real`; `rho / &2`; `&2 * th`;
                  `\m X z. (q:complex->complex) z *
                           p51_famI (p410a_pm eps (W:num->num->real^1->complex->complex) m) X z`]
                 NS_T46P410A_GS_FZ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_P55L51_FZ_CONG THEN EXISTS_TAC `p51_odom (rho / &2)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_T46P410A_GS_SUM_EQ THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `&2 * th`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
    REPEAT(MATCH_MP_TAC SERIES_COMPLEX_LMUL) THEN REWRITE_TAC[p410a_pm] THEN
    MATCH_MP_TAC NS_T46P410A_GS_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 3`];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_SUMS_SHIFT1 THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  REWRITE_TAC[NS_T46P410A_C2_SPLIT] THEN
  REPEAT(MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC) THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THENL
   [SUBGOAL_THEN `p410a_Bu kc (p410a_gsum (p410a_ser eps (W:num->num->real^1->complex->complex) 2)) X z =
                  p410a_gsum (p410a_serbu kc eps W) X z` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_T46P410A_GS_SUM_EQ THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
    ASM_SIMP_TAC[ARITH_RULE `3 <= 3`];
    MATCH_MP_TAC NS_T46P410A_GS_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= 3`];
    SUBGOAL_THEN `p51_fZ (p410a_gsum (p410a_ser eps (W:num->num->real^1->complex->complex) 2)) X z =
                  p410a_gsum (p410a_serz eps W 2) X z` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_T46P410A_GS_SUM_EQ THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
      ASM_SIMP_TAC[ARITH_RULE `2 <= 3`];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_GS_CAUCHY THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `th:real`] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= 3`]]);;

(* ------------------------------------------------------------------------- *)
(* The integral equations of the summed solution.                            *)
(* ------------------------------------------------------------------------- *)

(* Termwise radial integrals of dominated series.                            *)
let NS_T46P410A_GS_INT = prove
 (`!B r0 th (G:num->real^1->complex->complex) j.
     &0 < B /\ p410a_gs B r0 th G /\ &0 <= th /\ th < &1
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
               ==> ((\n. p51_fX (p51_fM j (G n)) X z) sums
                    p51_fX (p51_fM j (p410a_gsum G)) X z) (from 0) /\
                   ((\n. p51_famI (p51_fM j (G n)) X z) sums
                    p51_famI (p51_fM j (p410a_gsum G)) X z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN
  STRIP_TAC THEN REWRITE_TAC[p51_famI; p51_fX] THEN CONJ_TAC THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THENL
   [MP_TAC(SPECL [`B:real`; `r0:real`; `th:real`; `G:num->real^1->complex->complex`; `j:num`]
                 NS_T46P410A_GS_FM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_gs B r0 th (\n. p51_fM j ((G:num->real^1->complex->complex) n))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_GS_FMG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `th:real`;
                `\n. p51_fM j ((G:num->real^1->complex->complex) n)`; `0`] NS_T46P410A_GS_FM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410A_GS_SUM_EQ THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `r0:real`; `th:real`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `th:real`; `G:num->real^1->complex->complex`; `j:num`]
               NS_T46P410A_GS_FM) THEN ASM_SIMP_TAC[]);;

(* Linearity of the radial integrals in the integrand.                        *)
let NS_T46P410A_FM_LIN = prove
 (`!B O j (F1:real^1->complex->complex) F2 a b X z.
     p51_fcont B O F1 /\ p51_fcont B O F2 /\ open O /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fM j (\X z. a * F1 X z + b * F2 X z) X z =
         a * p51_fM j F1 X z + b * p51_fM j F2 X z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `j:num`; `\X z. (a:complex) * (F1:real^1->complex->complex) X z`;
                 `\X z. (b:complex) * (F2:real^1->complex->complex) X z`; `X:real^1`; `z:complex`]
                NS_P55L51_FM_ADD) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN
    ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN BINOP_TAC THEN MATCH_MP_TAC NS_P55L51_FM_CMUL THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_FAMI_LIN = prove
 (`!B O j (F1:real^1->complex->complex) F2 a b X z.
     p51_fcont B O F1 /\ p51_fcont B O F2 /\ open O /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_famI (p51_fM j (\X z. a * F1 X z + b * F2 X z)) X z =
         a * p51_famI (p51_fM j F1) X z + b * p51_famI (p51_fM j F2) X z /\
         p51_fX (p51_fM j (\X z. a * F1 X z + b * F2 X z)) X z =
         a * p51_fX (p51_fM j F1) X z + b * p51_fX (p51_fM j F2) X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p51_famI; p51_fX] THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `j:num`; `F1:real^1->complex->complex`;
                   `F2:real^1->complex->complex`; `a:complex`; `b:complex`; `X:real^1`; `z:complex`]
                  NS_T46P410A_FM_LIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING] THEN
  SUBGOAL_THEN `p51_fM 0 (p51_fM j (\X z. a * (F1:real^1->complex->complex) X z + b * F2 X z)) X z =
                a * p51_fM 0 (p51_fM j F1) X z + b * p51_fM 0 (p51_fM j F2) X z`
  (fun th -> REWRITE_TAC[th] THEN CONV_TAC COMPLEX_RING) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `p51_fM 0 (\X z. a * p51_fM j (F1:real^1->complex->complex) X z +
                              b * p51_fM j (F2:real^1->complex->complex) X z) X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_FM_LIN THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410A_FM_LIN THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_M]]);;

let NS_T46P410A_FAMI_CONG = prove
 (`!B j (F1:real^1->complex->complex) F2 X z.
     X IN interval[vec 0,lift B] /\
     (!x. x IN interval[vec 0,lift B] ==> F1 x z = F2 x z)
     ==> p51_famI (p51_fM j F1) X z = p51_famI (p51_fM j F2) X z /\
         p51_fX (p51_fM j F1) X z = p51_fX (p51_fM j F2) X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_famI; p51_fX] THEN AP_TERM_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[]]);;

(* The four components of order n.                                          *)
let NS_T46P410A_ORD_COMP = prove
 (`!(kc:num->complex->complex) q n.
     p410a_ord kc q n 0 = p410a_R0 (kc 0) (p410a_H kc (p410a_ord kc q) n) /\
     p410a_ord kc q n 1 =
       p51_fX (p51_fM 1 (\X z. kc 0 z * p410a_ord kc q n 0 X z +
                               Cx(&1 / &2) * p410a_S1 kc (p410a_ord kc q) n X z)) /\
     p410a_ord kc q n 2 =
       p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) * p410a_S2 kc q (p410a_ord kc q) n X z)) /\
     p410a_ord kc q n 3 =
       p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) * p410a_S2 kc q (p410a_ord kc q) n X z))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `p410a_ord (kc:num->complex->complex) q n 0 =
                p410a_R0 (kc 0) (p410a_H kc (p410a_ord kc q) n)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [NS_T46P410A_ORD_EQ] THEN
    REWRITE_TAC[p410a_step];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [NS_T46P410A_ORD_EQ] THEN
  REWRITE_TAC[p410a_step; ARITH_RULE `~(1 = 0) /\ ~(2 = 0) /\ ~(2 = 1) /\ ~(3 = 0) /\
                                      ~(3 = 1) /\ ~(3 = 2)`]);;

(* The four components of order n, weighted by eps^n, as integrals.          *)
let NS_T46P410A_ORD_INT = prove
 (`!(kc:num->complex->complex) q rho B cb eps n X z.
     &0 < B /\ &0 < rho /\ &0 <= cb /\
     (!j. kc j holomorphic_on p51_odom rho) /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     q holomorphic_on p51_odom rho /\
     X IN interval[vec 0,lift B] /\ z IN p51_odom rho
     ==> Cx(eps pow n) * p410a_ord kc q n 0 X z =
         (if n = 0 then Cx(&1) else Cx(&0)) +
         p51_famI (p51_fM 1 (\X z. kc 0 z * p410a_ser eps (p410a_ord kc q) 0 n X z +
                                   Cx(&1 / &2) * p410a_ser1 kc eps (p410a_ord kc q) n X z)) X z /\
         Cx(eps pow n) * p410a_ord kc q n 1 X z =
         p51_fX (p51_fM 1 (\X z. kc 0 z * p410a_ser eps (p410a_ord kc q) 0 n X z +
                                 Cx(&1 / &2) * p410a_ser1 kc eps (p410a_ord kc q) n X z)) X z /\
         Cx(eps pow n) * p410a_ord kc q n 2 X z =
         p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) * p410a_ser2 kc q eps (p410a_ord kc q) n X z)) X z /\
         Cx(eps pow n) * p410a_ord kc q n 3 X z =
         p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) * p410a_ser2 kc q eps (p410a_ord kc q) n X z)) X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom rho)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!m i. p51_fam B (p51_odom rho) (p410a_ord (kc:num->complex->complex) q m i)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_ORD_FAM THEN EXISTS_TAC `cb:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_fcont B (p51_odom rho) (p410a_S1 kc (p410a_ord (kc:num->complex->complex) q) n) /\
    p51_fcont B (p51_odom rho) (p410a_S2 kc q (p410a_ord kc q) n) /\
    p51_fcont B (p51_odom rho) (p410a_H kc (p410a_ord kc q) n) /\
    p51_fcont B (p51_odom rho) (p410a_ord kc q n 0)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN ASM_REWRITE_TAC[] THEN
    FIRST [MATCH_MP_TAC NS_T46P410A_FAM_S1; MATCH_MP_TAC NS_T46P410A_FAM_S2;
           MATCH_MP_TAC NS_T46P410A_FAM_H] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(F1:real^1->complex->complex) j. p51_fcont B (p51_odom rho) F1
       ==> Cx(eps pow n) * p51_famI (p51_fM j F1) X z =
           p51_famI (p51_fM j (\X z. Cx(eps pow n) * F1 X z)) X z /\
           Cx(eps pow n) * p51_fX (p51_fM j F1) X z =
           p51_fX (p51_fM j (\X z. Cx(eps pow n) * F1 X z)) X z`
  (LABEL_TAC "SC") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom rho`; `j:num`; `F1:real^1->complex->complex`;
                   `F1:real^1->complex->complex`; `Cx(eps pow n)`; `Cx(&0)`; `X:real^1`; `z:complex`]
                  NS_T46P410A_FAMI_LIN) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_fcont B (p51_odom rho) (\X z. (kc:num->complex->complex) 0 z * p410a_ord kc q n 0 X z) /\
    p51_fcont B (p51_odom rho) (\X z. Cx(&1 / &2) * p410a_S1 kc (p410a_ord kc q) n X z) /\
    p51_fcont B (p51_odom rho) (\X z. Cx(&1 / &2) * p410a_S2 kc q (p410a_ord kc q) n X z) /\
    p51_fcont B (p51_odom rho) (\X z. kc 0 z * p410a_ord kc q n 0 X z +
                                      Cx(&1 / &2) * p410a_S1 kc (p410a_ord kc q) n X z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC NS_P55L51_FCONT_ADD ORELSE MATCH_MP_TAC NS_P55L51_FCONT_MUL) THEN
           CONJ_TAC) THEN
    TRY(MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN
        ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN NO_TAC) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_ser; p410a_ser1; p410a_ser2] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(SPEC_ALL NS_T46P410A_ORD_COMP))] THEN
    USE_THEN "SC" (MP_TAC o SPECL
      [`\X z. (kc:num->complex->complex) 0 z * p410a_ord kc q n 0 X z +
              Cx(&1 / &2) * p410a_S1 kc (p410a_ord kc q) n X z`; `1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC_ALL NS_T46P410A_ORD_COMP)))] THEN
    USE_THEN "SC" (MP_TAC o SPECL
      [`\X z. Cx(&1 / &2) * p410a_S2 kc q (p410a_ord (kc:num->complex->complex) q) n X z`; `0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC_ALL NS_T46P410A_ORD_COMP)))] THEN
    USE_THEN "SC" (MP_TAC o SPECL
      [`\X z. Cx(&1 / &2) * p410a_S2 kc q (p410a_ord (kc:num->complex->complex) q) n X z`; `0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING] THEN
  (* component 0: the resolvent equation *)
  MP_TAC(ISPECL [`B:real`; `rho:real`; `(kc:num->complex->complex) 0`;
                 `p410a_H kc (p410a_ord (kc:num->complex->complex) q) n`; `cb:real`]
                NS_T46P410A_R0_EQ2) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL NS_T46P410A_ORD_COMP))] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[p410a_T] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[p410a_H; real_pow; COMPLEX_MUL_LID] THEN
    REWRITE_TAC[p410a_S1] THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p410a_H; COMPLEX_ADD_LID] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
  USE_THEN "SC" (MP_TAC o SPECL
    [`\X z. Cx(&1 / &2) * p410a_S1 kc (p410a_ord (kc:num->complex->complex) q) n X z`; `1`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  USE_THEN "SC" (MP_TAC o SPECL
    [`\X z. (kc:num->complex->complex) 0 z * p410a_ord kc q n 0 X z`; `1`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom rho`; `1`;
                 `\X z. Cx(eps pow n) * Cx(&1 / &2) * p410a_S1 kc (p410a_ord (kc:num->complex->complex) q) n X z`;
                 `\X z. Cx(eps pow n) * (kc:num->complex->complex) 0 z * p410a_ord kc q n 0 X z`;
                 `Cx(&1)`; `Cx(&1)`; `X:real^1`; `z:complex`] NS_T46P410A_FAMI_LIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN
        ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN NO_TAC) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let p410a_inteq = new_definition
 `p410a_inteq (kc:num->complex->complex) (q:complex->complex) eps B r
              (S:num->real^1->complex->complex) <=>
    !X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r
          ==> S 0 X z =
              Cx(&1) + p51_famI (p51_fM 1 (\X z. kc 0 z * S 0 X z +
                                    Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps S X z))) X z /\
              S 1 X z =
              p51_fX (p51_fM 1 (\X z. kc 0 z * S 0 X z +
                                  Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps S X z))) X z /\
              S 2 X z =
              p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) *
                                    (kc 14 z + Cx eps * p410a_R2 kc q eps S X z))) X z /\
              S 3 X z =
              p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) *
                                  (kc 14 z + Cx eps * p410a_R2 kc q eps S X z))) X z`;;

(* The summed eps-series solves the integral equations of Prop B.2.          *)
let NS_T46P410A_SUM_INTEQ = prove
 (`!(kc:num->complex->complex) q rho B cb M K eps.
     p410a_hyp kc q rho B cb /\ &0 <= M /\ &1 <= K /\ &0 < eps /\
     &4 * eps * K * B / rho < &1 /\
     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q))
     ==> p410a_inteq kc q eps B (rho / &2) (p410a_sv eps (p410a_ord kc q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`; `cb:real`;
                `M:real`; `K:real`; `eps:real`] NS_T46P410A_SER1) THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`; `cb:real`;
                `M:real`; `K:real`; `eps:real`] NS_T46P410A_SER2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "S2SUM")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "S1SUM")) THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                `cb:real`; `M:real`; `K:real`; `eps:real`; `&2 * eps * K * B / rho`]
               NS_T46P410A_SER_GS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410A_HYP_HALF) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
  ABBREV_TAC `th = &2 * eps * K * B / rho` THEN
  SUBGOAL_THEN `&0 <= th /\ &2 * th < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN
    SUBGOAL_THEN `&0 <= eps * K * B / rho` MP_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&4 * eps * K * B / rho < &1` THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!G. p410a_gs B (rho / &2) th (G:num->real^1->complex->complex)
                    ==> p410a_gs B (rho / &2) (&2 * th) G` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_GS_MONO THEN EXISTS_TAC `th:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `W = p410a_ord (kc:num->complex->complex) q` THEN
  ABBREV_TAC `G1 = \n X z. (kc:num->complex->complex) 0 z * p410a_ser eps W 0 n X z +
                           Cx(&1 / &2) * p410a_ser1 kc eps (W:num->num->real^1->complex->complex) n X z` THEN
  ABBREV_TAC `G2 = \n X z. Cx(&1 / &2) * p410a_ser2 kc q eps (W:num->num->real^1->complex->complex) n X z` THEN
  SUBGOAL_THEN `p410a_gs B (rho / &2) (&2 * th) (G1:num->real^1->complex->complex) /\
                p410a_gs B (rho / &2) (&2 * th) (G2:num->real^1->complex->complex)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G1" THEN EXPAND_TAC "G2" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_GS_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_GS_CMUL THEN EXISTS_TAC `cb:real` THEN
        ASM_SIMP_TAC[ETA_AX; ARITH_RULE `0 <= 3`];
        MATCH_MP_TAC NS_T46P410A_GS_SCAL THEN ASM_REWRITE_TAC[ETA_AX]];
      MATCH_MP_TAC NS_T46P410A_GS_SCAL THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  REWRITE_TAC[p410a_inteq] THEN MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:complex) IN p51_odom rho` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN interval[vec 0,lift B]
        ==> p410a_gsum (G1:num->real^1->complex->complex) x z =
            kc 0 z * p410a_sv eps W 0 x z +
            Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps (p410a_sv eps W) x z) /\
            p410a_gsum (G2:num->real^1->complex->complex) x z =
            Cx(&1 / &2) * (kc 14 z + Cx eps * p410a_R2 kc q eps (p410a_sv eps W) x z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_T46P410A_GS_SUM_EQ THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `rho / &2`; `&2 * th`] THEN ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THENL
     [EXPAND_TAC "G1" THEN MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THENL
       [REWRITE_TAC[p410a_sv] THEN
        MP_TAC(SPECL [`B:real`; `rho / &2`; `th:real`;
                      `p410a_ser eps (W:num->num->real^1->complex->complex) 0`; `x:real^1`; `z:complex`]
                     NS_T46P410A_GS_ABS) THEN
        ASM_SIMP_TAC[ARITH_RULE `0 <= 3`] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
        USE_THEN "S1SUM" (MP_TAC o SPECL [`x:real^1`; `z:complex`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[ASSUME `p410a_ord (kc:num->complex->complex) q = W`]];
      EXPAND_TAC "G2" THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
      USE_THEN "S2SUM" (MP_TAC o SPECL [`x:real^1`; `z:complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `p410a_ord (kc:num->complex->complex) q = W`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. Cx(eps pow n) * (W:num->num->real^1->complex->complex) n 0 X z =
        (if n = 0 then Cx(&1) else Cx(&0)) + p51_famI (p51_fM 1 ((G1:num->real^1->complex->complex) n)) X z /\
        Cx(eps pow n) * W n 1 X z = p51_fX (p51_fM 1 (G1 n)) X z /\
        Cx(eps pow n) * W n 2 X z = p51_famI (p51_fM 0 ((G2:num->real^1->complex->complex) n)) X z /\
        Cx(eps pow n) * W n 3 X z = p51_fX (p51_fM 0 (G2 n)) X z`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "G1" THEN EXPAND_TAC "G2" THEN
    MP_TAC(ISPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                   `cb:real`; `eps:real`; `n:num`; `X:real^1`; `z:complex`] NS_T46P410A_ORD_INT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `p410a_ord (kc:num->complex->complex) q = W`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_famI (p51_fM 1 (\X z. kc 0 z * p410a_sv eps (W:num->num->real^1->complex->complex) 0 X z +
                               Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps (p410a_sv eps W) X z))) X z =
    p51_famI (p51_fM 1 (p410a_gsum (G1:num->real^1->complex->complex))) X z /\
    p51_fX (p51_fM 1 (\X z. kc 0 z * p410a_sv eps W 0 X z +
                             Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps (p410a_sv eps W) X z))) X z =
    p51_fX (p51_fM 1 (p410a_gsum G1)) X z`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_FAMI_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^1` o check (fun th -> can (find_term ((=) `G2:num->real^1->complex->complex`)) (concl th) && is_forall (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) * (kc 14 z + Cx eps * p410a_R2 kc q eps
                         (p410a_sv eps (W:num->num->real^1->complex->complex)) X z))) X z =
    p51_famI (p51_fM 0 (p410a_gsum (G2:num->real^1->complex->complex))) X z /\
    p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) * (kc 14 z + Cx eps * p410a_R2 kc q eps (p410a_sv eps W) X z))) X z =
    p51_fX (p51_fM 0 (p410a_gsum G2)) X z`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_FAMI_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^1` o check (fun th -> can (find_term ((=) `G2:num->real^1->complex->complex`)) (concl th) && is_forall (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= &2 * th` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `rho / &2`; `&2 * th`; `G1:num->real^1->complex->complex`; `1`]
               NS_T46P410A_GS_INT) THEN
  MP_TAC(SPECL [`B:real`; `rho / &2`; `&2 * th`; `G2:num->real^1->complex->complex`; `0`]
               NS_T46P410A_GS_INT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= 3 ==> ((\n. p410a_ser eps (W:num->num->real^1->complex->complex) i n X z) sums
                               p410a_sv eps W i X z) (from 0)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_sv] THEN
    MP_TAC(SPECL [`B:real`; `rho / &2`; `th:real`;
                  `p410a_ser eps (W:num->num->real^1->complex->complex) i`; `X:real^1`; `z:complex`]
                 NS_T46P410A_GS_ABS) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THENL
   [EXISTS_TAC `\n. p410a_ser eps (W:num->num->real^1->complex->complex) 0 n X z`;
    EXISTS_TAC `\n. p410a_ser eps (W:num->num->real^1->complex->complex) 1 n X z`;
    EXISTS_TAC `\n. p410a_ser eps (W:num->num->real^1->complex->complex) 2 n X z`;
    EXISTS_TAC `\n. p410a_ser eps (W:num->num->real^1->complex->complex) 3 n X z`] THEN
  EXISTS_TAC `from 0` THEN ASM_SIMP_TAC[ARITH_RULE `0 <= 3 /\ 1 <= 3 /\ 2 <= 3 /\ 3 <= 3`] THEN
  MATCH_MP_TAC SUMS_EQ THEN REWRITE_TAC[IN_FROM; p410a_ser] THENL
   [EXISTS_TAC `\n. (if n = 0 then Cx(&1) else Cx(&0)) +
                    p51_famI (p51_fM 1 ((G1:num->real^1->complex->complex) n)) X z` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC[NS_T46P410A_SUMS_DELTA0];
    EXISTS_TAC `\n. p51_fX (p51_fM 1 ((G1:num->real^1->complex->complex) n)) X z` THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `\n. p51_famI (p51_fM 0 ((G2:num->real^1->complex->complex) n)) X z` THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `\n. p51_fX (p51_fM 0 ((G2:num->real^1->complex->complex) n)) X z` THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Fragment f7 (Prop B.2, part 7): the summed solution S = p410a_sv eps W    *)
(* is a smooth family (bootstrap through the integral equations), real on    *)
(* the real segment, with S(0) = (1, 0, 0, 0), and close to the order-0     *)
(* profile: |S i - W 0 i| <= C eps.                                          *)
(* ========================================================================= *)

(* Closure tactic for goals p51_fC j B O F.                                  *)
let NS_T46P410A_FC_FAMI = prove
 (`!j B O (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fC j B O Fm ==> p51_fC j B O (p51_famI Fm)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_famI] THEN MATCH_MP_TAC NS_P55L51_FC_XMUL THEN
  ASM_SIMP_TAC[NS_P55L51_FC_M]);;

let NS_T46P410A_FC_TAC (extra:thm list) (leaf:tactic) =
  let rules = [NS_P55L51_FC_ADD; NS_P55L51_FC_MUL; NS_P55L51_FC_SUB; NS_P55L51_FC_NEG;
               NS_P55L51_FC_CONST; NS_P55L51_FC_XID; NS_P55L51_FC_Z; NS_P55L51_FC_M;
               NS_P55L51_FC_XMUL; NS_T46P410A_FC_FAMI] @ extra in
  REPEAT(CONV_TAC(RAND_CONV NS_T46P410A_ETA2_CONV) THEN
         FIRST [CONJ_TAC;
                ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN NO_TAC;
                FIRST (map MATCH_MP_TAC rules);
                leaf]);;

let NS_T46P410A_FC_R12 = prove
 (`!j (kc:num->complex->complex) q eps B O (S:num->real^1->complex->complex).
     &0 < B /\ open O /\ (!i. kc i holomorphic_on O) /\ q holomorphic_on O /\
     (!i. i <= 3 ==> p51_fC j B O (S i))
     ==> p51_fC j B O (p410a_R1 kc eps S) /\
         p51_fC j B O (p410a_R2 kc q eps S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410a_R1 kc eps (S:num->real^1->complex->complex) = (\X z. p410a_R1 kc eps S X z) /\
                p410a_R2 kc q eps S = (\X z. p410a_R2 kc q eps S X z)`
  (fun th -> ONCE_REWRITE_TAC[th]) THENL [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[p410a_R1; p410a_R2; p410a_Bu] THEN
  CONJ_TAC THEN NS_T46P410A_FC_TAC [] (FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC));;

(* Smoothness of the summed solution.                                        *)
let NS_T46P410A_INTEQ_FAM = prove
 (`!(kc:num->complex->complex) q eps B r (S:num->real^1->complex->complex).
     &0 < B /\ &0 < r /\ (!i. kc i holomorphic_on p51_odom r) /\ q holomorphic_on p51_odom r /\
     (!i. i <= 3 ==> p51_fcont B (p51_odom r) (S i)) /\
     p410a_inteq kc q eps B r S
     ==> !i. i <= 3 ==> p51_fam B (p51_odom r) (S i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!j i. i <= 3 ==> p51_fC j B (p51_odom r) ((S:num->real^1->complex->complex) i)`
  (fun th -> REWRITE_TAC[p51_fam] THEN MESON_TAC[th]) THEN
  INDUCT_TAC THENL [ASM_SIMP_TAC[p51_fC]; ALL_TAC] THEN
  MP_TAC(SPECL [`j:num`; `kc:num->complex->complex`; `q:complex->complex`; `eps:real`; `B:real`;
                `p51_odom r`; `S:num->real^1->complex->complex`] NS_T46P410A_FC_R12) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `p51_fC j B (p51_odom r) (\X z. (kc:num->complex->complex) 0 z * S 0 X z +
                                   Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps S X z)) /\
    p51_fC j B (p51_odom r) (\X z. Cx(&1 / &2) * (kc 14 z + Cx eps * p410a_R2 kc q eps S X z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    NS_T46P410A_FC_TAC [] (FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC);
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_FC_EQ THENL
   [EXISTS_TAC `\X z. Cx(&1) + p51_famI (p51_fM 1 (\X z. (kc:num->complex->complex) 0 z * S 0 X z +
                         Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps S X z))) X z`;
    EXISTS_TAC `p51_fX (p51_fM 1 (\X z. (kc:num->complex->complex) 0 z * S 0 X z +
                         Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps S X z)))`;
    EXISTS_TAC `p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) *
                  ((kc:num->complex->complex) 14 z + Cx eps * p410a_R2 kc q eps S X z)))`;
    EXISTS_TAC `p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) *
                  ((kc:num->complex->complex) 14 z + Cx eps * p410a_R2 kc q eps S X z)))`] THEN
  (CONJ_TAC THENL
    [ALL_TAC;
     REPEAT STRIP_TAC THEN
     UNDISCH_TAC `p410a_inteq kc q eps B r (S:num->real^1->complex->complex)` THEN
     REWRITE_TAC[p410a_inteq] THEN DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
     ASM_REWRITE_TAC[] THEN MESON_TAC[]]) THENL
   [MATCH_MP_TAC NS_P55L51_FC_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FC_CONST THEN ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST]; ALL_TAC] THEN
    REWRITE_TAC[ETA_AX; p51_famI] THEN MATCH_MP_TAC NS_P55L51_FC_XM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_P55L51_FC_M THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_FC_XM THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[p51_famI] THEN MATCH_MP_TAC NS_P55L51_FC_XM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_P55L51_FC_M THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_FC_XM THEN ASM_REWRITE_TAC[]]);;

(* Smoothness of the summed solution.                                        *)
let NS_T46P410A_SUM_FAM = prove
 (`!(kc:num->complex->complex) q rho B cb M K eps.
     p410a_hyp kc q rho B cb /\ &0 <= M /\ &1 <= K /\ &0 < eps /\
     &4 * eps * K * B / rho < &1 /\
     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q))
     ==> (!i. i <= 3 ==> p51_fam B (p51_odom (rho / &2)) (p410a_sv eps (p410a_ord kc q) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`; `cb:real`;
                `M:real`; `K:real`; `eps:real`] NS_T46P410A_SUM_INTEQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                `cb:real`; `M:real`; `K:real`; `eps:real`; `&2 * eps * K * B / rho`]
               NS_T46P410A_SER_GS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410A_HYP_HALF) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
  SUBGOAL_THEN `&0 <= &2 * eps * K * B / rho /\ &2 * eps * K * B / rho < &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= eps * K * B / rho` MP_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&4 * eps * K * B / rho < &1` THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i <= 3 ==> p51_fcont B (p51_odom (rho / &2))
                                 (p410a_sv eps (p410a_ord (kc:num->complex->complex) q) i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_sv] THEN MATCH_MP_TAC NS_T46P410A_GS_FCONT THEN
    EXISTS_TAC `&2 * eps * K * B / rho` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `eps:real`; `B:real`;
                `rho / &2`; `p410a_sv eps (p410a_ord (kc:num->complex->complex) q)`]
               NS_T46P410A_INTEQ_FAM) THEN
  ASM_REWRITE_TAC[]);;

(* Realness of the summed solution on the real segment.                      *)
let NS_T46P410A_SUM_FAMR = prove
 (`!(kc:num->complex->complex) q rho B cb M K eps.
     p410a_hyp kc q rho B cb /\ &0 <= M /\ &1 <= K /\ &0 < eps /\
     &4 * eps * K * B / rho < &1 /\
     (!i t. abs t < &1 ==> real(kc i (Cx t))) /\ (!t. abs t < &1 ==> real(q(Cx t))) /\
     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q))
     ==> (!i. i <= 3 ==> p51_famr B (p51_odom (rho / &2)) (p410a_sv eps (p410a_ord kc q) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`; `cb:real`;
                `M:real`; `K:real`; `eps:real`] NS_T46P410A_SUM_FAM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                `cb:real`; `M:real`; `K:real`; `eps:real`; `&2 * eps * K * B / rho`]
               NS_T46P410A_SER_GS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410A_HYP_HALF) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
  SUBGOAL_THEN `&0 <= &2 * eps * K * B / rho /\ &2 * eps * K * B / rho < &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= eps * K * B / rho` MP_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&4 * eps * K * B / rho < &1` THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[p51_famr] THEN
  REWRITE_TAC[p51_rr; p410a_sv; p410a_gsum] THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `t:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_SERIES THEN
  MAP_EVERY EXISTS_TAC [`\n. p410a_ser eps (p410a_ord (kc:num->complex->complex) q) i n X (Cx t)`;
                        `from 0`] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`B:real`; `rho / &2`; `&2 * eps * K * B / rho`;
                  `p410a_ser eps (p410a_ord (kc:num->complex->complex) q) i`; `X:real^1`; `Cx t`]
                 NS_T46P410A_GS_ABS) THEN
    ASM_SIMP_TAC[p410a_gsum] THEN ANTS_TAC THENL
     [MP_TAC(SPECL [`rho / &2`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[p410a_ser] THEN
  MATCH_MP_TAC REAL_MUL THEN REWRITE_TAC[REAL_CX] THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `B:real`; `rho:real`; `cb:real`]
               NS_T46P410A_ORD_RR) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[p51_rr] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The summed solution at X = 0.                                             *)
let NS_T46P410A_INTEQ_ZERO = prove
 (`!(kc:num->complex->complex) q eps B r (S:num->real^1->complex->complex) z.
     &0 <= B /\ p410a_inteq kc q eps B r S /\ z IN p51_odom r
     ==> S 0 (vec 0) z = Cx(&1) /\ S 1 (vec 0) z = Cx(&0) /\
         S 2 (vec 0) z = Cx(&0) /\ S 3 (vec 0) z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `p410a_inteq kc q eps B r (S:num->real^1->complex->complex)` THEN
  REWRITE_TAC[p410a_inteq] THEN DISCH_THEN(MP_TAC o SPECL [`vec 0:real^1`; `z:complex`]) THEN
  ASM_REWRITE_TAC[NS_T46P410A_IN_IB; DROP_VEC; REAL_LE_REFL] THEN
  REWRITE_TAC[p51_famI; p51_fX; DROP_VEC; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN SIMP_TAC[]);;

(* Geometric bounds of a dominated series: total and tail.                   *)
let NS_T46P410A_GEOM_TAIL = prove
 (`!(f:num->complex) l A th.
     (f sums l) (from 0) /\ &0 <= th /\ th < &1 /\ (!n. norm(f n) <= A * th pow n)
     ==> norm l <= A / (&1 - th) /\ norm(l - f 0) <= A * th / (&1 - th)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SERIES_BOUND THEN
    MAP_EVERY EXISTS_TAC [`f:num->complex`; `\n. A * th pow n`; `from 0`] THEN
    ASM_SIMP_TAC[NS_T46P410A_GEOM_SUMS];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC [`f:num->complex`; `\n. A * th pow n`; `from 1`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:num->complex`; `l:complex`; `0`; `1`] SUMS_OFFSET) THEN
    ASM_REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_SUMS] THEN
  MP_TAC(SPECL [`1`; `th:real`] REAL_SUMS_GP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `A:real` o MATCH_MP REAL_SERIES_LMUL) THEN
  REWRITE_TAC[REAL_POW_1]);;

(* Pointwise bound of the eps-series terms.                                  *)
let NS_T46P410A_ORD_SER_BD = prove
 (`!(W:num->num->real^1->complex->complex) rho B M K eps i n s x w.
     &1 <= B /\ &0 < rho /\ &0 < eps /\ &0 <= M /\ &0 <= K /\
     (!k. p410a_wball rho B k (p410a_maj M K k) W) /\ i <= 3 /\
     &0 < s /\ s < rho / &2 /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
     ==> norm(p410a_ser eps W i n x w) <= (M * B) * (&2 * eps * K * B / rho) pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p410a_ser] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_POW] THEN
  SUBGOAL_THEN `abs eps = eps` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `!k. p410a_wball rho B k (p410a_maj M K k) (W:num->num->real^1->complex->complex)` THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[p410a_wball; p410a_wb] THEN
  SUBGOAL_THEN `s < rho` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= drop x /\ drop x <= B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46P410A_IN_IB]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?k. k <= n + 1 /\
                    norm((W:num->num->real^1->complex->complex) n i x w) <=
                    p410a_maj M K n * drop x pow k / (rho - s) pow n`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `n:num`; EXISTS_TAC `n:num`; EXISTS_TAC `n + 1`; EXISTS_TAC `n + 1`] THEN
    REWRITE_TAC[LE_REFL; ARITH_RULE `n <= n + 1`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `eps pow n * (p410a_maj M K n * drop x pow k / (rho - s) pow n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    MATCH_MP_TAC NS_T46P410A_ORD_GS_ARITH THEN ASM_REWRITE_TAC[]]);;

(* Bounds of the summed solution and of its distance to the order-0 profile. *)
let NS_T46P410A_SUM_BD = prove
 (`!(kc:num->complex->complex) q rho B cb M K eps i s X w.
     p410a_hyp kc q rho B cb /\ &0 <= M /\ &0 <= K /\ &0 < eps /\
     &4 * eps * K * B / rho <= &1 /\
     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q)) /\ i <= 3 /\
     &0 < s /\ s < rho / &2 /\ X IN interval[vec 0,lift B] /\ w IN p51_cdom s
     ==> norm(p410a_sv eps (p410a_ord kc q) i X w) <= &2 * M * B /\
         norm(p410a_sv eps (p410a_ord kc q) i X w - p410a_ord kc q 0 i X w) <=
         &4 * M * K * B pow 2 / rho * eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
  ABBREV_TAC `th = &2 * eps * K * B / rho` THEN
  SUBGOAL_THEN `&0 <= th /\ &2 * th <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN
    SUBGOAL_THEN `&0 <= eps * K * B / rho` MP_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&4 * eps * K * B / rho <= &1` THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`;
                `cb:real`; `M:real`; `K:real`; `eps:real`; `th:real`]
               NS_T46P410A_SER_GS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`B:real`; `rho / &2`; `th:real`;
                `p410a_ser eps (p410a_ord (kc:num->complex->complex) q) i`; `X:real^1`; `w:complex`]
               NS_T46P410A_GS_ABS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`s:real`; `rho / &2`] NS_P55L51_CDOM_ODOM) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`\n. p410a_ser eps (p410a_ord (kc:num->complex->complex) q) i n X w`;
                 `p410a_gsum (p410a_ser eps (p410a_ord (kc:num->complex->complex) q) i) X w`;
                 `M * B:real`; `th:real`] NS_T46P410A_GEOM_TAIL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN BETA_TAC THEN EXPAND_TAC "th" THEN
    MATCH_MP_TAC NS_T46P410A_ORD_SER_BD THEN EXISTS_TAC `s:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM p410a_sv; p410a_ser; real_pow; COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN `&0 <= M * B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!a. &0 <= a ==> a / (&1 - th) <= &2 * a` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &1 - th` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&0 <= a * (&1 - &2 * th)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(M * B) / (&1 - th)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `M * B:real`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(M * B) * th / (&1 - th)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(M * B) * th`) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
  EXPAND_TAC "th" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The normalized distance Dn = (S - W_0) / eps and its integral equations.  *)
(* ------------------------------------------------------------------------- *)

let p410a_dv = new_definition
 `p410a_dv eps (W:num->num->real^1->complex->complex) i =
    \X z. Cx(inv eps) * (p410a_sv eps W i X z - W 0 i X z)`;;

let NS_T46P410A_FAMI_DIFF = prove
 (`!B O j (F1:real^1->complex->complex) F2 c X z.
     p51_fcont B O F1 /\ p51_fcont B O F2 /\ open O /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> c * (p51_famI (p51_fM j F1) X z - p51_famI (p51_fM j F2) X z) =
         p51_famI (p51_fM j (\X z. c * (F1 X z - F2 X z))) X z /\
         c * (p51_fX (p51_fM j F1) X z - p51_fX (p51_fM j F2) X z) =
         p51_fX (p51_fM j (\X z. c * (F1 X z - F2 X z))) X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `j:num`; `F1:real^1->complex->complex`;
                 `F2:real^1->complex->complex`; `c:complex`; `--c:complex`; `X:real^1`; `z:complex`]
                NS_T46P410A_FAMI_LIN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\X z. c * ((F1:real^1->complex->complex) X z - F2 X z)) =
                (\X z. c * F1 X z + --c * F2 X z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONV_TAC COMPLEX_RING);;

(* The order-0 profiles.                                                     *)
let NS_T46P410A_ORD0 = prove
 (`!(kc:num->complex->complex) q.
     p410a_ord kc q 0 0 = p410a_R0 (kc 0) (\X z. Cx(&1)) /\
     p410a_ord kc q 0 1 =
       p51_fX (p51_fM 1 (\X z. kc 0 z * p410a_ord kc q 0 0 X z + Cx(&1 / &2) * Cx(&0))) /\
     p410a_ord kc q 0 2 = p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) * kc 14 z)) /\
     p410a_ord kc q 0 3 = p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) * kc 14 z))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `0`] NS_T46P410A_ORD_COMP) THEN
  REWRITE_TAC[p410a_H; p410a_S1; p410a_S2] THEN SIMP_TAC[]);;

(* Differences of radial integrals with a common source shape.              *)
let NS_T46P410A_DIFF_HELP = prove
 (`!B O j (F1:real^1->complex->complex) F2 G c a x z.
     p51_fcont B O F1 /\ p51_fcont B O F2 /\ open O /\
     x IN interval[vec 0,lift B] /\ z IN O /\
     (!x'. x' IN interval[vec 0,lift B] ==> c * (F1 x' z - F2 x' z) = G x' z)
     ==> c * ((a + p51_famI (p51_fM j F1) x z) - (a + p51_famI (p51_fM j F2) x z)) =
         p51_famI (p51_fM j G) x z /\
         c * (p51_famI (p51_fM j F1) x z - p51_famI (p51_fM j F2) x z) =
         p51_famI (p51_fM j G) x z /\
         c * (p51_fX (p51_fM j F1) x z - p51_fX (p51_fM j F2) x z) =
         p51_fX (p51_fM j G) x z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_famI (p51_fM j (\X z. c * ((F1:real^1->complex->complex) X z - F2 X z))) x z =
                p51_famI (p51_fM j G) x z /\
                p51_fX (p51_fM j (\X z. c * ((F1:real^1->complex->complex) X z - F2 X z))) x z =
                p51_fX (p51_fM j G) x z` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_FAMI_CONG THEN EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `j:num`; `F1:real^1->complex->complex`;
                 `F2:real^1->complex->complex`; `c:complex`; `x:real^1`; `z:complex`]
                NS_T46P410A_FAMI_DIFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `c * ((a + p51_famI (p51_fM j (F1:real^1->complex->complex)) x z) -
                     (a + p51_famI (p51_fM j F2) x z)) =
                c * (p51_famI (p51_fM j F1) x z - p51_famI (p51_fM j F2) x z)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let NS_T46P410A_DIFF_HELPS =
  map (fun f -> GEN_ALL(DISCH_ALL(f(UNDISCH(SPEC_ALL NS_T46P410A_DIFF_HELP)))))
      [CONJUNCT1; CONJUNCT1 o CONJUNCT2; CONJUNCT2 o CONJUNCT2];;

let NS_T46P410A_DV_INTEQ = prove
 (`!(kc:num->complex->complex) q rho B cb M K eps x0 w0.
     p410a_hyp kc q rho B cb /\ &0 <= M /\ &1 <= K /\ &0 < eps /\
     &4 * eps * K * B / rho < &1 /\
     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc q)) /\
     x0 IN interval[vec 0,lift B] /\ w0 IN p51_odom (rho / &2)
     ==> p410a_dv eps (p410a_ord kc q) 0 x0 w0 =
           p51_famI (p51_fM 1 (\X z. kc 0 z * p410a_dv eps (p410a_ord kc q) 0 X z +
                         Cx(&1 / &2) * p410a_R1 kc eps (p410a_sv eps (p410a_ord kc q)) X z)) x0 w0 /\
         p410a_dv eps (p410a_ord kc q) 1 x0 w0 =
           p51_fX (p51_fM 1 (\X z. kc 0 z * p410a_dv eps (p410a_ord kc q) 0 X z +
                         Cx(&1 / &2) * p410a_R1 kc eps (p410a_sv eps (p410a_ord kc q)) X z)) x0 w0 /\
         p410a_dv eps (p410a_ord kc q) 2 x0 w0 =
           p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) *
                         p410a_R2 kc q eps (p410a_sv eps (p410a_ord kc q)) X z)) x0 w0 /\
         p410a_dv eps (p410a_ord kc q) 3 x0 w0 =
           p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) *
                         p410a_R2 kc q eps (p410a_sv eps (p410a_ord kc q)) X z)) x0 w0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`; `cb:real`;
                `M:real`; `K:real`; `eps:real`] NS_T46P410A_SUM_INTEQ) THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `rho:real`; `B:real`; `cb:real`;
                `M:real`; `K:real`; `eps:real`] NS_T46P410A_SUM_FAM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46P410A_HYP_HALF) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
  ABBREV_TAC `S = p410a_sv eps (p410a_ord (kc:num->complex->complex) q)` THEN
  ABBREV_TAC `W = p410a_ord (kc:num->complex->complex) q` THEN
  SUBGOAL_THEN `!j. p51_fC j B (p51_odom (rho / &2)) (p410a_R1 kc eps (S:num->real^1->complex->complex)) /\
                    p51_fC j B (p51_odom (rho / &2)) (p410a_R2 kc q eps S)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46P410A_FC_R12 THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `p51_fam B (p51_odom (rho / &2)) ((S:num->real^1->complex->complex) i)` MP_TAC THENL
     [ASM_SIMP_TAC[]; SIMP_TAC[p51_fam]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fcont B (p51_odom (rho / &2)) (p410a_R1 kc eps (S:num->real^1->complex->complex)) /\
                p51_fcont B (p51_odom (rho / &2)) (p410a_R2 kc q eps S)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_P55L51_FC_FCONT]; ALL_TAC] THEN
  SUBGOAL_THEN `!m i. p51_fam B (p51_odom (rho / &2)) ((W:num->num->real^1->complex->complex) m i)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`; `B:real`; `rho:real`; `cb:real`]
                 NS_T46P410A_ORD_FAM) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_P55L51_FAM_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i <= 3 ==> p51_fcont B (p51_odom (rho / &2)) ((S:num->real^1->complex->complex) i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_P55L51_FAM_FCONT]; ALL_TAC] THEN
  SUBGOAL_THEN `!m i. p51_fcont B (p51_odom (rho / &2)) ((W:num->num->real^1->complex->complex) m i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_P55L51_FAM_FCONT]; ALL_TAC] THEN
  SUBGOAL_THEN `Cx(inv eps) * Cx eps = Cx(&1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `q:complex->complex`] NS_T46P410A_ORD0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "W00") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(W:num->num->real^1->complex->complex) 0 0 x0 w0 =
                Cx(&1) + p51_famI (p51_fM 1 (\X z. kc 0 z * W 0 0 X z)) x0 w0`
  ASSUME_TAC THENL
   [REMOVE_THEN "W00" SUBST1_TAC THEN
    MP_TAC(ISPECL [`B:real`; `rho:real`; `(kc:num->complex->complex) 0`; `\X:real^1 z:complex. Cx(&1)`;
                   `cb:real`] NS_T46P410A_R0_EQ2) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
      TRY(MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN NO_TAC) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`x0:real^1`; `w0:complex`]) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[p410a_T] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "W00" (K ALL_TAC) THEN
  UNDISCH_TAC `p410a_inteq kc q eps B (rho / &2) (S:num->real^1->complex->complex)` THEN
  REWRITE_TAC[p410a_inteq] THEN DISCH_THEN(MP_TAC o SPECL [`x0:real^1`; `w0:complex`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[p410a_dv] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p51_fam B (p51_odom (rho / &2)) (p410a_R1 kc eps (S:num->real^1->complex->complex)) /\
                p51_fam B (p51_odom (rho / &2)) (p410a_R2 kc q eps S)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p51_fam]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map MATCH_MP_TAC NS_T46P410A_DIFF_HELPS) THEN
  MAP_EVERY EXISTS_TAC [`p51_odom (rho / &2)`; `B:real`] THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN
     NS_T46P410A_FAM_TAC [] (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
                             (FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC));
     ALL_TAC]) THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN
     NS_T46P410A_FAM_TAC [] (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
                             (FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC));
     ALL_TAC]) THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  UNDISCH_TAC `Cx(inv eps) * Cx eps = Cx(&1)` THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Fragment f8 (Prop B.2, part 8): jets in X.  p410a_jw rho B a m A F says  *)
(* that F is a smooth family on [0,B] x odom rho whose X-derivatives of     *)
(* order <= a have the Nagumo bounds A / (rho - s)^m on [0,B] x cdom s.     *)
(* Closure rules (sums, coefficients, products with a factor 2^a, d_z,      *)
(* radial averages, and the gain of one X-derivative through I and X M_k),  *)
(* their uniform version p410a_ujw over a parameter set, and the jets of the *)
(* summed solution and of its normalized distance to the order-0 profile.   *)
(* ========================================================================= *)

let NS_T46P410A_REP_SUC_APPEND = prove
 (`!j (x:num). REPLICATE (SUC j) x = APPEND (REPLICATE j x) [x]`,
  INDUCT_TAC THENL
   [REWRITE_TAC[REPLICATE; APPEND];
    GEN_TAC THEN ONCE_REWRITE_TAC[REPLICATE] THEN ASM_REWRITE_TAC[APPEND]]);;

let NS_T46P410A_DL_REP_SUC = prove
 (`!j B (Fm:real^1->complex->complex).
     p51_DL B (REPLICATE (SUC j) 1) Fm = p51_DL B (REPLICATE j 1) (p51_fD B Fm)`,
  REWRITE_TAC[NS_T46P410A_REP_SUC_APPEND; NS_P55L51_DL_APPEND] THEN
  REWRITE_TAC[p51_DL]);;

let NS_T46P410A_DL_CONG = prove
 (`!l B O (F1:real^1->complex->complex) F2.
     open O /\ (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> F1 X z = F2 X z)
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_DL B l F1 X z = p51_DL B l F2 X z`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[p51_DL] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`B:real`; `O:complex->bool`; `F1:real^1->complex->complex`;
                                `F2:real^1->complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THENL
   [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L51_FZ_CONG THEN EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[]]);;

let NS_T46P410A_DL1_ADD = prove
 (`!j B O (F1:real^1->complex->complex) F2.
     &0 < B /\ open O /\ p51_fam B O F1 /\ p51_fam B O F2
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_DL B (REPLICATE j 1) (\X z. F1 X z + F2 X z) X z =
                   p51_DL B (REPLICATE j 1) F1 X z + p51_DL B (REPLICATE j 1) F2 X z`,
  INDUCT_TAC THENL [REWRITE_TAC[REPLICATE; p51_DL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REPLICATE; p51_DL] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `p51_fD B (\X z. p51_DL B (REPLICATE j 1) (F1:real^1->complex->complex) X z +
                              p51_DL B (REPLICATE j 1) F2 X z) X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`B:real`; `O:complex->bool`; `F1:real^1->complex->complex`;
                                  `F2:real^1->complex->complex`]) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L51_FD_ADD THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_C1; NS_P55L51_FAM_DL]]);;

let NS_T46P410A_DL1_CMUL = prove
 (`!j B O (c:complex->complex) (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ c holomorphic_on O /\ p51_fam B O Fm
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_DL B (REPLICATE j 1) (\X z. c z * Fm X z) X z =
                   c z * p51_DL B (REPLICATE j 1) Fm X z`,
  INDUCT_TAC THENL [REWRITE_TAC[REPLICATE; p51_DL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REPLICATE; p51_DL] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `p51_fD B (\X z. (\X:real^1 z:complex. c z) X z *
                              p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex) X z) X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`B:real`; `O:complex->bool`; `c:complex->complex`;
                                  `Fm:real^1->complex->complex`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\X:real^1 z:complex. (c:complex->complex) z`;
                 `p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex)`;
                 `X:real^1`; `z:complex`] NS_P55L51_FD_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55L51_FAM_C1; NS_P55L51_FAM_DL; NS_P55L51_FAM_CONST];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`B:real`; `c:complex->complex`; `X:real^1`; `z:complex`] NS_P55L51_FD_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

let NS_T46P410A_DL1_FZ = prove
 (`!j B O (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O Fm
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_DL B (REPLICATE j 1) (p51_fZ Fm) X z =
                   p51_fZ (p51_DL B (REPLICATE j 1) Fm) X z`,
  INDUCT_TAC THENL [REWRITE_TAC[REPLICATE; p51_DL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REPLICATE; p51_DL] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `p51_fD B (p51_fZ (p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex))) X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`]) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L51_FD_Z THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_C1; NS_P55L51_FAM_DL]]);;

let NS_T46P410A_DL1_FM = prove
 (`!j B O k (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O Fm
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_DL B (REPLICATE j 1) (p51_fM k Fm) X z =
                   p51_fM (k + j) (p51_DL B (REPLICATE j 1) Fm) X z`,
  INDUCT_TAC THENL [REWRITE_TAC[REPLICATE; p51_DL; ADD_CLAUSES]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REPLICATE; p51_DL] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `p51_fD B (p51_fM (k + j) (p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex))) X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`B:real`; `O:complex->bool`; `k:num`;
                                  `Fm:real^1->complex->complex`]) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[ARITH_RULE `k + SUC j = (k + j) + 1`] THEN
    MATCH_MP_TAC NS_P55L51_FD_M THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_C1; NS_P55L51_FAM_DL]]);;

let NS_T46P410A_DL1_CONST = prove
 (`!j B (c:complex->complex) X z.
     &0 < B /\ X IN interval[vec 0,lift B]
     ==> p51_DL B (REPLICATE (SUC j) 1) (\X:real^1 z:complex. c z) X z = Cx(&0)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[REPLICATE; p51_DL] THEN SIMP_TAC[NS_P55L51_FD_CONST]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REPLICATE] THEN REWRITE_TAC[p51_DL] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `p51_fD B (\X:real^1 z:complex. (\w:complex. Cx(&0)) z) X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L51_FD_CONST THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410A_DL1_XID = prove
 (`!j B X z.
     &0 < B /\ X IN interval[vec 0,lift B]
     ==> p51_DL B (REPLICATE (SUC 0) 1) (\X:real^1 z:complex. Cx(drop X)) X z = Cx(&1) /\
         p51_DL B (REPLICATE (SUC(SUC j)) 1) (\X:real^1 z:complex. Cx(drop X)) X z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[REPLICATE; p51_DL] THEN ASM_SIMP_TAC[NS_P55L51_FD_XID];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[NS_T46P410A_DL_REP_SUC] THEN
  SUBGOAL_THEN
   `!X z. X IN interval[vec 0,lift B] /\ z IN (:complex)
          ==> p51_DL B (REPLICATE (SUC j) 1) (p51_fD B (\X:real^1 z:complex. Cx(drop X))) X z =
              p51_DL B (REPLICATE (SUC j) 1) (\X:real^1 z:complex. Cx(&1)) X z`
  MP_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_DL_CONG THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    ASM_SIMP_TAC[NS_P55L51_FD_XID];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN ASM_REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC NS_T46P410A_DL1_CONST THEN ASM_REWRITE_TAC[]);;

(* Weighted bounds: congruence and monotonicity in the Nagumo index.         *)
let NS_T46P410A_WB_CONG = prove
 (`!rho B k m A (F1:real^1->complex->complex) F2.
     p410a_wb rho B k m A F1 /\
     (!x w. x IN interval[vec 0,lift B] /\ w IN p51_odom rho ==> F1 x w = F2 x w)
     ==> p410a_wb rho B k m A F2`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom rho` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `rho:real`] NS_P55L51_CDOM_ODOM) THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^1`; `w:complex`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_WB_UPM_LE = prove
 (`!rho B k m m' A (Fm:real^1->complex->complex).
     p410a_wb rho B k m A Fm /\ m <= m' /\ rho <= &1 /\ &0 <= A
     ==> p410a_wb rho B k m' A Fm`,
  REWRITE_TAC[p410a_wb] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `A * drop(x:real^1) pow k / (rho - s) pow m` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 <= drop(x:real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46P410A_IN_IB]; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Jets.                                                                     *)
(* ------------------------------------------------------------------------- *)

let p410a_jw = new_definition
 `p410a_jw rho B a m A (Fm:real^1->complex->complex) <=>
    &0 <= A /\ p51_fam B (p51_odom rho) Fm /\
    !j. j <= a ==> p410a_wb rho B 0 m A (p51_DL B (REPLICATE j 1) Fm)`;;

let NS_T46P410A_JW_MONO = prove
 (`!rho B a m A A' (Fm:real^1->complex->complex).
     p410a_jw rho B a m A Fm /\ A <= A' ==> p410a_jw rho B a m A' Fm`,
  REWRITE_TAC[p410a_jw] THEN REPEAT STRIP_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410A_WB_MONO THEN EXISTS_TAC `A:real` THEN ASM_SIMP_TAC[]]);;

let NS_T46P410A_JW_LE = prove
 (`!rho B a a' m A (Fm:real^1->complex->complex).
     p410a_jw rho B a m A Fm /\ a' <= a ==> p410a_jw rho B a' m A Fm`,
  REWRITE_TAC[p410a_jw] THEN MESON_TAC[LE_TRANS]);;

let NS_T46P410A_JW_UPM = prove
 (`!rho B a m m' A (Fm:real^1->complex->complex).
     p410a_jw rho B a m A Fm /\ m <= m' /\ rho <= &1 ==> p410a_jw rho B a m' A Fm`,
  REWRITE_TAC[p410a_jw] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410A_WB_UPM_LE THEN EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[]);;

let NS_T46P410A_JW_EQ = prove
 (`!rho B a m A (F1:real^1->complex->complex) F2.
     p410a_jw rho B a m A F1 /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN p51_odom rho ==> F1 X z = F2 X z)
     ==> p410a_jw rho B a m A F2`,
  REWRITE_TAC[p410a_jw] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_FAM_EQ THEN EXISTS_TAC `F1:real^1->complex->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_CONG THEN
  EXISTS_TAC `p51_DL B (REPLICATE j 1) (F1:real^1->complex->complex)` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC NS_T46P410A_DL_CONG THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN]);;

let NS_T46P410A_JW_SUC = prove
 (`!rho B a m A (Fm:real^1->complex->complex).
     &0 < B
     ==> (p410a_jw rho B (SUC a) m A Fm <=>
          p410a_wb rho B 0 m A Fm /\ p410a_jw rho B a m A (p51_fD B Fm) /\
          p51_fam B (p51_odom rho) Fm)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_jw] THEN EQ_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_0; REPLICATE; p51_DL];
      ASM_MESON_TAC[NS_P55L51_FAM_FD];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM NS_T46P410A_DL_REP_SUC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_SUC]];
    ASM_REWRITE_TAC[] THEN INDUCT_TAC THENL
     [ASM_REWRITE_TAC[REPLICATE; p51_DL]; ALL_TAC] THEN
    REWRITE_TAC[LE_SUC; NS_T46P410A_DL_REP_SUC] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410A_JW_ADD = prove
 (`!rho B a m A1 A2 (F1:real^1->complex->complex) F2.
     &0 < B /\ p410a_jw rho B a m A1 F1 /\ p410a_jw rho B a m A2 F2
     ==> p410a_jw rho B a m (A1 + A2) (\X z. F1 X z + F2 X z)`,
  REWRITE_TAC[p410a_jw] THEN REPEAT STRIP_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P55L51_FAM_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_CONG THEN
  EXISTS_TAC `\X z. p51_DL B (REPLICATE j 1) (F1:real^1->complex->complex) X z +
                    p51_DL B (REPLICATE j 1) F2 X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_ADD THEN ASM_SIMP_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`j:num`; `B:real`; `p51_odom rho`; `F1:real^1->complex->complex`;
                   `F2:real^1->complex->complex`] NS_T46P410A_DL1_ADD) THEN
    ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN]]);;

let NS_T46P410A_JW_COEF = prove
 (`!rho B a m A cb (c:complex->complex) (Fm:real^1->complex->complex).
     &0 < B /\ &0 <= cb /\ c holomorphic_on p51_odom rho /\
     (!w. w IN p51_odom rho ==> norm(c w) <= cb) /\ p410a_jw rho B a m A Fm
     ==> p410a_jw rho B a m (cb * A) (\X z. c z * Fm X z)`,
  REWRITE_TAC[p410a_jw] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_FAM_MUL THEN ASM_SIMP_TAC[NS_P55L51_FAM_CONST; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_CONG THEN
  EXISTS_TAC `\X z. (c:complex->complex) z *
                    p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex) X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_COEF THEN ASM_SIMP_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`j:num`; `B:real`; `p51_odom rho`; `c:complex->complex`;
                   `Fm:real^1->complex->complex`] NS_T46P410A_DL1_CMUL) THEN
    ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN]]);;

let NS_T46P410A_JW_SUB = prove
 (`!rho B a m A1 A2 (F1:real^1->complex->complex) F2.
     &0 < B /\ p410a_jw rho B a m A1 F1 /\ p410a_jw rho B a m A2 F2
     ==> p410a_jw rho B a m (A1 + A2) (\X z. F1 X z - F2 X z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_JW_EQ THEN
  EXISTS_TAC `\X z. (F1:real^1->complex->complex) X z +
                    (\w:complex. --Cx(&1)) z * F2 X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_JW_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN `A2 = &1 * A2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_JW_COEF THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; NORM_NEG; COMPLEX_NORM_CX] THEN
    REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC COMPLEX_RING]);;

let NS_T46P410A_JW_MUL = prove
 (`!a rho B m1 m2 A1 A2 (F1:real^1->complex->complex) F2.
     &0 < B /\ p410a_jw rho B a m1 A1 F1 /\ p410a_jw rho B a m2 A2 F2
     ==> p410a_jw rho B a (m1 + m2) (&2 pow a * A1 * A2) (\X z. F1 X z * F2 X z)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[p410a_jw; LE; FORALL_UNWIND_THM2; REPLICATE; p51_DL; real_pow; REAL_MUL_LID] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_P55L51_FAM_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
      MAP_EVERY EXISTS_TAC [`0`; `m1:num`; `0`; `m2:num`] THEN ASM_REWRITE_TAC[ADD_CLAUSES]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= A1 /\ &0 <= A2` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[p410a_jw]; ALL_TAC] THEN
  SUBGOAL_THEN `p410a_jw rho B a m1 A1 (F1:real^1->complex->complex) /\
                p410a_jw rho B a m2 A2 (F2:real^1->complex->complex)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410A_JW_LE THEN EXISTS_TAC `SUC a` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!rho a m A (Fm:real^1->complex->complex).
      p410a_jw rho B (SUC a) m A Fm <=>
      p410a_wb rho B 0 m A Fm /\ p410a_jw rho B a m A (p51_fD B Fm) /\
      p51_fam B (p51_odom rho) Fm`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[NS_T46P410A_JW_SUC]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_MONO THEN EXISTS_TAC `A1 * A2:real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_MUL_GEN THEN
      MAP_EVERY EXISTS_TAC [`0`; `m1:num`; `0`; `m2:num`] THEN ASM_REWRITE_TAC[ADD_CLAUSES];
      SUBGOAL_THEN `&0 <= A1 * A2 /\ &1 <= &2 pow SUC a` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      STRIP_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC;
    MATCH_MP_TAC NS_P55L51_FAM_MUL THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC NS_T46P410A_JW_EQ THEN
  EXISTS_TAC `\X z. (F1:real^1->complex->complex) X z * p51_fD B F2 X z +
                    p51_fD B F1 X z * F2 X z` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&2 pow SUC a * A1 * A2 = &2 pow a * A1 * A2 + &2 pow a * A1 * A2`
    SUBST1_TAC THENL [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410A_JW_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN BETA_TAC THEN
    MATCH_MP_TAC NS_P55L51_FD_MUL THEN EXISTS_TAC `p51_odom rho` THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_C1]]);;

let NS_T46P410A_JW_CONST = prove
 (`!rho B a cb (c:complex->complex).
     &0 < B /\ &0 <= cb /\ c holomorphic_on p51_odom rho /\
     (!w. w IN p51_odom rho ==> norm(c w) <= cb)
     ==> p410a_jw rho B a 0 cb (\X z. c z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_jw] THEN ASM_SIMP_TAC[NS_P55L51_FAM_CONST] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[REPLICATE; p51_DL; p410a_wb; real_pow; REAL_DIV_1; REAL_MUL_RID] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`s:real`; `rho:real`] NS_P55L51_CDOM_ODOM) THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_T46P410A_WB_CONG THEN
  EXISTS_TAC `\X:real^1 z:complex. Cx(&0)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_MONO THEN EXISTS_TAC `&0` THEN
    ASM_REWRITE_TAC[NS_T46P410A_WB_ZERO];
    REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_T46P410A_DL1_CONST THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410A_JW_XID = prove
 (`!rho B a. &0 < B ==> p410a_jw rho B a 0 (B + &1) (\X z. Cx(drop X))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_jw] THEN ASM_SIMP_TAC[NS_P55L51_FAM_XID] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[p410a_wb; real_pow; REAL_DIV_1; REAL_MUL_RID] THEN
  MAP_EVERY X_GEN_TAC [`s:real`; `x:real^1`; `w:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= drop(x:real^1) /\ drop x <= B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46P410A_IN_IB]; ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THENL
   [REWRITE_TAC[REPLICATE; p51_DL; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
    STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
    ASM_SIMP_TAC[NS_T46P410A_DL1_XID; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410A_JW_FZ = prove
 (`!rho B a m A (Fm:real^1->complex->complex).
     &0 < B /\ p410a_jw rho B a m A Fm
     ==> p410a_jw rho B a (m + 1) (&3 * &(m + 1) * A) (p51_fZ Fm)`,
  REWRITE_TAC[p410a_jw] THEN REPEAT STRIP_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS];
    MATCH_MP_TAC NS_P55L51_FAM_FZ THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_CONG THEN
  EXISTS_TAC `p51_fZ (p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_FZ THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`REPLICATE j 1`; `B:real`; `p51_odom rho`; `Fm:real^1->complex->complex`]
                  NS_P55L51_FAM_DL) THEN
    ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_P55L51_FAM_FCONT) THEN SIMP_TAC[p51_fcont];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`j:num`; `B:real`; `p51_odom rho`; `Fm:real^1->complex->complex`]
                  NS_T46P410A_DL1_FZ) THEN
    ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN]]);;

let NS_T46P410A_JW_FM = prove
 (`!rho B a m A k (Fm:real^1->complex->complex).
     &0 < B /\ p410a_jw rho B a m A Fm ==> p410a_jw rho B a m A (p51_fM k Fm)`,
  REWRITE_TAC[p410a_jw] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410A_FAM_FM THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_WB_CONG THEN
  EXISTS_TAC `p51_fM (k + j) (p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_MONO THEN EXISTS_TAC `A / &(0 + (k + j) + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_FM THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN MATCH_MP_TAC NS_P55L51_FAM_DL THEN
      ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
      SUBGOAL_THEN `&1 <= &(0 + (k + j) + 1)` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`j:num`; `B:real`; `p51_odom rho`; `k:num`; `Fm:real^1->complex->complex`]
                  NS_T46P410A_DL1_FM) THEN
    ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN]]);;

(* Gain of one X-derivative through I = X M_0 and through X M_k.             *)
let NS_T46P410A_JW_FAMI = prove
 (`!rho B a m A (Fm:real^1->complex->complex).
     &0 < B /\ p410a_jw rho B a m A Fm
     ==> p410a_jw rho B (SUC a) m ((B + &1) * A) (p51_famI Fm)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_T46P410A_JW_SUC] THEN
  SUBGOAL_THEN `&0 <= A /\ p51_fam B (p51_odom rho) (Fm:real^1->complex->complex) /\
                p410a_wb rho B 0 m A Fm` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410a_jw rho B a m A (Fm:real^1->complex->complex)` THEN
    REWRITE_TAC[p410a_jw] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_0; REPLICATE; p51_DL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[p51_famI] THEN MATCH_MP_TAC NS_T46P410A_WB_MONO THEN
    EXISTS_TAC `B * A / &(0 + 0 + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_DOWNK THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_WB_FX THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_T46P410A_WB_FM THEN ASM_SIMP_TAC[NS_P55L51_FAM_FCONT];
          CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[REAL_DIV_1]];
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[REAL_DIV_1]];
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_DIV_1] THEN
      SUBGOAL_THEN `&0 <= A` MP_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    MATCH_MP_TAC NS_T46P410A_JW_EQ THEN EXISTS_TAC `Fm:real^1->complex->complex` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_JW_MONO THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 <= B * A` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L51_FD_FAMI THEN
      EXISTS_TAC `p51_odom rho` THEN
      ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN; NS_P55L51_FAM_FCONT]];
    MATCH_MP_TAC NS_T46P410A_FAM_FAMI THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN]]);;

let NS_T46P410A_JW_FXM = prove
 (`!rho B a m A k (Fm:real^1->complex->complex).
     &0 < B /\ p410a_jw rho B a m A Fm
     ==> p410a_jw rho B (SUC a) m ((B + &k + &1) * A) (p51_fX (p51_fM k Fm))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_T46P410A_JW_SUC] THEN
  SUBGOAL_THEN `&0 <= A /\ p51_fam B (p51_odom rho) (Fm:real^1->complex->complex) /\
                p410a_wb rho B 0 m A Fm` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p410a_jw rho B a m A (Fm:real^1->complex->complex)` THEN
    REWRITE_TAC[p410a_jw] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_0; REPLICATE; p51_DL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A / &(0 + k + 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_WB_MONO THEN EXISTS_TAC `B * A / &(0 + k + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_WB_DOWNK THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410A_WB_FX THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410A_WB_FM THEN ASM_SIMP_TAC[NS_P55L51_FAM_FCONT];
      SUBGOAL_THEN `&1 <= &(0 + k + 1)` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `A / &(0 + k + 1) <= A` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `B * A / &(0 + k + 1) <= B * A` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= &k * A` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
      UNDISCH_TAC `&0 <= A` THEN REAL_ARITH_TAC];
    MATCH_MP_TAC NS_T46P410A_JW_EQ THEN
    EXISTS_TAC `\X z. (Fm:real^1->complex->complex) X z +
                      (\w:complex. --Cx(&k)) z * p51_fM k Fm X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_JW_MONO THEN EXISTS_TAC `A + &k * A` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46P410A_JW_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_T46P410A_JW_COEF THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; NORM_NEG; COMPLEX_NORM_CX; NS_T46P410A_JW_FM;
                     REAL_ABS_NUM; REAL_LE_REFL; REAL_POS; ETA_AX];
        SUBGOAL_THEN `&0 <= B * A` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN BETA_TAC THEN
      MP_TAC(ISPECL [`B:real`; `p51_odom rho`; `k:num`; `Fm:real^1->complex->complex`;
                     `X:real^1`; `z:complex`] NS_P55L51_FD_XM) THEN
      ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN; NS_P55L51_FAM_FCONT] THEN
      DISCH_TAC THEN CONV_TAC COMPLEX_RING];
    MATCH_MP_TAC NS_T46P410A_FAM_FX THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410A_FAM_FM THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN]]);;

(* ------------------------------------------------------------------------- *)
(* Uniform jets over a parameter set P (constants independent of p in P).   *)
(* ------------------------------------------------------------------------- *)

let p410a_ujw = new_definition
 `p410a_ujw rho B a (P:A->bool) (Fs:A->real^1->complex->complex) <=>
    ?m A. !p. p IN P ==> p410a_jw rho B a m A (Fs p)`;;

(* Uniformly bounded holomorphic coefficients.                               *)
let p410a_ubd = new_definition
 `p410a_ubd rho (P:A->bool) (c:A->complex->complex) <=>
    ?cb. &0 <= cb /\
         !p. p IN P ==> c p holomorphic_on p51_odom rho /\
                        !w. w IN p51_odom rho ==> norm(c p w) <= cb`;;

let NS_T46P410A_UBD_CONST = prove
 (`!rho (P:A->bool) k. p410a_ubd rho P (\p:A z:complex. k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410a_ubd; HOLOMORPHIC_ON_CONST] THEN
  EXISTS_TAC `norm(k:complex)` THEN REWRITE_TAC[NORM_POS_LE; REAL_LE_REFL]);;

let NS_T46P410A_UJW_EQ = prove
 (`!rho B a (P:A->bool) (F1:A->real^1->complex->complex) F2.
     p410a_ujw rho B a P F1 /\
     (!p X z. p IN P /\ X IN interval[vec 0,lift B] /\ z IN p51_odom rho ==> F1 p X z = F2 p X z)
     ==> p410a_ujw rho B a P F2`,
  REWRITE_TAC[p410a_ujw] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `A:real`] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410A_JW_EQ THEN EXISTS_TAC `(F1:A->real^1->complex->complex) p` THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410A_UJW_LE = prove
 (`!rho B a a' (P:A->bool) (Fs:A->real^1->complex->complex).
     p410a_ujw rho B a P Fs /\ a' <= a ==> p410a_ujw rho B a' P Fs`,
  REWRITE_TAC[p410a_ujw] THEN MESON_TAC[NS_T46P410A_JW_LE]);;

let NS_T46P410A_UJW_ADD = prove
 (`!rho B a (P:A->bool) (F1:A->real^1->complex->complex) F2.
     &0 < B /\ rho <= &1 /\ p410a_ujw rho B a P F1 /\ p410a_ujw rho B a P F2
     ==> p410a_ujw rho B a P (\p X z. F1 p X z + F2 p X z)`,
  REWRITE_TAC[p410a_ujw] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m + m':num`; `A + A':real`] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410A_JW_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_T46P410A_JW_UPM THEN ASM_MESON_TAC[LE_ADD; ADD_SYM]);;

let NS_T46P410A_UJW_SUB = prove
 (`!rho B a (P:A->bool) (F1:A->real^1->complex->complex) F2.
     &0 < B /\ rho <= &1 /\ p410a_ujw rho B a P F1 /\ p410a_ujw rho B a P F2
     ==> p410a_ujw rho B a P (\p X z. F1 p X z - F2 p X z)`,
  REWRITE_TAC[p410a_ujw] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m + m':num`; `A + A':real`] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410A_JW_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_T46P410A_JW_UPM THEN ASM_MESON_TAC[LE_ADD; ADD_SYM]);;

let NS_T46P410A_UJW_MUL = prove
 (`!rho B a (P:A->bool) (F1:A->real^1->complex->complex) F2.
     &0 < B /\ p410a_ujw rho B a P F1 /\ p410a_ujw rho B a P F2
     ==> p410a_ujw rho B a P (\p X z. F1 p X z * F2 p X z)`,
  REWRITE_TAC[p410a_ujw] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m + m':num`; `&2 pow a * A * A'`] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410A_JW_MUL THEN ASM_SIMP_TAC[ETA_AX]);;

let NS_T46P410A_UJW_CONST = prove
 (`!rho B a (P:A->bool) (c:A->complex->complex).
     &0 < B /\ p410a_ubd rho P c ==> p410a_ujw rho B a P (\p X z. c p z)`,
  REWRITE_TAC[p410a_ujw; p410a_ubd] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`0`; `cb:real`] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410A_JW_CONST THEN ASM_SIMP_TAC[ETA_AX]);;

let NS_T46P410A_UJW_XID = prove
 (`!rho B a (P:A->bool). &0 < B ==> p410a_ujw rho B a P (\p X z. Cx(drop X))`,
  REWRITE_TAC[p410a_ujw] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`0`; `B + &1`] THEN ASM_SIMP_TAC[NS_T46P410A_JW_XID]);;

let NS_T46P410A_UJW_FZ = prove
 (`!rho B a (P:A->bool) (Fs:A->real^1->complex->complex).
     &0 < B /\ p410a_ujw rho B a P Fs ==> p410a_ujw rho B a P (\p. p51_fZ (Fs p))`,
  REWRITE_TAC[p410a_ujw] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m + 1`; `&3 * &(m + 1) * A`] THEN
  ASM_SIMP_TAC[NS_T46P410A_JW_FZ]);;

let NS_T46P410A_UJW_FM = prove
 (`!rho B a k (P:A->bool) (Fs:A->real^1->complex->complex).
     &0 < B /\ p410a_ujw rho B a P Fs ==> p410a_ujw rho B a P (\p. p51_fM k (Fs p))`,
  REWRITE_TAC[p410a_ujw] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `A:real`] THEN ASM_SIMP_TAC[NS_T46P410A_JW_FM]);;

let NS_T46P410A_UJW_FAMI = prove
 (`!rho B a (P:A->bool) (Fs:A->real^1->complex->complex).
     &0 < B /\ p410a_ujw rho B a P Fs ==> p410a_ujw rho B (SUC a) P (\p. p51_famI (Fs p))`,
  REWRITE_TAC[p410a_ujw] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `(B + &1) * A`] THEN ASM_SIMP_TAC[NS_T46P410A_JW_FAMI]);;

let NS_T46P410A_UJW_FAMI0 = prove
 (`!rho B a (P:A->bool) (Fs:A->real^1->complex->complex).
     &0 < B /\ p410a_ujw rho B a P Fs ==> p410a_ujw rho B a P (\p. p51_famI (Fs p))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_UJW_LE THEN EXISTS_TAC `SUC a` THEN
  ASM_SIMP_TAC[NS_T46P410A_UJW_FAMI] THEN ARITH_TAC);;

let NS_T46P410A_UJW_FXM = prove
 (`!rho B a k (P:A->bool) (Fs:A->real^1->complex->complex).
     &0 < B /\ p410a_ujw rho B a P Fs
     ==> p410a_ujw rho B (SUC a) P (\p. p51_fX (p51_fM k (Fs p)))`,
  REWRITE_TAC[p410a_ujw] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `(B + &k + &1) * A`] THEN ASM_SIMP_TAC[NS_T46P410A_JW_FXM]);;

(* Closure tactic for goals p410a_ujw rho B a P F.                           *)
let NS_T46P410A_ETA3_CONV =
  TRY_CONV(ABS_CONV(ABS_CONV ETA_CONV THENC ETA_CONV));;

let NS_T46P410A_UJW_TAC (leaf:tactic) =
  let rules = [NS_T46P410A_UJW_ADD; NS_T46P410A_UJW_SUB; NS_T46P410A_UJW_MUL;
               NS_T46P410A_UJW_FZ; NS_T46P410A_UJW_FM; NS_T46P410A_UJW_FAMI0;
               NS_T46P410A_UJW_XID; NS_T46P410A_UJW_CONST] in
  REPEAT(CONV_TAC(RAND_CONV NS_T46P410A_ETA3_CONV) THEN
         FIRST [CONJ_TAC;
                ASM_REWRITE_TAC[NS_T46P410A_UBD_CONST] THEN NO_TAC;
                FIRST (map MATCH_MP_TAC rules);
                leaf]);;

(* ------------------------------------------------------------------------- *)
(* Jets of a solution S of the integral equations and of its normalized    *)
(* distance Dn to the order-0 profile, uniformly over a parameter set.      *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_JETS = prove
 (`!(kc:num->complex->complex) (P:A->bool) q eps r B cb
    (S:A->num->real^1->complex->complex) Dn A0.
     &0 < B /\ &0 < r /\ r <= &1 /\ &0 <= cb /\ &0 <= A0 /\
     (!j. kc j holomorphic_on p51_odom r) /\
     (!j w. w IN p51_odom r ==> norm(kc j w) <= cb) /\
     (!p. p IN P ==> q p holomorphic_on p51_odom r /\
                     (!w. w IN p51_odom r ==> norm(q p w) <= &1) /\
                     &0 < eps p /\ eps p <= &1) /\
     (!p i. p IN P /\ i <= 3
            ==> p51_fam B (p51_odom r) (S p i) /\ p51_fam B (p51_odom r) (Dn p i) /\
                p410a_wb r B 0 0 A0 (S p i) /\ p410a_wb r B 0 0 A0 (Dn p i)) /\
     (!p. p IN P ==> p410a_inteq kc (q p) (eps p) B r (S p)) /\
     (!p x0 w0. p IN P /\ x0 IN interval[vec 0,lift B] /\ w0 IN p51_odom r
        ==> Dn p 0 x0 w0 =
              p51_famI (p51_fM 1 (\X z. kc 0 z * Dn p 0 X z +
                                        Cx(&1 / &2) * p410a_R1 kc (eps p) (S p) X z)) x0 w0 /\
            Dn p 1 x0 w0 =
              p51_fX (p51_fM 1 (\X z. kc 0 z * Dn p 0 X z +
                                      Cx(&1 / &2) * p410a_R1 kc (eps p) (S p) X z)) x0 w0 /\
            Dn p 2 x0 w0 =
              p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) *
                                        p410a_R2 kc (q p) (eps p) (S p) X z)) x0 w0 /\
            Dn p 3 x0 w0 =
              p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) *
                                      p410a_R2 kc (q p) (eps p) (S p) X z)) x0 w0)
     ==> !a i. i <= 3 ==> p410a_ujw r B a P (\p. S p i) /\ p410a_ujw r B a P (\p. Dn p i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. p410a_ubd r (P:A->bool) (\p:A z. (kc:num->complex->complex) j z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[p410a_ubd] THEN EXISTS_TAC `cb:real` THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_ubd r (P:A->bool) (q:A->complex->complex)` ASSUME_TAC THENL
   [REWRITE_TAC[p410a_ubd] THEN EXISTS_TAC `&1` THEN ASM_SIMP_TAC[ETA_AX; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_ubd r (P:A->bool) (\p:A z:complex. Cx(eps p))` ASSUME_TAC THENL
   [REWRITE_TAC[p410a_ubd; HOLOMORPHIC_ON_CONST; COMPLEX_NORM_CX] THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[REAL_POS] THEN X_GEN_TAC `p:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A` o check (fun th ->
      can (find_term ((=) `eps:A->real`)) (concl th) && is_forall (concl th) &&
      not (can (find_term ((=) `S:A->num->real^1->complex->complex`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[p410a_ujw] THEN CONJ_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `A0:real`] THEN X_GEN_TAC `p:A` THEN DISCH_TAC THEN
    REWRITE_TAC[p410a_jw; LE; FORALL_UNWIND_THM2; REPLICATE; p51_DL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
    ASSUME_TAC(GEN `i:num` (DISCH `i <= 3` (CONJUNCT1(UNDISCH(SPEC `i:num` th))))) THEN
    ASSUME_TAC(GEN `i:num` (DISCH `i <= 3` (CONJUNCT2(UNDISCH(SPEC `i:num` th)))))) o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `p410a_ujw:real->real->num->(A->bool)->(A->real^1->complex->complex)->bool`)) (concl th))) THEN
  SUBGOAL_THEN
   `p410a_ujw r B a (P:A->bool) (\p. p410a_R1 kc (eps p) ((S:A->num->real^1->complex->complex) p)) /\
    p410a_ujw r B a P (\p. p410a_R2 kc ((q:A->complex->complex) p) (eps p) (S p))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\p:A. p410a_R1 kc (eps p) ((S:A->num->real^1->complex->complex) p)) =
      (\p X z. p410a_R1 kc (eps p) (S p) X z) /\
      (\p:A. p410a_R2 kc ((q:A->complex->complex) p) (eps p) (S p)) =
      (\p X z. p410a_R2 kc (q p) (eps p) (S p) X z)`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    REWRITE_TAC[p410a_R1; p410a_R2; p410a_Bu] THEN BETA_TAC THEN
    CONJ_TAC THEN NS_T46P410A_UJW_TAC (FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p410a_ujw r B a (P:A->bool)
      (\p X z. (kc:num->complex->complex) 0 z * (S:A->num->real^1->complex->complex) p 0 X z +
               Cx(&1 / &2) * (Cx(eps p) * p410a_R1 kc (eps p) (S p) X z)) /\
    p410a_ujw r B a P
      (\p X z. kc 0 z * (Dn:A->num->real^1->complex->complex) p 0 X z +
               Cx(&1 / &2) * p410a_R1 kc (eps p) (S p) X z) /\
    p410a_ujw r B a P
      (\p X z. Cx(&1 / &2) *
               (kc 14 z + Cx(eps p) * p410a_R2 kc ((q:A->complex->complex) p) (eps p) (S p) X z)) /\
    p410a_ujw r B a P
      (\p X z. Cx(&1 / &2) * p410a_R2 kc (q p) (eps p) (S p) X z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    NS_T46P410A_UJW_TAC (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
                         (FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC));
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46P410A_UJW_EQ THENL
   [EXISTS_TAC `\p:A X z. Cx(&1) +
      p51_famI (p51_fM 1 (\X z. (kc:num->complex->complex) 0 z *
                                (S:A->num->real^1->complex->complex) p 0 X z +
                                Cx(&1 / &2) * (Cx(eps p) * p410a_R1 kc (eps p) (S p) X z))) X z`;
    EXISTS_TAC `\p:A X z.
      p51_famI (p51_fM 1 (\X z. (kc:num->complex->complex) 0 z *
                                (Dn:A->num->real^1->complex->complex) p 0 X z +
                                Cx(&1 / &2) * p410a_R1 kc (eps p)
                                  ((S:A->num->real^1->complex->complex) p) X z)) X z`;
    EXISTS_TAC `\p:A X z.
      p51_fX (p51_fM 1 (\X z. (kc:num->complex->complex) 0 z *
                              (S:A->num->real^1->complex->complex) p 0 X z +
                              Cx(&1 / &2) * (Cx(eps p) * p410a_R1 kc (eps p) (S p) X z))) X z`;
    EXISTS_TAC `\p:A X z.
      p51_fX (p51_fM 1 (\X z. (kc:num->complex->complex) 0 z *
                              (Dn:A->num->real^1->complex->complex) p 0 X z +
                              Cx(&1 / &2) * p410a_R1 kc (eps p)
                                ((S:A->num->real^1->complex->complex) p) X z)) X z`;
    EXISTS_TAC `\p:A X z.
      p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) *
                 ((kc:num->complex->complex) 14 z +
                  Cx(eps p) * p410a_R2 kc ((q:A->complex->complex) p) (eps p)
                                ((S:A->num->real^1->complex->complex) p) X z))) X z`;
    EXISTS_TAC `\p:A X z.
      p51_famI (p51_fM 0 (\X z. Cx(&1 / &2) *
                 p410a_R2 (kc:num->complex->complex) ((q:A->complex->complex) p) (eps p)
                   ((S:A->num->real^1->complex->complex) p) X z)) X z`;
    EXISTS_TAC `\p:A X z.
      p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) *
                 ((kc:num->complex->complex) 14 z +
                  Cx(eps p) * p410a_R2 kc ((q:A->complex->complex) p) (eps p)
                                ((S:A->num->real^1->complex->complex) p) X z))) X z`;
    EXISTS_TAC `\p:A X z.
      p51_fX (p51_fM 0 (\X z. Cx(&1 / &2) *
                 p410a_R2 (kc:num->complex->complex) ((q:A->complex->complex) p) (eps p)
                   ((S:A->num->real^1->complex->complex) p) X z)) X z`] THEN
  (CONJ_TAC THENL
    [REPEAT(CONV_TAC(RAND_CONV NS_T46P410A_ETA3_CONV) THEN
            FIRST [CONJ_TAC; ASM_REWRITE_TAC[NS_T46P410A_UBD_CONST] THEN NO_TAC;
                   MATCH_MP_TAC NS_T46P410A_UJW_ADD; MATCH_MP_TAC NS_T46P410A_UJW_CONST;
                   MATCH_MP_TAC NS_T46P410A_UJW_FAMI; MATCH_MP_TAC NS_T46P410A_UJW_FXM;
                   MATCH_MP_TAC NS_T46P410A_UJW_FM; FIRST_ASSUM MATCH_ACCEPT_TAC]);
     ALL_TAC]) THEN
  (REPEAT STRIP_TAC THEN BETA_TAC THEN
   SUBGOAL_THEN `p410a_inteq kc ((q:A->complex->complex) p) (eps p) B r
                   ((S:A->num->real^1->complex->complex) p)` MP_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
   REWRITE_TAC[p410a_inteq] THEN DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`p:A`; `X:real^1`; `z:complex`] o check (fun th ->
     is_forall(concl th) && can (find_term ((=) `p51_fX:(real^1->complex->complex)->real^1->complex->complex`)) (concl th) &&
     can (find_term ((=) `Dn:A->num->real^1->complex->complex`)) (concl th))) THEN
   ASM_REWRITE_TAC[] THEN MESON_TAC[]));;

(* z-derivatives of a uniform jet: Cauchy estimates through the nest.        *)
let NS_T46P410A_UJW_DLZ = prove
 (`!rho B a (P:A->bool) (Fs:A->real^1->complex->complex).
     &0 < B /\ p410a_ujw rho B a P Fs
     ==> !n. ?m A. &0 <= A /\
                   !p. p IN P
                       ==> p51_fam B (p51_odom rho)
                             (p51_DL B (APPEND (REPLICATE n 2) (REPLICATE a 1)) (Fs p)) /\
                           p410a_wb rho B 0 m A
                             (p51_DL B (APPEND (REPLICATE n 2) (REPLICATE a 1)) (Fs p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` (X_CHOOSE_TAC `A:real`) o
                  REWRITE_RULE[p410a_ujw]) THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `abs A`] THEN REWRITE_TAC[REPLICATE; APPEND; REAL_ABS_POS] THEN
    X_GEN_TAC `p:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[p410a_jw] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FAM_DL THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
      MATCH_MP_TAC NS_T46P410A_WB_MONO THEN EXISTS_TAC `A:real` THEN
      ASM_SIMP_TAC[LE_REFL] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`m + 1`; `&3 * &(m + 1) * A`] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  X_GEN_TAC `p:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[REPLICATE; APPEND; p51_DL; ARITH_RULE `~(2 = 1)`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FAM_FZ THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
    MATCH_MP_TAC NS_T46P410A_WB_FZ THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_P55L51_FAM_FCONT) THEN SIMP_TAC[p51_fcont]]);;

(* Pointwise form at the real points and on cdom (rho / 2).                   *)
let NS_T46P410A_UJW_PT = prove
 (`!rho B a (P:A->bool) (Fs:A->real^1->complex->complex) n.
     &0 < B /\ &0 < rho /\ p410a_ujw rho B a P Fs
     ==> ?C. !p x w. p IN P /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom (rho / &2)
                     ==> norm(p51_DL B (APPEND (REPLICATE n 2) (REPLICATE a 1)) (Fs p) x w) <= C`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:real`; `B:real`; `a:num`; `P:A->bool`; `Fs:A->real^1->complex->complex`]
                NS_T46P410A_UJW_DLZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `A * &1 / (rho - rho / &2) pow m` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[p410a_wb] THEN
  DISCH_THEN(MP_TAC o SPECL [`rho / &2`; `x:real^1`; `w:complex`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[real_pow] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* Jets of the summed solution, uniformly in (q, eps) for 8 eps K B <= rho.   *)
let NS_T46P410A_SUM_JETS = prove
 (`!(kc:num->complex->complex) rho B cb M K (P:((complex->complex)#real)->bool).
     &1 <= B /\ &0 < rho /\ rho <= &1 /\ &0 <= cb /\ &0 <= M /\ &1 <= K /\
     (!j. kc j holomorphic_on p51_odom rho) /\
     (!j w. w IN p51_odom rho ==> norm(kc j w) <= cb) /\
     (!p. p IN P ==> FST p holomorphic_on p51_odom rho /\
                     (!w. w IN p51_odom rho ==> norm(FST p w) <= &1) /\
                     &0 < SND p /\ &8 * SND p * K * B / rho <= &1 /\
                     (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc (FST p))))
     ==> !a i. i <= 3
               ==> p410a_ujw (rho / &2) B a P
                     (\p. p410a_sv (SND p) (p410a_ord kc (FST p)) i) /\
                   p410a_ujw (rho / &2) B a P
                     (\p. p410a_dv (SND p) (p410a_ord kc (FST p)) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(complex->complex)#real.
      p IN P ==> p410a_hyp kc (FST p) rho B cb /\ &0 < SND p /\ SND p <= &1 /\
                 &4 * SND p * K * B / rho < &1 /\ &4 * SND p * K * B / rho <= &1 /\
                 (!k. p410a_wball rho B k (p410a_maj M K k) (p410a_ord kc (FST p)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(complex->complex)#real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(complex->complex)#real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[p410a_hyp] THEN
    SUBGOAL_THEN `&0 < SND(p:(complex->complex)#real) * K * B / rho` ASSUME_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LT_DIV) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= K * B / rho` ASSUME_TAC THENL
     [SUBGOAL_THEN `&1 <= B / rho` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&1 * &1 <= K * B / rho` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `SND(p:(complex->complex)#real) <= SND p * K * B / rho` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kc:num->complex->complex`; `P:((complex->complex)#real)->bool`;
                 `FST:(complex->complex)#real->complex->complex`;
                 `SND:(complex->complex)#real->real`;
                 `rho / &2`; `B:real`; `cb:real`;
                 `\p:(complex->complex)#real. p410a_sv (SND p) (p410a_ord kc (FST p))`;
                 `\p:(complex->complex)#real. p410a_dv (SND p) (p410a_ord kc (FST p))`;
                 `&2 * M * B + &4 * M * K * B pow 2 / rho * &1`] NS_T46P410A_JETS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `p51_odom (rho / &2) SUBSET p51_odom rho` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B pow 2 / rho` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * M * B + &4 * M * K * B pow 2 / rho * &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET];
    ASM SET_TAC[];
    X_GEN_TAC `p:(complex->complex)#real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(complex->complex)#real` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `p410a_hyp`)) (concl th))) THEN
    ASM_REWRITE_TAC[p410a_hyp] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET]; ASM SET_TAC[]];
    ALL_TAC;
    X_GEN_TAC `p:(complex->complex)#real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(complex->complex)#real` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `p410a_hyp`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_SUM_INTEQ THEN
    MAP_EVERY EXISTS_TAC [`cb:real`; `M:real`; `K:real`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(complex->complex)#real`; `x0:real^1`; `w0:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(complex->complex)#real` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `p410a_hyp`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_DV_INTEQ THEN
    MAP_EVERY EXISTS_TAC [`rho:real`; `B:real`; `cb:real`; `M:real`; `K:real`] THEN
    ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`p:(complex->complex)#real`; `i:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(complex->complex)#real` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `p410a_hyp`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`kc:num->complex->complex`; `FST(p:(complex->complex)#real)`; `rho:real`; `B:real`;
                `cb:real`; `M:real`; `K:real`; `SND(p:(complex->complex)#real)`] NS_T46P410A_SUM_FAM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m i. p51_fam B (p51_odom (rho / &2))
                        (p410a_ord kc (FST(p:(complex->complex)#real)) m i)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410a_hyp]) THEN
    MP_TAC(SPECL [`kc:num->complex->complex`; `FST(p:(complex->complex)#real)`; `B:real`;
                  `rho:real`; `cb:real`] NS_T46P410A_ORD_FAM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[NS_P55L51_FAM_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s X w. X IN interval[vec 0,lift B] /\ w IN p51_cdom s /\ &0 < s /\ s < rho / &2
                ==> norm(p410a_sv (SND p) (p410a_ord kc (FST(p:(complex->complex)#real))) i X w)
                      <= &2 * M * B /\
                    norm(p410a_sv (SND p) (p410a_ord kc (FST p)) i X w -
                         p410a_ord kc (FST p) 0 i X w) <= &4 * M * K * B pow 2 / rho * SND p`
  (LABEL_TAC "BD") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_SUM_BD THEN
    MAP_EVERY EXISTS_TAC [`cb:real`; `s:real`] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[p410a_dv] THEN
    NS_T46P410A_FAM_TAC [] (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
                            (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]));
    REWRITE_TAC[p410a_wb; real_pow; REAL_DIV_1; REAL_MUL_RID] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * M * B` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= b ==> a <= a + b`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[p410a_wb; real_pow; REAL_DIV_1; REAL_MUL_RID; p410a_dv] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * M * K * B pow 2 / rho` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `abs(inv(SND(p:(complex->complex)#real))) = inv(SND p)` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&4 * M * K * B pow 2 / rho =
                    inv(SND(p:(complex->complex)#real)) * (&4 * M * K * B pow 2 / rho * SND p)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < SND(p:(complex->complex)#real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC; ASM_MESON_TAC[]];
      MATCH_MP_TAC(REAL_ARITH `&0 <= a ==> b <= a + b`) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Fragment f9 (Prop B.2, part 9): from families to real profiles on the   *)
(* closed rectangle [0,c] x [-1,1].  Identities of all partial derivatives  *)
(* of a smooth profile with the family derivatives, first on the strip     *)
(* |eta| < 1 (ns_p55_l51 STRIP_LISTS) and then, by continuity, at |eta| = 1. *)
(* Uses the toolbox ns_t46_p410d.ml.                                        *)
(* ========================================================================= *)

needs "src/ns_t46_p410d.ml";;

let NS_T46P410A_CSTRIP_CLOSURE = prove
 (`!c. &0 < c
       ==> closure {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1} = ns_bp_cstrip (&0) c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46P410_CSTRIP_INTERVAL] THEN
  SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1} =
                interval(vector[&0; -- &1],vector[c; &1])` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSURE_OPEN_INTERVAL THEN
  REWRITE_TAC[INTERVAL_NE_EMPTY; DIMINDEX_2; FORALL_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

(* Continuity of a family evaluated at (lift(w$1), Cx(w$2)).                 *)
let NS_T46P410A_FCONT_W = prove
 (`!B O (G:real^1->complex->complex) S.
     p51_fcont B O G /\
     (!w:real^2. w IN S ==> lift(w$1) IN interval[vec 0,lift B] /\ Cx(w$2) IN O)
     ==> (\w:real^2. G (lift(w$1)) (Cx(w$2))) continuous_on S`,
  REWRITE_TAC[p51_fcont] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. (G:real^1->complex->complex) (lift(w$1)) (Cx(w$2))) =
                (\p:real^(1,2)finite_sum. G (fstcart p) (sndcart p)) o
                (\w:real^2. pastecart (lift(w$1)) (Cx(w$2)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN MATCH_MP_TAC LINEAR_PASTECART THEN
    REWRITE_TAC[LINEAR_LIFT_COMPONENT; NS_P55L51_CX2_LINEAR];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[vec 0:real^1,lift B] PCROSS (O:complex->bool)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS] THEN ASM_MESON_TAC[]]);;

let NS_T46P410A_CSTRIP_PTS = prove
 (`!B r c (w:real^2).
     &0 < r /\ c <= B /\ w IN ns_bp_cstrip (&0) c
     ==> lift(w$1) IN interval[vec 0,lift B] /\ Cx(w$2) IN p51_odom r`,
  REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; NS_T46P410A_IN_IB; LIFT_DROP] THEN
  REPEAT STRIP_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `(w:real^2)$2`] NS_P55L51_REAL_IN_DOM) THEN ASM_SIMP_TAC[]);;

(* All partial derivatives of a represented smooth profile on [0,c] x [-1,1]. *)
let NS_T46P410A_CLOSED_LISTS = prove
 (`!B r c d (Fm:real^1->complex->complex) (f:real^2->real^1) V.
     &0 < c /\ c < d /\ d <= B /\ &0 < r /\ p51_famr B (p51_odom r) Fm /\
     open V /\ smooth_map_on V f /\ ns_bp_cstrip (&0) d SUBSET V /\
     (!w:real^2. &0 < w$1 /\ w$1 < d /\ abs(w$2) < &1 ==> f w = p51_sl Fm w)
     ==> !l w. ALL (\i. i = 1 \/ i = 2) l /\ w IN ns_bp_cstrip (&0) c
               ==> iterated_partial l f w = lift(Re(p51_DL B l Fm (lift(w$1)) (Cx(w$2)))) /\
                   real(p51_DL B l Fm (lift(w$1)) (Cx(w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fam B (p51_odom r) (Fm:real^1->complex->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[p51_famr]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r`; `c:real`; `d:real`; `Fm:real^1->complex->complex`;
                 `f:real^2->real^1`] NS_P55L51_STRIP_LISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MP_TAC(SPECL [`r:real`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `V:real^2->bool` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `ns_bp_cstrip (&0) d SUBSET (V:real^2->bool)` THEN
      REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN MESON_TAC[REAL_LT_IMP_LE]];
    DISCH_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `w:real^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fcont B (p51_odom r) (p51_DL B l (Fm:real^1->complex->complex))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN MATCH_MP_TAC NS_P55L51_FAM_DL THEN
    ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. p51_DL B l (Fm:real^1->complex->complex) (lift(w$1)) (Cx(w$2)))
                continuous_on ns_bp_cstrip (&0) c` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_FCONT_W THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `p51_odom r`] THEN ASM_REWRITE_TAC[ETA_AX] THEN
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410A_CSTRIP_PTS THEN
    EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `w IN closure {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410A_CSTRIP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}
                           ==> w IN p51_strip c` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; p51_strip] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `iterated_partial l (f:real^2->real^1) continuous_on ns_bp_cstrip (&0) c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_cstrip (&0) d` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. lift(Re(p51_DL B l (Fm:real^1->complex->complex) (lift(w$1)) (Cx(w$2)))))
                continuous_on ns_bp_cstrip (&0) c` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. lift(Re(p51_DL B l (Fm:real^1->complex->complex) (lift(w$1)) (Cx(w$2))))) =
                  (\z. lift(Re z)) o (\w:real^2. p51_DL B l Fm (lift(w$1)) (Cx(w$2)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
    REWRITE_TAC[linear; RE_ADD; RE_MUL_CX; LIFT_ADD; LIFT_CMUL; COMPLEX_CMUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN closure {w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}
          ==> iterated_partial l (f:real^2->real^1) x =
              (\w:real^2. lift(Re(p51_DL B l (Fm:real^1->complex->complex) (lift(w$1)) (Cx(w$2))))) x`
    (fun th -> MP_TAC(SPEC `w:real^2` th) THEN ASM_REWRITE_TAC[]) THEN
    MATCH_MP_TAC(ISPECL [`iterated_partial l (f:real^2->real^1)`;
                         `\w:real^2. lift(Re(p51_DL B l (Fm:real^1->complex->complex)
                                               (lift(w$1)) (Cx(w$2))))`]
                        CONTINUOUS_AGREE_ON_CLOSURE) THEN
    ASM_SIMP_TAC[NS_T46P410A_CSTRIP_CLOSURE] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `x:real^2`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[real] THEN
  MP_TAC(ISPECL [`\w:real^2. lift(Im(p51_DL B l (Fm:real^1->complex->complex) (lift(w$1)) (Cx(w$2))))`;
                 `{w:real^2 | &0 < w$1 /\ w$1 < c /\ abs(w$2) < &1}`; `vec 0:real^1`]
                CONTINUOUS_CONSTANT_ON_CLOSURE) THEN
  ASM_SIMP_TAC[NS_T46P410A_CSTRIP_CLOSURE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(\w:real^2. lift(Im(p51_DL B l (Fm:real^1->complex->complex) (lift(w$1)) (Cx(w$2))))) =
                    (\z. lift(Im z)) o (\w:real^2. p51_DL B l Fm (lift(w$1)) (Cx(w$2)))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; IM_ADD; IM_MUL_CX; LIFT_ADD; LIFT_CMUL; COMPLEX_CMUL];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `x:real^2`]) THEN
      ASM_SIMP_TAC[real; LIFT_NUM]];
    DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN ASM_SIMP_TAC[GSYM LIFT_NUM; LIFT_EQ]]);;

(* ========================================================================= *)
(* Fragment f10 (Prop B.2, part 10): the coefficients kc of the normalized   *)
(* axis system (B.14)-(B.15) in Y = Lam X, the pressure weight q = (phi_s/C)^2 *)
(* and their holomorphy, bounds and realness.                               *)
(* ========================================================================= *)

(* kc 0 = -chi/2, kc 1 = (W + h(1 - 2 z U))/L, kc 2 = W/L, kc 3 = H/L,       *)
(* kc 4 = d zeta/L, kc 5 = 1/L, kc 6 = -2 h z/L, kc 7 = d/L, kc 8 = -2 D z,   *)
(* kc 9 = -d, kc 10 = (A(1 - 4 z U) + 4 d)/L, kc 11 = -4 A z/L, kc 12 = -2 z/L, *)
(* kc 13 = -2 A z/L, kc 14 = -Z/L  (D = 1/2 - h, A = 1/2 + h).               *)
let p410a_kcs = new_definition
 `p410a_kcs h j0 sg (G:complex->complex) (j:num) (z:complex) =
    if j = 0 then --(Cx(&1 / &2) * p410a_cchi h j0 sg z)
    else if j = 1 then inv(p410a_cL h z) *
                       (p410a_cW h j0 z + Cx h * (Cx(&1) - Cx(&2) * z * p410a_cU j0 z))
    else if j = 2 then inv(p410a_cL h z) * p410a_cW h j0 z
    else if j = 3 then inv(p410a_cL h z) * p410a_cH h j0 z
    else if j = 4 then inv(p410a_cL h z) * p410a_cd z * p410a_czeta h j0 sg z
    else if j = 5 then inv(p410a_cL h z)
    else if j = 6 then --(inv(p410a_cL h z) * Cx(&2 * h) * z)
    else if j = 7 then inv(p410a_cL h z) * p410a_cd z
    else if j = 8 then --(Cx(&2 * (&1 / &2 - h)) * z)
    else if j = 9 then --(p410a_cd z)
    else if j = 10 then inv(p410a_cL h z) *
                        (Cx(&1 / &2 + h) * (Cx(&1) - Cx(&4) * z * p410a_cU j0 z) +
                         Cx(&4) * p410a_cd z)
    else if j = 11 then --(inv(p410a_cL h z) * Cx(&4 * (&1 / &2 + h)) * z)
    else if j = 12 then --(inv(p410a_cL h z) * Cx(&2) * z)
    else if j = 13 then --(inv(p410a_cL h z) * Cx(&2 * (&1 / &2 + h)) * z)
    else if j = 14 then --(p410a_cZ h j0 G z * inv(p410a_cL h z))
    else Cx(&0)`;;

let NS_T46P410A_KCS_CASES = prove
 (`!j. j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/
       j = 9 \/ j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/
       (~(j = 0) /\ ~(j = 1) /\ ~(j = 2) /\ ~(j = 3) /\ ~(j = 4) /\ ~(j = 5) /\ ~(j = 6) /\
        ~(j = 7) /\ ~(j = 8) /\ ~(j = 9) /\ ~(j = 10) /\ ~(j = 11) /\ ~(j = 12) /\
        ~(j = 13) /\ ~(j = 14))`,
  GEN_TAC THEN
  MAP_EVERY (fun n -> ASM_CASES_TAC (mk_eq(`j:num`, mk_small_numeral n)) THEN ASM_REWRITE_TAC[])
            (0--14));;

let NS_T46P410A_KCS_TAC (tac:tactic) =
  GEN_TAC THEN
  SUBGOAL_THEN `p410a_kcs h j0 sg (G:complex->complex) j = \z. p410a_kcs h j0 sg G j z`
  SUBST1_TAC THENL [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(SPEC `j:num` NS_T46P410A_KCS_CASES) THEN
  ASM_REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN tac;;

let NS_T46P410A_KCS_HOLO = prove
 (`!h j0 sg (G:complex->complex) Om r.
     open Om /\ G holomorphic_on Om /\ p51_cdom (&4 * r) SUBSET Om /\ &0 < r /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z))
     ==> !j. p410a_kcs h j0 sg G j holomorphic_on p51_odom (&4 * r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`; `r:real`]
               NS_T46P410A_COEF_HOLO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `p51_odom (&4 * r)`] NS_T46P410A_POLY_HOLO) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN p51_odom (&4 * r) ==> ~(p410a_cL h z = Cx(&0))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check (fun th -> is_forall(concl th) &&
      can (find_term (aconv `p410a_cL h`)) (concl th) &&
      can (find_term (aconv `p51_cdom (&4 * r)`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[NS_P55L51_ODOM_CDOM; SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  NS_T46P410A_KCS_TAC NS_T46P410A_HOLO_TAC);;

let NS_T46P410A_KCS_REAL = prove
 (`!h j0 sg (G:complex->complex) (Pi0:real->real) Om.
     open Om /\ G holomorphic_on Om /\ (!s. abs s <= &1 ==> Cx s IN Om) /\
     (!s. abs s <= &1 ==> G(Cx s) = Cx(Pi0 s))
     ==> !j t. abs t < &1 ==> real(p410a_kcs h j0 sg G j (Cx t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `G:complex->complex`; `Pi0:real->real`; `Om:complex->bool`;
                `t:real`] NS_T46P410A_CZ_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(SPEC `j:num` NS_T46P410A_KCS_CASES) THEN
  ASM_REWRITE_TAC[p410a_kcs; NS_T46P410A_CREAL; NS_T46P410A_CW_REAL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM CX_ADD; GSYM CX_SUB; GSYM CX_MUL; GSYM CX_NEG; GSYM CX_INV; REAL_CX]);;

(* Bounds of finitely many functions, and of holomorphic functions on compacts. *)
let NS_T46P410A_FIN_BOUND = prove
 (`!n (f:num->complex->complex) S.
     (!j. j <= n ==> ?b. !w. w IN S ==> norm(f j w) <= b)
     ==> ?cb. &0 <= cb /\ !j w. j <= n /\ w IN S ==> norm(f j w) <= cb`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `abs b` THEN
    REWRITE_TAC[REAL_ABS_POS; LE] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:num->complex->complex`; `S:complex->bool`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ARITH_RULE `j <= n ==> j <= SUC n`]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `max c (abs b)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `w:complex`]) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

let NS_T46P410A_HOLO_BOUND = prove
 (`!(f:complex->complex) s t.
     f holomorphic_on s /\ compact t /\ t SUBSET s ==> ?b. !w. w IN t ==> norm(f w) <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bounded(IMAGE (f:complex->complex) t)` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `s:complex->bool` THEN ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
    REWRITE_TAC[bounded; FORALL_IN_IMAGE]]);;

let NS_T46P410A_KCS_BOUND = prove
 (`!h j0 sg (G:complex->complex) Om r.
     open Om /\ G holomorphic_on Om /\ p51_cdom (&4 * r) SUBSET Om /\ &0 < r /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z))
     ==> ?cb. &0 <= cb /\
              !j w. w IN p51_odom (&2 * r) ==> norm(p410a_kcs h j0 sg G j w) <= cb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`; `r:real`]
               NS_T46P410A_KCS_HOLO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`14`; `p410a_kcs h j0 sg (G:complex->complex)`; `p51_cdom (&2 * r)`]
                NS_T46P410A_FIN_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410A_HOLO_BOUND THEN
    EXISTS_TAC `p51_odom (&4 * r)` THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_CDOM_COMPACT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_P55L51_CDOM_ODOM THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cb:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`j:num`; `w:complex`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `j <= 14` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `&2 * r` NS_P55L51_ODOM_CDOM) THEN ASM SET_TAC[];
    SUBGOAL_THEN `p410a_kcs h j0 sg (G:complex->complex) j w = Cx(&0)` SUBST1_TAC THENL
     [REWRITE_TAC[p410a_kcs] THEN
      SUBGOAL_THEN `~(j = 0) /\ ~(j = 1) /\ ~(j = 2) /\ ~(j = 3) /\ ~(j = 4) /\ ~(j = 5) /\
                    ~(j = 6) /\ ~(j = 7) /\ ~(j = 8) /\ ~(j = 9) /\ ~(j = 10) /\
                    ~(j = 11) /\ ~(j = 12) /\ ~(j = 13) /\ ~(j = 14)` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[COMPLEX_NORM_0]]]);;

(* The pressure weight q = (phi_s / C)^2.                                     *)
let p410a_qf = new_definition
 `p410a_qf h j0 sg Lam C (z:complex) = (Cx(inv C) * p410a_cphis h j0 sg Lam z) pow 2`;;

let NS_T46P410A_QF_REAL = prove
 (`!h j0 sg Lam C t. &0 < sg
     ==> p410a_qf h j0 sg Lam C (Cx t) = Cx((inv C * p410_phis h j0 sg Lam t) pow 2)`,
  SIMP_TAC[p410a_qf; NS_T46P410A_CPHIS_REAL; GSYM CX_MUL; GSYM CX_POW]);;

let NS_T46P410A_QF_HOLO = prove
 (`!h j0 sg (G:complex->complex) Om r Lam C.
     open Om /\ G holomorphic_on Om /\ p51_cdom (&4 * r) SUBSET Om /\ &0 < r /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z))
     ==> p410a_qf h j0 sg Lam C holomorphic_on p51_odom (&4 * r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`; `r:real`]
               NS_T46P410A_COEF_HOLO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410a_qf h j0 sg Lam C = \z. (Cx(inv C) * p410a_cphis h j0 sg Lam z) pow 2`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p410a_qf]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX]);;

let NS_T46P410A_QF_C0 = prove
 (`!h j0 sg (G:complex->complex) Om r Lam.
     open Om /\ G holomorphic_on Om /\ p51_cdom (&4 * r) SUBSET Om /\ &0 < r /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z))
     ==> ?C0. &0 < C0 /\
              !C w. C0 <= C /\ w IN p51_odom (&2 * r) ==> norm(p410a_qf h j0 sg Lam C w) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`; `r:real`]
               NS_T46P410A_COEF_HOLO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  MP_TAC(ISPECL [`p410a_cphis h j0 sg Lam`; `p51_odom (&4 * r)`; `p51_cdom (&2 * r)`]
                NS_T46P410A_HOLO_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_CDOM_COMPACT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_P55L51_CDOM_ODOM THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC `b:real`)] THEN
  EXISTS_TAC `abs b + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`C:real`; `w:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm(p410a_cphis h j0 sg Lam w) <= b` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MP_TAC(SPEC `&2 * r` NS_P55L51_ODOM_CDOM) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p410a_qf; COMPLEX_NORM_POW; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `abs(inv C) * norm(p410a_cphis h j0 sg Lam w) <= &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < C ==> abs C = C`] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 = &1 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE]);;

(* ========================================================================= *)
(* Fragment f11 (Prop B.2, part 11): the approximation (B.13).  The order-0 *)
(* profiles on the real axis are f0(Y chi) and -Y Z_s / (2 L); the distance *)
(* of the summed solution to them is eps Dn, whose jets are uniformly       *)
(* bounded; all partial derivatives of the real differences are reduced to  *)
(* the canonical order (d_eta^m d_Y^a) and bounded through the families.     *)
(* ========================================================================= *)

let NS_T46P410A_FM_CONST = prove
 (`!k (c:complex->complex) x z.
     p51_fM k (\X:real^1 z. c z) x z = Cx(&1 / &(k + 1)) * c z`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`k:num`; `0`; `c:complex->complex`; `x:real^1`; `z:complex`]
               NS_T46P410A_FM_MONO) THEN
  REWRITE_TAC[real_pow; COMPLEX_MUL_LID; ADD_CLAUSES; ETA_AX]);;

(* The order-0 profiles on the real axis.                                    *)
let NS_T46P410A_R0_ONE_REAL = prove
 (`!(c:complex->complex) X t a.
     c (Cx t) = Cx(--(a / &2))
     ==> p410a_R0 c (\X z. Cx(&1)) X (Cx t) = Cx(p410_f0(drop X * a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_R0; NS_T46P410A_TN_ONE] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
  SUBGOAL_THEN
   `(\n. Cx(drop X pow n / (&(FACT n) * &(FACT(n + 1)))) * Cx(--(a / &2)) pow n) =
    Cx o (\n. (--((drop X * a) / &2)) pow n / (&(FACT n) * &(FACT(n + 1))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; GSYM CX_POW; GSYM CX_MUL; CX_INJ] THEN GEN_TAC THEN
    REWRITE_TAC[REAL_ARITH `--((x * a) / &2) = x * --(a / &2)`; REAL_POW_MUL] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_SUMS_COMPLEX; NS_T46P410D_F0_SUMS]]);;

let NS_T46P410A_ORD0_REAL = prove
 (`!h j0 sg (G:complex->complex) (Pi0:real->real) Om q X t.
     open Om /\ G holomorphic_on Om /\ (!s. abs s <= &1 ==> Cx s IN Om) /\
     (!s. abs s <= &1 ==> G(Cx s) = Cx(Pi0 s)) /\ abs t < &1 /\ &0 <= h /\ h < &1 / &100
     ==> p410a_ord (p410a_kcs h j0 sg G) q 0 0 X (Cx t) =
           Cx(p410_f0(drop X * p410_chi h j0 sg t)) /\
         p410a_ord (p410a_kcs h j0 sg G) q 0 2 X (Cx t) =
           Cx(--(drop X * p410_Zs h j0 Pi0 t / (&2 * ns_Lh h t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p410a_kcs h j0 sg (G:complex->complex)`; `q:complex->complex`]
               NS_T46P410A_ORD0) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410A_R0_ONE_REAL THEN
    REWRITE_TAC[p410a_kcs; NS_T46P410A_CREAL] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `G:complex->complex`; `Pi0:real->real`; `Om:complex->bool`;
                `t:real`] NS_T46P410A_CZ_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[p51_famI; p51_fX; NS_T46P410A_FM_CONST] THEN
  SUBGOAL_THEN `p51_fM 0 (\x z. Cx(&1 / &(0 + 1)) *
                               (Cx(&1 / &2) * p410a_kcs h j0 sg (G:complex->complex) 14 z)) X (Cx t) =
                Cx(&1 / &(0 + 1)) * (Cx(&1 / &(0 + 1)) * (Cx(&1 / &2) * p410a_kcs h j0 sg G 14 (Cx t)))`
  MP_TAC THENL
   [REWRITE_TAC[NS_T46P410A_FM_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_fM 0 (\X:real^1 z:complex. Cx(&1 / &2) * p410a_kcs h j0 sg (G:complex->complex) 14 z) =
                (\x z. Cx(&1 / &(0 + 1)) * (Cx(&1 / &2) * p410a_kcs h j0 sg G 14 z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_T46P410A_FM_CONST]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[p410a_kcs; NS_T46P410A_CREAL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_INV; CX_INJ] THEN
  SUBGOAL_THEN `~(ns_Lh h t = &0)` MP_TAC THENL
   [ALL_TAC; CONV_TAC REAL_FIELD] THEN
  REWRITE_TAC[ns_Lh] THEN
  SUBGOAL_THEN `t pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `h * t pow 2 <= h` MP_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* Constant multiples commute with all family derivatives.                    *)
let NS_T46P410A_DL_SCAL = prove
 (`!l B O c (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O Fm
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_DL B l (\X z. c * Fm X z) X z = c * p51_DL B l Fm X z`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[p51_DL]; ALL_TAC] THEN
  REWRITE_TAC[p51_DL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`B:real`; `O:complex->bool`; `c:complex`;
                                `Fm:real^1->complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fam B O (p51_DL B t (Fm:real^1->complex->complex))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FAM_DL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B O (\X:real^1 z:complex. c:complex)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\z:complex. c:complex`] NS_P55L51_FAM_CONST) THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fD B (\X z. (\X:real^1 z:complex. c:complex) X z *
                                p51_DL B t (Fm:real^1->complex->complex) X z) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\X:real^1 z:complex. c:complex`;
                   `p51_DL B t (Fm:real^1->complex->complex)`; `X:real^1`; `z:complex`]
                  NS_P55L51_FD_MUL) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_C1] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`B:real`; `\z:complex. c:complex`; `X:real^1`; `z:complex`] NS_P55L51_FD_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fZ (\X z. (\X:real^1 z:complex. c:complex) X z *
                              p51_DL B t (Fm:real^1->complex->complex) X z) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FZ_CONG THEN EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\X:real^1 z:complex. c:complex`;
                   `p51_DL B t (Fm:real^1->complex->complex)`; `X:real^1`; `z:complex`]
                  NS_P55L51_FZ_MUL) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_P55L51_FZ_CONST; COMPLEX_DERIVATIVE_CONST] THEN CONV_TAC COMPLEX_RING]);;

(* Canonical order of partial derivatives in the plane.                      *)
let NS_T46P410A_FILTER12 = prove
 (`!l. ALL (\i. i = 1 \/ i = 2) l ==> FILTER (\j. ~(j = 1)) l = FILTER (\j. j = 2) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_CANON12 = prove
 (`!V (g:real^2->real^1) l w.
     open V /\ smooth_map_on V g /\ ALL (\i. i = 1 \/ i = 2) l /\ w IN V
     ==> iterated_partial l g w =
         iterated_partial (APPEND (REPLICATE (LENGTH(FILTER (\j. j = 2) l)) 2)
                                  (REPLICATE (LENGTH(FILTER (\j. j = 1) l)) 1)) g w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`; `1`] TEXT_ITERATED_PARTIAL_CANON) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ALL (\i. i = 1 \/ i = 2) l` THEN MATCH_MP_TAC MONO_ALL THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NS_T46P410A_FILTER12] THEN
  ONCE_REWRITE_TAC[TEXT_FILTER_EQ_REPLICATE] THEN REWRITE_TAC[LENGTH_REPLICATE]);;

(* Smoothness of the comparison profiles.                                    *)
let NS_T46P410A_DERIV_SMOOTH = prove
 (`!(f:real->real) O. open O /\ smooth_map_on O (lift o f o drop)
     ==> smooth_map_on O (lift o real_derivative f o drop)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `partial_derivative 1 (lift o f o drop)` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f has_real_derivative real_derivative f (drop x)) (atreal (drop x))` ASSUME_TAC THENL
   [REWRITE_TAC[HAS_REAL_DERIVATIVE_DIFFERENTIABLE; REAL_DIFFERENTIABLE_AT] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_SIMP_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:real->real`; `real_derivative f (drop x)`; `drop x`] NS_T46P410A_PD1_REAL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; o_DEF]);;

let NS_T46P410A_CHI_SMOOTH = prove
 (`!h j0 sg. &0 < sg ==> smooth_map_on (:real^1) (lift o p410_chi h j0 sg o drop)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[o_DEF; p410_chi; p410_Hs; ns_dd; p410_Us; drop] THEN
  ASSUME_TAC(INST_TYPE [`:1`,`:N`] OPEN_UNIV) THEN
  MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_REWRITE_TAC[IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [NS_T46P410_SMOOTH_LIFT_TAC;
    NS_T46P410_SMOOTH_LIFT_TAC;
    X_GEN_TAC `x:real^1` THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> ~(a + b = &0)`) THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_POW_LT]]);;

let NS_T46P410A_F0CHI_SMOOTH = prove
 (`!h j0 sg. &0 < sg
     ==> smooth_map_on (:real^2) (\w. lift(p410_f0(w$1 * p410_chi h j0 sg (w$2))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. lift(p410_f0(w$1 * p410_chi h j0 sg (w$2)))) =
                (lift o p410_f0 o drop) o (\w:real^2. lift(w$1 * p410_chi h j0 sg (w$2)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_T46P410D_F0_SMOOTH] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_COORD] THEN
  MP_TAC(ISPECL [`p410_chi h j0 sg`; `(:real^1)`] NS_T46P410_LIFT_COMP_SMOOTH) THEN
  ASM_SIMP_TAC[NS_T46P410A_CHI_SMOOTH; OPEN_UNIV; IN_UNIV; UNIV_GSPEC] THEN
  DISCH_TAC THEN SIMP_TAC[NS_T46P410_SL_COORD; OPEN_UNIV]);;

let NS_T46P410A_ZS_SMOOTH = prove
 (`!h j0 (Pi0:real->real) O.
     &0 <= h /\ h < &1 / &100 /\ open O /\ smooth_map_on O (lift o Pi0 o drop)
     ==> open {w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2} /\
         smooth_map_on {w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2}
           (\w. lift(w$1 * p410_Zs h j0 Pi0 (w$2) / (&2 * ns_Lh h (w$2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `O' = O INTER ball(vec 0:real^1,&2)` THEN
  SUBGOAL_THEN `open (O':real^1->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O'" THEN ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL]; ALL_TAC] THEN
  SUBGOAL_THEN `{w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2} = {w:real^2 | lift(w$2) IN O'}`
  SUBST1_TAC THENL
   [EXPAND_TAC "O'" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; IN_BALL_0; NORM_LIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on O' (lift o Pi0 o drop) /\
                smooth_map_on O' (lift o real_derivative Pi0 o drop)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `O:real^1->bool` THEN
    (CONJ_TAC THENL [EXPAND_TAC "O'" THEN SET_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[NS_T46P410A_DERIV_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on O' (lift o (\e. p410_Zs h j0 Pi0 e / (&2 * ns_Lh h e)) o drop)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[o_DEF; drop]) THEN
    REWRITE_TAC[o_DEF; p410_Zs; p410_Hs; ns_Lh; ns_dd; p410_Us; drop] THEN
    MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [NS_T46P410_SMOOTH_LIFT_TAC;
      NS_T46P410_SMOOTH_LIFT_TAC;
      X_GEN_TAC `x:real^1` THEN EXPAND_TAC "O'" THEN
      REWRITE_TAC[IN_INTER; IN_BALL_0; NORM_REAL; GSYM drop] THEN STRIP_TAC THEN
      SUBGOAL_THEN `drop(x:real^1) pow 2 <= &4` ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
        SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `h * drop(x:real^1) pow 2 <= h * &4` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\e. p410_Zs h j0 Pi0 e / (&2 * ns_Lh h e)`; `O':real^1->bool`]
                NS_T46P410_LIFT_COMP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\w:real^2. lift(w$1 * p410_Zs h j0 Pi0 (w$2) / (&2 * ns_Lh h (w$2)))) =
                (\w. lift(w$1 * (\e. p410_Zs h j0 Pi0 e / (&2 * ns_Lh h e)) (w$2)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_SIMP_TAC[NS_T46P410_SL_COORD]);;

(* (B.13) for one comparison: a smooth real profile represented on the open *)
(* strip by eps D, D with uniformly bounded canonical jets.                  *)
let NS_T46P410A_B13_ONE = prove
 (`!B r1 d (D:real^1->complex->complex) eps (g:real^2->real^1) V (Cb:num->num->real).
     &41 / &10 < d /\ d <= B /\ &0 < r1 /\ &0 < eps /\
     p51_famr B (p51_odom r1) D /\ open V /\ smooth_map_on V g /\
     ns_bp_cstrip (&0) d SUBSET V /\
     (!w:real^2. &0 < w$1 /\ w$1 < d /\ abs(w$2) < &1
                 ==> g w = p51_sl (\X z. Cx eps * D X z) w) /\
     (!a m x w. x IN interval[vec 0,lift B] /\ w IN p51_cdom (r1 / &2)
                ==> norm(p51_DL B (APPEND (REPLICATE m 2) (REPLICATE a 1)) D x w) <= Cb a m)
     ==> !l Y eta. ALL (\i. i = 1 \/ i = 2) l /\ &0 <= Y /\ Y <= &41 / &10 /\ abs eta <= &1
                   ==> abs(drop(iterated_partial l g (vector[Y; eta]))) <=
                       eps * Cb (LENGTH(FILTER (\j. j = 1) l)) (LENGTH(FILTER (\j. j = 2) l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B (p51_odom r1) (D:real^1->complex->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[p51_famr]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_famr B (p51_odom r1) (\X z. Cx eps * (D:real^1->complex->complex) X z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[p51_famr] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FAM_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MP_TAC(ISPECL [`B:real`; `p51_odom r1`; `\z:complex. Cx eps`] NS_P55L51_FAM_CONST) THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
      MATCH_MP_TAC NS_P55L51_RR_MUL THEN REWRITE_TAC[NS_P55L51_RR_CX; ETA_AX] THEN
      ASM_MESON_TAC[p51_famr]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `r1:real`; `&41 / &10`; `d:real`;
                 `\X z. Cx eps * (D:real^1->complex->complex) X z`; `g:real^2->real^1`;
                 `V:real^2->bool`] NS_T46P410A_CLOSED_LISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `Y:real`; `eta:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `m = LENGTH(FILTER (\j. j = 2) (l:num list))` THEN
  ABBREV_TAC `a = LENGTH(FILTER (\j. j = 1) (l:num list))` THEN
  SUBGOAL_THEN `vector[Y; eta]:real^2 IN ns_bp_cstrip (&0) (&41 / &10)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_T46P410_IN_CSTRIP]; ALL_TAC] THEN
  SUBGOAL_THEN `vector[Y; eta]:real^2 IN V` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_cstrip (&0) d SUBSET (V:real^2->bool)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`; `l:num list`; `vector[Y; eta]:real^2`]
                NS_T46P410A_CANON12) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND (REPLICATE m 2) (REPLICATE a 1)`; `vector[Y; eta]:real^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THEN MATCH_MP_TAC TEXT_ALL_REPLICATE THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[LIFT_DROP; VECTOR_2] THEN
  SUBGOAL_THEN `lift Y IN interval[vec 0,lift B] /\ Cx eta IN p51_odom r1 /\
                Cx eta IN p51_cdom (r1 / &2)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46P410A_IN_IB; LIFT_DROP] THEN
    MP_TAC(SPECL [`r1:real`; `eta:real`] NS_P55L51_REAL_IN_DOM) THEN
    MP_TAC(SPECL [`r1 / &2`; `eta:real`] NS_P55L51_REAL_IN_DOM) THEN
    ASM_SIMP_TAC[REAL_HALF] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`APPEND (REPLICATE m 2) (REPLICATE a 1)`; `B:real`; `p51_odom r1`; `Cx eps`;
                 `D:real^1->complex->complex`] NS_T46P410A_DL_SCAL) THEN
  ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
  DISCH_THEN(MP_TAC o SPECL [`lift Y`; `Cx eta`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RE_MUL_CX; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs eps = eps` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(p51_DL B (APPEND (REPLICATE m 2) (REPLICATE a 1)) (D:real^1->complex->complex)
                   (lift Y) (Cx eta))` THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f12 (Prop B.2, part 12): the radial ODEs of a solution of the   *)
(* integral equations, the scaled families of the profile (B.12) and their  *)
(* derivatives.                                                              *)
(* ========================================================================= *)

(* x d_x M_k G + (k + 1) M_k G = G.                                           *)
let NS_T46P410A_XFD_FM = prove
 (`!B O k (Gm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fam B O Gm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> Cx(drop X) * p51_fD B (p51_fM k Gm) X z + Cx(&(k + 1)) * p51_fM k Gm X z = Gm X z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `k:num`; `Gm:real^1->complex->complex`;
                 `X:real^1`; `z:complex`] NS_P55L51_FD_XM) THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN
  SUBGOAL_THEN `p51_fX (p51_fM k (Gm:real^1->complex->complex)) =
                (\X z. (\X:real^1 z:complex. Cx(drop X)) X z * p51_fM k Gm X z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p51_fX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\X:real^1 z:complex. Cx(drop X)`;
                 `p51_fM k (Gm:real^1->complex->complex)`; `X:real^1`; `z:complex`]
                NS_P55L51_FD_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55L51_FAM_C1; NS_P55L51_FAM_XID; NS_T46P410A_FAM_FM]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[NS_P55L51_FD_XID] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

(* The radial ODEs of a solution of the integral equations.                  *)
let NS_T46P410A_INTEQ_ODE = prove
 (`!(kc:num->complex->complex) q eps B r (S:num->real^1->complex->complex) y w.
     &0 < B /\ &0 < r /\ (!i. kc i holomorphic_on p51_odom r) /\ q holomorphic_on p51_odom r /\
     (!i. i <= 3 ==> p51_fam B (p51_odom r) (S i)) /\ p410a_inteq kc q eps B r S /\
     y IN interval[vec 0,lift B] /\ w IN p51_odom r
     ==> S 1 y w = Cx(drop y) * p51_fD B (S 0) y w /\
         S 3 y w = Cx(drop y) * p51_fD B (S 2) y w /\
         Cx(drop y) * p51_fD B (p51_fD B (S 0)) y w + Cx(&2) * p51_fD B (S 0) y w =
           kc 0 w * S 0 y w + Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps S y w) /\
         Cx(drop y) * p51_fD B (p51_fD B (S 2)) y w + p51_fD B (S 2) y w =
           Cx(&1 / &2) * (kc 14 w + Cx eps * p410a_R2 kc q eps S y w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  MP_TAC(SPECL [`0`; `kc:num->complex->complex`; `q:complex->complex`; `eps:real`; `B:real`;
                `p51_odom r`; `S:num->real^1->complex->complex`] NS_T46P410A_FC_R12) THEN
  SUBGOAL_THEN `!j. p51_fC j B (p51_odom r) (p410a_R1 kc eps (S:num->real^1->complex->complex)) /\
                    p51_fC j B (p51_odom r) (p410a_R2 kc q eps S)` MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46P410A_FC_R12 THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[p51_fam];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM p51_fam; FORALL_AND_THM] THEN STRIP_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `G1 = \X z. (kc:num->complex->complex) 0 z * S 0 X z +
                         Cx(&1 / &2) * (Cx eps * p410a_R1 kc eps (S:num->real^1->complex->complex) X z)` THEN
  ABBREV_TAC `G2 = \X z. Cx(&1 / &2) *
                         ((kc:num->complex->complex) 14 z + Cx eps * p410a_R2 kc q eps (S:num->real^1->complex->complex) X z)` THEN
  SUBGOAL_THEN `p51_fam B (p51_odom r) (G1:real^1->complex->complex) /\
                p51_fam B (p51_odom r) (G2:real^1->complex->complex)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G1"; "G2"] THEN CONJ_TAC THEN
    NS_T46P410A_FAM_TAC [] (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
                            (FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN interval[vec 0,lift B]
        ==> (S:num->real^1->complex->complex) 0 x w = Cx(&1) + p51_famI (p51_fM 1 G1) x w /\
            S 1 x w = p51_fX (p51_fM 1 G1) x w /\
            S 2 x w = p51_famI (p51_fM 0 G2) x w /\
            S 3 x w = p51_fX (p51_fM 0 G2) x w`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    UNDISCH_TAC `p410a_inteq kc q eps B r (S:num->real^1->complex->complex)` THEN
    REWRITE_TAC[p410a_inteq] THEN DISCH_THEN(MP_TAC o SPECL [`x:real^1`; `w:complex`]) THEN
    MAP_EVERY EXPAND_TAC ["G1"; "G2"] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN interval[vec 0,lift B]
                    ==> p51_fD B ((S:num->real^1->complex->complex) 0) x w = p51_fM 1 G1 x w /\
                        p51_fD B (S 2) x w = p51_fM 0 G2 x w`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `p51_fD B (\X z. (\X:real^1 z:complex. Cx(&1)) X z +
                                  p51_famI (p51_fM 1 (G1:real^1->complex->complex)) X z) x w` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`B:real`; `p51_odom r`; `\X:real^1 z:complex. Cx(&1)`;
                     `p51_famI (p51_fM 1 (G1:real^1->complex->complex))`; `x:real^1`; `w:complex`]
                    NS_P55L51_FD_ADD) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[NS_P55L51_FAM_C1; NS_T46P410A_FAM_FAMI; NS_T46P410A_FAM_FM] THEN
        MATCH_MP_TAC NS_P55L51_FAM_C1 THEN
        MP_TAC(ISPECL [`B:real`; `p51_odom r`; `\z:complex. Cx(&1)`] NS_P55L51_FAM_CONST) THEN
        ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`B:real`; `\z:complex. Cx(&1)`; `x:real^1`; `w:complex`] NS_P55L51_FD_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID] THEN
      MATCH_MP_TAC NS_P55L51_FD_FAMI THEN EXISTS_TAC `p51_odom r` THEN
      ASM_SIMP_TAC[NS_P55L51_FAM_FCONT; NS_T46P410A_FAM_FM];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `p51_fD B (p51_famI (p51_fM 0 (G2:real^1->complex->complex))) x w` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC NS_P55L51_FD_FAMI THEN EXISTS_TAC `p51_odom r` THEN
      ASM_SIMP_TAC[NS_P55L51_FAM_FCONT; NS_T46P410A_FAM_FM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fD B (p51_fD B ((S:num->real^1->complex->complex) 0)) y w =
                p51_fD B (p51_fM 1 G1) y w` (LABEL_TAC "DD0") THENL
   [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_fD B (p51_fD B ((S:num->real^1->complex->complex) 2)) y w =
                p51_fD B (p51_fM 0 G2) y w` (LABEL_TAC "DD2") THENL
   [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r`; `1`; `G1:real^1->complex->complex`;
                 `y:real^1`; `w:complex`] NS_T46P410A_XFD_FM) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(LABEL_TAC "X1") THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r`; `0`; `G2:real^1->complex->complex`;
                 `y:real^1`; `w:complex`] NS_T46P410A_XFD_FM) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(LABEL_TAC "X2") THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^1` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `p51_fM 0 (G2:real^1->complex->complex)`)) (concl th) &&
    not(can (find_term ((=) `p51_fX:(real^1->complex->complex)->real^1->complex->complex`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D0") (LABEL_TAC "D2")) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^1` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `p51_fX:(real^1->complex->complex)->real^1->complex->complex`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "S1" (CONJUNCT1(CONJUNCT2 th)) THEN
                       LABEL_TAC "S3" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "S1" SUBST1_TAC THEN USE_THEN "D0" SUBST1_TAC THEN REWRITE_TAC[p51_fX];
    USE_THEN "S3" SUBST1_TAC THEN USE_THEN "D2" SUBST1_TAC THEN REWRITE_TAC[p51_fX];
    USE_THEN "DD0" SUBST1_TAC THEN USE_THEN "D0" SUBST1_TAC THEN
    USE_THEN "X1" SUBST1_TAC THEN EXPAND_TAC "G1" THEN REWRITE_TAC[];
    USE_THEN "DD2" SUBST1_TAC THEN USE_THEN "D2" SUBST1_TAC THEN
    USE_THEN "X2" (SUBST1_TAC o REWRITE_RULE[COMPLEX_MUL_LID]) THEN
    EXPAND_TAC "G2" THEN REWRITE_TAC[]]);;
(* The algebra of the sfree equations, as a polynomial certificate (computed  *)
(* with sympy).                                                               *)
let NS_T46P410A_ALG_E1 = prove
 (`!(z:complex) (h:complex) (D:complex) (L:complex) (d:complex) (Us:complex) (chi:complex) (zeta:complex) (H:complex) (Lam:complex) (eps:complex) (c:complex) (dc:complex) (A0:complex) (A0Y:complex) (A0YY:complex) (A0z:complex) (A2:complex) (M2:complex) (M2z:complex) (Y:complex) (X:complex) (k0:complex) (k1:complex) (k2:complex) (k3:complex) (k4:complex) (k5:complex) (k6:complex) (k7:complex) (k8:complex) (k9:complex) (R1:complex).
     X = (Y) * (eps) /\
     dc = (Lam) * (c) * (zeta) /\
     ((Cx(&2)) * (A0Y)) + ((A0YY) * (Y)) = ((A0) * (k0)) + ((Cx(&1 / &2)) * (R1) * (eps)) /\
     R1 = (((((A0) * (A2) * (k4)) + ((A0) * (k1))) + ((A0Y) * (Y) * (k2))) + ((A0z) * (k3))) + ((eps) * ((((A0) * (A2) * (k6)) + ((A0z) * (A2) * (k7))) + ((k5) * ((A0) + ((A0Y) * (Y))) * (((M2) * (k8)) + ((M2z) * (k9)))))) /\
     k0 = (--Cx(&1)) * (Cx(&1 / &2)) * (chi) /\
     k8 = (--Cx(&1)) * (Cx(&2)) * (D) * (z) /\
     k9 = --(d) /\
     (L) * (k1) = ((((--Cx(&1)) * (Cx(&2)) * (D) * (Us) * (z)) - ((Cx(&4)) * (d))) + ((h) * (((--Cx(&1)) * (Cx(&2)) * (Us) * (z)) + (Cx(&1))))) + (Cx(&1)) /\
     (L) * (k2) = (((--Cx(&1)) * (Cx(&2)) * (D) * (Us) * (z)) - ((Cx(&4)) * (d))) + (Cx(&1)) /\
     (L) * (k3) = H /\
     (L) * (k4) = (d) * (zeta) /\
     (L) * (k5) = Cx(&1) /\
     (L) * (k6) = (--Cx(&1)) * (Cx(&2)) * (h) * (z) /\
     (L) * (k7) = d /\
     (H) * (zeta) = --((L) * (chi)) /\
     H = ((D) * (z)) + ((Us) * (d)) /\
     (Lam) * (eps) = Cx(&1)
     ==> --(Cx(&2) * L * (X * (c * Lam pow 2 * A0YY) + Cx(&2) * (c * Lam * A0Y))) =
         --((Cx(&1) - Cx(&2) * D * z * (Us + eps * M2) - d * (Cx(&4) + eps * M2z)) * (c * A0 + X * (c * Lam * A0Y))) - h * (Cx(&1) - Cx(&2) * z * (Us + eps * A2)) * (c * A0) - (D * z + d * (Us + eps * A2)) * (dc * A0 + c * A0z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(COMPLEX_RING `(--(Cx(&2) * L * (X * (c * Lam pow 2 * A0YY) + Cx(&2) * (c * Lam * A0Y)))) - (--((Cx(&1) - Cx(&2) * D * z * (Us + eps * M2) - d * (Cx(&4) + eps * M2z)) * (c * A0 + X * (c * Lam * A0Y))) - h * (Cx(&1) - Cx(&2) * z * (Us + eps * A2)) * (c * A0) - (D * z + d * (Us + eps * A2)) * (dc * A0 + c * A0z)) =
    (((((((--Cx(&1)) * (Cx(&2)) * (A0Y) * (D) * (Lam) * (M2) * (c) * (eps) * (z)) - ((Cx(&2)) * (A0Y) * (D) * (Lam) * (Us) * (c) * (z))) - ((A0Y) * (Lam) * (M2z) * (c) * (d) * (eps))) - ((Cx(&4)) * (A0Y) * (Lam) * (c) * (d))) + ((A0Y) * (Lam) * (c))) - ((Cx(&2)) * (A0YY) * (L) * ((Lam) pow 2) * (c))) * ((X) - ((Y) * (eps))) +
    ((((A0) * (A2) * (d) * (eps)) + ((A0) * (D) * (z))) + ((A0) * (Us) * (d))) * ((dc) - ((Lam) * (c) * (zeta))) +
    ((--Cx(&1)) * (Cx(&2)) * (L) * ((Lam) pow 2) * (c) * (eps)) * ((((Cx(&2)) * (A0Y)) + ((A0YY) * (Y))) - (((A0) * (k0)) + ((Cx(&1 / &2)) * (R1) * (eps)))) +
    (--((L) * ((Lam) pow 2) * (c) * ((eps) pow 2))) * ((R1) - ((((((A0) * (A2) * (k4)) + ((A0) * (k1))) + ((A0Y) * (Y) * (k2))) + ((A0z) * (k3))) + ((eps) * ((((A0) * (A2) * (k6)) + ((A0z) * (A2) * (k7))) + ((k5) * ((A0) + ((A0Y) * (Y))) * (((M2) * (k8)) + ((M2z) * (k9)))))))) +
    ((--Cx(&1)) * (Cx(&2)) * (A0) * (L) * ((Lam) pow 2) * (c) * (eps)) * ((k0) - ((--Cx(&1)) * (Cx(&1 / &2)) * (chi))) +
    ((--((A0) * (L) * ((Lam) pow 2) * (M2) * (c) * ((eps) pow 3) * (k5))) - ((A0Y) * (L) * ((Lam) pow 2) * (M2) * (Y) * (c) * ((eps) pow 3) * (k5))) * ((k8) - ((--Cx(&1)) * (Cx(&2)) * (D) * (z))) +
    ((--((A0) * (L) * ((Lam) pow 2) * (M2z) * (c) * ((eps) pow 3) * (k5))) - ((A0Y) * (L) * ((Lam) pow 2) * (M2z) * (Y) * (c) * ((eps) pow 3) * (k5))) * ((k9) - (--(d))) +
    (--((A0) * ((Lam) pow 2) * (c) * ((eps) pow 2))) * (((L) * (k1)) - (((((--Cx(&1)) * (Cx(&2)) * (D) * (Us) * (z)) - ((Cx(&4)) * (d))) + ((h) * (((--Cx(&1)) * (Cx(&2)) * (Us) * (z)) + (Cx(&1))))) + (Cx(&1)))) +
    (--((A0Y) * ((Lam) pow 2) * (Y) * (c) * ((eps) pow 2))) * (((L) * (k2)) - ((((--Cx(&1)) * (Cx(&2)) * (D) * (Us) * (z)) - ((Cx(&4)) * (d))) + (Cx(&1)))) +
    (--((A0z) * ((Lam) pow 2) * (c) * ((eps) pow 2))) * (((L) * (k3)) - (H)) +
    (--((A0) * (A2) * ((Lam) pow 2) * (c) * ((eps) pow 2))) * (((L) * (k4)) - ((d) * (zeta))) +
    (((((Cx(&2)) * (A0) * (D) * ((Lam) pow 2) * (M2) * (c) * ((eps) pow 3) * (z)) + ((A0) * ((Lam) pow 2) * (M2z) * (c) * (d) * ((eps) pow 3))) + ((Cx(&2)) * (A0Y) * (D) * ((Lam) pow 2) * (M2) * (Y) * (c) * ((eps) pow 3) * (z))) + ((A0Y) * ((Lam) pow 2) * (M2z) * (Y) * (c) * (d) * ((eps) pow 3))) * (((L) * (k5)) - (Cx(&1))) +
    (--((A0) * (A2) * ((Lam) pow 2) * (c) * ((eps) pow 3))) * (((L) * (k6)) - ((--Cx(&1)) * (Cx(&2)) * (h) * (z))) +
    (--((A0z) * (A2) * ((Lam) pow 2) * (c) * ((eps) pow 3))) * (((L) * (k7)) - (d)) +
    ((A0) * ((Lam) pow 2) * (c) * (eps)) * (((H) * (zeta)) - (--((L) * (chi)))) +
    ((--((A0) * ((Lam) pow 2) * (c) * (eps) * (zeta))) - ((A0z) * ((Lam) pow 2) * (c) * ((eps) pow 2))) * ((H) - (((D) * (z)) + ((Us) * (d)))) +
    (((((((((((((((((((((((((((((((--((A0) * (A2) * (Lam) * (c) * (d) * (eps) * (zeta))) + ((Cx(&2)) * (A0) * (A2) * (Lam) * (c) * ((eps) pow 2) * (h) * (z))) + ((Cx(&2)) * (A0) * (A2) * (c) * (eps) * (h) * (z))) + ((Cx(&2)) * (A0) * (D) * (Lam) * (M2) * (c) * ((eps) pow 2) * (z))) + ((Cx(&2)) * (A0) * (D) * (Lam) * (Us) * (c) * (eps) * (z))) - ((A0) * (D) * (Lam) * (c) * (z) * (zeta))) + ((Cx(&2)) * (A0) * (D) * (M2) * (c) * (eps) * (z))) + ((Cx(&2)) * (A0) * (D) * (Us) * (c) * (z))) + ((A0) * (Lam) * (M2z) * (c) * (d) * ((eps) pow 2))) - ((A0) * (Lam) * (Us) * (c) * (d) * (zeta))) + ((Cx(&2)) * (A0) * (Lam) * (Us) * (c) * (eps) * (h) * (z))) + ((Cx(&4)) * (A0) * (Lam) * (c) * (d) * (eps))) - ((A0) * (Lam) * (c) * (eps) * (h))) - ((A0) * (Lam) * (c) * (eps))) + ((A0) * (M2z) * (c) * (d) * (eps))) + ((Cx(&2)) * (A0) * (Us) * (c) * (h) * (z))) + ((Cx(&4)) * (A0) * (c) * (d))) - ((A0) * (c) * (h))) - ((A0) * (c))) + ((Cx(&2)) * (A0Y) * (D) * (Lam) * (M2) * (Y) * (c) * ((eps) pow 2) * (z))) + ((Cx(&2)) * (A0Y) * (D) * (Lam) * (Us) * (Y) * (c) * (eps) * (z))) + ((Cx(&4)) * (A0Y) * (L) * (Lam) * (c))) + ((A0Y) * (Lam) * (M2z) * (Y) * (c) * (d) * ((eps) pow 2))) + ((Cx(&4)) * (A0Y) * (Lam) * (Y) * (c) * (d) * (eps))) - ((A0Y) * (Lam) * (Y) * (c) * (eps))) - ((A0z) * (A2) * (Lam) * (c) * (d) * ((eps) pow 2))) - ((A0z) * (A2) * (c) * (d) * (eps))) - ((A0z) * (D) * (Lam) * (c) * (eps) * (z))) - ((A0z) * (D) * (c) * (z))) - ((A0z) * (Lam) * (Us) * (c) * (d) * (eps))) - ((A0z) * (Us) * (c) * (d))) * (((Lam) * (eps)) - (Cx(&1)))`) THEN
  RULE_ASSUM_TAC(MATCH_MP (COMPLEX_RING `!a b:complex. a = b ==> a - b = Cx(&0)`)) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_SUB_0]);;
let NS_T46P410A_ALG_E2 = prove
 (`!(z:complex) (h:complex) (D:complex) (A:complex) (L:complex) (d:complex) (Us:complex) (H:complex) (Lam:complex) (eps:complex) (c:complex) (A0:complex) (A2:complex) (A2Y:complex) (A2YY:complex) (A2z:complex) (M2:complex) (M2z:complex) (Y:complex) (X:complex) (k2:complex) (k3:complex) (k5:complex) (k7:complex) (k8:complex) (k9:complex) (k10:complex) (k11:complex) (k12:complex) (k13:complex) (k14:complex) (R2:complex) (G:complex) (dG:complex) (q:complex) (dq:complex) (P:complex) (PZ:complex).
     X = (Y) * (eps) /\
     (A2Y) + ((A2YY) * (Y)) = ((Cx(&1 / &2)) * (R2) * (eps)) + ((Cx(&1 / &2)) * (k14)) /\
     R2 = ((((((((A0) pow 2) * (Y) * (k12) * (q)) + ((A2) * (k10))) + ((A2Y) * (Y) * (k2))) + ((A2z) * (k3))) + ((P) * (k11) * (q))) + ((eps) * (((((A2) pow 2) * (k13)) + ((A2) * (A2z) * (k7))) + ((A2Y) * (Y) * (k5) * (((M2) * (k8)) + ((M2z) * (k9))))))) + ((k7) * (((P) * (dq)) + ((PZ) * (q)))) /\
     k8 = (--Cx(&1)) * (Cx(&2)) * (D) * (z) /\
     k9 = --(d) /\
     (L) * (k2) = (((--Cx(&1)) * (Cx(&2)) * (D) * (Us) * (z)) - ((Cx(&4)) * (d))) + (Cx(&1)) /\
     (L) * (k3) = H /\
     (L) * (k5) = Cx(&1) /\
     (L) * (k7) = d /\
     (L) * (k10) = ((A) * (((--Cx(&1)) * (Cx(&4)) * (Us) * (z)) + (Cx(&1)))) + ((Cx(&4)) * (d)) /\
     (L) * (k11) = (--Cx(&1)) * (Cx(&4)) * (A) * (z) /\
     (L) * (k12) = (--Cx(&1)) * (Cx(&2)) * (z) /\
     (L) * (k13) = (--Cx(&1)) * (Cx(&2)) * (A) * (z) /\
     (L) * (k14) = ((((--Cx(&1)) * (Cx(&4)) * (A) * (G) * (z)) + ((A) * (Us) * (((--Cx(&1)) * (Cx(&2)) * (Us) * (z)) + (Cx(&1))))) + ((Cx(&4)) * (H))) + ((d) * (dG)) /\
     q = (c) pow 2 /\
     H = ((D) * (z)) + ((Us) * (d)) /\
     (Lam) * (eps) = Cx(&1)
     ==> --(Cx(&2) * L * (X * (Lam * A2YY) + A2Y)) =
         --((Cx(&1) - Cx(&2) * D * z * (Us + eps * M2) - d * (Cx(&4) + eps * M2z)) * X * A2Y) - A * (Cx(&1) - Cx(&2) * z * (Us + eps * A2)) * (Us + eps * A2) - (D * z + d * (Us + eps * A2)) * (Cx(&4) + eps * A2z) - d * (dG + eps * (dq * P + q * PZ)) + Cx(&4) * A * z * (G + eps * q * P) + Cx(&2) * z * X * (c pow 2 * A0 pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(COMPLEX_RING `(--(Cx(&2) * L * (X * (Lam * A2YY) + A2Y))) - (--((Cx(&1) - Cx(&2) * D * z * (Us + eps * M2) - d * (Cx(&4) + eps * M2z)) * X * A2Y) - A * (Cx(&1) - Cx(&2) * z * (Us + eps * A2)) * (Us + eps * A2) - (D * z + d * (Us + eps * A2)) * (Cx(&4) + eps * A2z) - d * (dG + eps * (dq * P + q * PZ)) + Cx(&4) * A * z * (G + eps * q * P) + Cx(&2) * z * X * (c pow 2 * A0 pow 2)) =
    ((((((((--Cx(&1)) * (Cx(&2)) * ((A0) pow 2) * ((c) pow 2) * (z)) - ((Cx(&2)) * (A2Y) * (D) * (M2) * (eps) * (z))) - ((Cx(&2)) * (A2Y) * (D) * (Us) * (z))) - ((A2Y) * (M2z) * (d) * (eps))) - ((Cx(&4)) * (A2Y) * (d))) + (A2Y)) - ((Cx(&2)) * (A2YY) * (L) * (Lam))) * ((X) - ((Y) * (eps))) +
    ((--Cx(&1)) * (Cx(&2)) * (L) * (Lam) * (eps)) * (((A2Y) + ((A2YY) * (Y))) - (((Cx(&1 / &2)) * (R2) * (eps)) + ((Cx(&1 / &2)) * (k14)))) +
    (--((L) * (Lam) * ((eps) pow 2))) * ((R2) - (((((((((A0) pow 2) * (Y) * (k12) * (q)) + ((A2) * (k10))) + ((A2Y) * (Y) * (k2))) + ((A2z) * (k3))) + ((P) * (k11) * (q))) + ((eps) * (((((A2) pow 2) * (k13)) + ((A2) * (A2z) * (k7))) + ((A2Y) * (Y) * (k5) * (((M2) * (k8)) + ((M2z) * (k9))))))) + ((k7) * (((P) * (dq)) + ((PZ) * (q)))))) +
    (--((A2Y) * (L) * (Lam) * (M2) * (Y) * ((eps) pow 3) * (k5))) * ((k8) - ((--Cx(&1)) * (Cx(&2)) * (D) * (z))) +
    (--((A2Y) * (L) * (Lam) * (M2z) * (Y) * ((eps) pow 3) * (k5))) * ((k9) - (--(d))) +
    (--((A2Y) * (Lam) * (Y) * ((eps) pow 2))) * (((L) * (k2)) - ((((--Cx(&1)) * (Cx(&2)) * (D) * (Us) * (z)) - ((Cx(&4)) * (d))) + (Cx(&1)))) +
    (--((A2z) * (Lam) * ((eps) pow 2))) * (((L) * (k3)) - (H)) +
    (((Cx(&2)) * (A2Y) * (D) * (Lam) * (M2) * (Y) * ((eps) pow 3) * (z)) + ((A2Y) * (Lam) * (M2z) * (Y) * (d) * ((eps) pow 3))) * (((L) * (k5)) - (Cx(&1))) +
    (((--((A2) * (A2z) * (Lam) * ((eps) pow 3))) - ((Lam) * (P) * (dq) * ((eps) pow 2))) - ((Lam) * (PZ) * ((eps) pow 2) * (q))) * (((L) * (k7)) - (d)) +
    (--((A2) * (Lam) * ((eps) pow 2))) * (((L) * (k10)) - (((A) * (((--Cx(&1)) * (Cx(&4)) * (Us) * (z)) + (Cx(&1)))) + ((Cx(&4)) * (d)))) +
    (--((Lam) * (P) * ((eps) pow 2) * (q))) * (((L) * (k11)) - ((--Cx(&1)) * (Cx(&4)) * (A) * (z))) +
    (--(((A0) pow 2) * (Lam) * (Y) * ((eps) pow 2) * (q))) * (((L) * (k12)) - ((--Cx(&1)) * (Cx(&2)) * (z))) +
    (--(((A2) pow 2) * (Lam) * ((eps) pow 3))) * (((L) * (k13)) - ((--Cx(&1)) * (Cx(&2)) * (A) * (z))) +
    (--((Lam) * (eps))) * (((L) * (k14)) - (((((--Cx(&1)) * (Cx(&4)) * (A) * (G) * (z)) + ((A) * (Us) * (((--Cx(&1)) * (Cx(&2)) * (Us) * (z)) + (Cx(&1))))) + ((Cx(&4)) * (H))) + ((d) * (dG)))) +
    ((((((Cx(&4)) * (A) * (Lam) * (P) * ((eps) pow 2) * (z)) - ((Cx(&4)) * (A) * (P) * (eps) * (z))) + ((Cx(&2)) * ((A0) pow 2) * (Lam) * (Y) * ((eps) pow 2) * (z))) - ((Lam) * (PZ) * (d) * ((eps) pow 2))) + ((PZ) * (d) * (eps))) * ((q) - ((c) pow 2)) +
    ((--((A2z) * (Lam) * ((eps) pow 2))) - ((Cx(&4)) * (Lam) * (eps))) * ((H) - (((D) * (z)) + ((Us) * (d)))) +
    ((((((((((((((((((((((((Cx(&2)) * (A) * ((A2) pow 2) * ((eps) pow 2) * (z)) + ((Cx(&4)) * (A) * (A2) * (Us) * (eps) * (z))) - ((A) * (A2) * (eps))) + ((Cx(&4)) * (A) * (G) * (z))) + ((Cx(&4)) * (A) * (P) * ((c) pow 2) * (eps) * (z))) + ((Cx(&2)) * (A) * ((Us) pow 2) * (z))) - ((A) * (Us))) + ((Cx(&2)) * ((A0) pow 2) * (Y) * ((c) pow 2) * (eps) * (z))) - ((A2) * (A2z) * (d) * ((eps) pow 2))) - ((Cx(&4)) * (A2) * (d) * (eps))) + ((Cx(&2)) * (A2Y) * (D) * (M2) * (Y) * ((eps) pow 2) * (z))) + ((Cx(&2)) * (A2Y) * (D) * (Us) * (Y) * (eps) * (z))) + ((Cx(&2)) * (A2Y) * (L))) + ((A2Y) * (M2z) * (Y) * (d) * ((eps) pow 2))) + ((Cx(&4)) * (A2Y) * (Y) * (d) * (eps))) - ((A2Y) * (Y) * (eps))) - ((A2z) * (D) * (eps) * (z))) - ((A2z) * (Us) * (d) * (eps))) - ((Cx(&4)) * (D) * (z))) - ((P) * (d) * (dq) * (eps))) - ((PZ) * ((c) pow 2) * (d) * (eps))) - ((Cx(&4)) * (Us) * (d))) - ((d) * (dG))) * (((Lam) * (eps)) - (Cx(&1)))`) THEN
  RULE_ASSUM_TAC(MATCH_MP (COMPLEX_RING `!a b:complex. a = b ==> a - b = Cx(&0)`)) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_SUB_0]);;

(* ------------------------------------------------------------------------- *)
(* Families with an X-constant factor, scaled families.                      *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410A_FD12_CMUL = prove
 (`!B O (c:complex->complex) (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ c holomorphic_on O /\ p51_fam B O Fm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fD B (\X z. c z * Fm X z) X z = c z * p51_fD B Fm X z /\
         p51_fD B (p51_fD B (\X z. c z * Fm X z)) X z = c z * p51_fD B (p51_fD B Fm) X z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`SUC 0`; `B:real`; `O:complex->bool`; `c:complex->complex`;
                 `Fm:real^1->complex->complex`] NS_T46P410A_DL1_CMUL) THEN
  MP_TAC(ISPECL [`SUC(SUC 0)`; `B:real`; `O:complex->bool`; `c:complex->complex`;
                 `Fm:real^1->complex->complex`] NS_T46P410A_DL1_CMUL) THEN
  ASM_REWRITE_TAC[REPLICATE; p51_DL] THEN ASM_SIMP_TAC[]);;

let NS_T46P410A_FZ_CMUL = prove
 (`!B O (c:complex->complex) (Fm:real^1->complex->complex) X z.
     open O /\ c holomorphic_on O /\ p51_fcont B O Fm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fZ (\X z. c z * Fm X z) X z =
         complex_derivative c z * Fm X z + c z * p51_fZ Fm X z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\X:real^1 z:complex. (c:complex->complex) z`;
                 `Fm:real^1->complex->complex`; `X:real^1`; `z:complex`] NS_P55L51_FZ_MUL) THEN
  ASM_SIMP_TAC[NS_P55L51_FCONT_CONST] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_P55L51_FZ_CONST; ETA_AX] THEN CONV_TAC COMPLEX_RING);;

let NS_T46P410A_SCALE_DL = prove
 (`!B O Lam (Fm:real^1->complex->complex) X z.
     &0 < B /\ &0 < Lam /\ open O /\ p51_fam B O Fm /\
     X IN interval[vec 0,lift(B / Lam)] /\ z IN O
     ==> p51_fam (B / Lam) O (\X z. Fm (Lam % X) z) /\
         p51_fD (B / Lam) (\X z. Fm (Lam % X) z) X z = Cx Lam * p51_fD B Fm (Lam % X) z /\
         p51_fD (B / Lam) (p51_fD (B / Lam) (\X z. Fm (Lam % X) z)) X z =
           Cx Lam * Cx Lam * p51_fD B (p51_fD B Fm) (Lam % X) z /\
         p51_fZ (\X z. Fm (Lam % X) z) X z = p51_fZ Fm (Lam % X) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `Lam:real`; `Fm:real^1->complex->complex`]
                NS_T46P410D_FAM_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `Lam:real`; `p51_fD B (Fm:real^1->complex->complex)`]
                NS_T46P410D_FAM_SCALE) THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < B / Lam` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[p51_fZ; ETA_AX]] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `p51_fD (B / Lam) (\X z. (\w:complex. Cx Lam) z *
                                      p51_fD B (Fm:real^1->complex->complex) (Lam % X) z) X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B / Lam`; `O:complex->bool`; `\w:complex. Cx Lam`;
                 `\X z. p51_fD B (Fm:real^1->complex->complex) (Lam % X) z`; `X:real^1`; `z:complex`]
                NS_T46P410A_FD12_CMUL) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST] THEN DISCH_THEN(K ALL_TAC) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The families of the profile (B.12): F = phi_s Phi / C, U = U_s + u / Lam   *)
(* and the pressure Pi0 + X A_X(F^2), in the unscaled radius X.              *)
(* ------------------------------------------------------------------------- *)

let p410a_Fn = new_definition
 `p410a_Fn h j0 sg Lam C (S:num->real^1->complex->complex) =
    \X z. (Cx(inv C) * p410a_cphis h j0 sg Lam z) * S 0 (Lam % X) z`;;

let p410a_Un = new_definition
 `p410a_Un j0 Lam (S:num->real^1->complex->complex) =
    \X z. p410a_cU j0 z + Cx(inv Lam) * S 2 (Lam % X) z`;;

let p410a_Pn = new_definition
 `p410a_Pn (G:complex->complex) h j0 sg Lam C (S:num->real^1->complex->complex) =
    \X z. G z + Cx(drop X) *
                p51_fM 0 (\X z. p410a_Fn h j0 sg Lam C S X z * p410a_Fn h j0 sg Lam C S X z) X z`;;

let NS_T46P410A_FN_VALS = prove
 (`!h j0 sg Lam C B r (S:num->real^1->complex->complex) X z.
     &0 < B /\ &0 < Lam /\ &0 < r /\
     (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) holomorphic_on p51_odom r /\
     p51_fam B (p51_odom r) (S 0) /\
     X IN interval[vec 0,lift(B / Lam)] /\ z IN p51_odom r
     ==> p51_fam (B / Lam) (p51_odom r) (p410a_Fn h j0 sg Lam C S) /\
         p410a_Fn h j0 sg Lam C S X z =
           (Cx(inv C) * p410a_cphis h j0 sg Lam z) * S 0 (Lam % X) z /\
         p51_fD (B / Lam) (p410a_Fn h j0 sg Lam C S) X z =
           (Cx(inv C) * p410a_cphis h j0 sg Lam z) * (Cx Lam * p51_fD B (S 0) (Lam % X) z) /\
         p51_fD (B / Lam) (p51_fD (B / Lam) (p410a_Fn h j0 sg Lam C S)) X z =
           (Cx(inv C) * p410a_cphis h j0 sg Lam z) *
           (Cx Lam * Cx Lam * p51_fD B (p51_fD B (S 0)) (Lam % X) z) /\
         p51_fZ (p410a_Fn h j0 sg Lam C S) X z =
           complex_derivative (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) z * S 0 (Lam % X) z +
           (Cx(inv C) * p410a_cphis h j0 sg Lam z) * p51_fZ (S 0) (Lam % X) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r`; `Lam:real`; `(S:num->real^1->complex->complex) 0`;
                 `X:real^1`; `z:complex`] NS_T46P410A_SCALE_DL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < B / Lam` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `p410a_Fn h j0 sg Lam C S =
                (\X z. (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) z *
                       (\X z. (S:num->real^1->complex->complex) 0 (Lam % X) z) X z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p410a_Fn]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `\z. Cx(inv C) * p410a_cphis h j0 sg Lam z`;
                 `\X z. (S:num->real^1->complex->complex) 0 (Lam % X) z`; `X:real^1`; `z:complex`]
                NS_T46P410A_FD12_CMUL) THEN
  MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `\z. Cx(inv C) * p410a_cphis h j0 sg Lam z`;
                 `\X z. (S:num->real^1->complex->complex) 0 (Lam % X) z`; `X:real^1`; `z:complex`]
                NS_T46P410A_FZ_CMUL) THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_P55L51_FAM_MUL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `\z. Cx(inv C) * p410a_cphis h j0 sg Lam z`]
                NS_P55L51_FAM_CONST) THEN
  ASM_REWRITE_TAC[]);;

let NS_T46P410A_FM_SCALE = prove
 (`!k Lam (Fm:real^1->complex->complex) X z.
     p51_fM k (\X z. Fm (Lam % X) z) X z = p51_fM k Fm (Lam % X) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_fM; VECTOR_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

let NS_T46P410A_FM_ZMUL = prove
 (`!B O k (c:complex->complex) (Fm:real^1->complex->complex) X z.
     p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fM k (\X z. c z * Fm X z) X z = c z * p51_fM k Fm X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fM] THEN
  REWRITE_TAC[COMPLEX_RING `a * c * b:complex = c * a * b`] THEN
  MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
  MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_CU_DERIV = prove
 (`!j0 z. complex_derivative (p410a_cU j0) z = Cx(&4)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  SUBGOAL_THEN `p410a_cU j0 = \z. Cx(&4) * z + Cx j0` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; p410a_cU]; ALL_TAC] THEN
  MP_TAC(COMPLEX_DIFF_CONV `((\z. Cx(&4) * z + Cx j0) has_complex_derivative f') (at z)`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let NS_T46P410A_FZ_FX = prove
 (`!B O (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fZ (p51_fX Fm) X z = Cx(drop X) * p51_fZ Fm X z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fX (Fm:real^1->complex->complex) =
                (\X z. (\X:real^1 z:complex. Cx(drop X)) X z * Fm X z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; p51_fX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\X:real^1 z:complex. Cx(drop X)`;
                 `Fm:real^1->complex->complex`; `X:real^1`; `z:complex`] NS_P55L51_FZ_MUL) THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FCONT; NS_P55L51_FAM_XID] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[p51_fZ; COMPLEX_DERIVATIVE_CONST] THEN CONV_TAC COMPLEX_RING);;

let NS_T46P410A_UN_VALS = prove
 (`!j0 Lam B r (S:num->real^1->complex->complex) X z.
     &0 < B /\ &0 < Lam /\ &0 < r /\ p51_fam B (p51_odom r) (S 2) /\
     X IN interval[vec 0,lift(B / Lam)] /\ z IN p51_odom r
     ==> p51_fam (B / Lam) (p51_odom r) (p410a_Un j0 Lam S) /\
         p51_fD (B / Lam) (p410a_Un j0 Lam S) X z =
           Cx(inv Lam) * (Cx Lam * p51_fD B (S 2) (Lam % X) z) /\
         p51_fD (B / Lam) (p51_fD (B / Lam) (p410a_Un j0 Lam S)) X z =
           Cx(inv Lam) * (Cx Lam * Cx Lam * p51_fD B (p51_fD B (S 2)) (Lam % X) z) /\
         p51_fZ (p410a_Un j0 Lam S) X z = Cx(&4) + Cx(inv Lam) * p51_fZ (S 2) (Lam % X) z /\
         p51_fM 0 (p410a_Un j0 Lam S) X z =
           p410a_cU j0 z + Cx(inv Lam) * p51_fM 0 (S 2) (Lam % X) z /\
         p51_fM 0 (p51_fZ (p410a_Un j0 Lam S)) X z =
           Cx(&4) + Cx(inv Lam) * p51_fM 0 (p51_fZ (S 2)) (Lam % X) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < B / Lam` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r`; `Lam:real`; `(S:num->real^1->complex->complex) 2`]
                NS_T46P410D_FAM_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Ssc = \X z. (S:num->real^1->complex->complex) 2 (Lam % X) z` THEN
  SUBGOAL_THEN
   `!x w. x IN interval[vec 0,lift(B / Lam)] /\ w IN p51_odom r
          ==> p51_fD (B / Lam) (p51_fD (B / Lam) Ssc) x w =
                Cx Lam * Cx Lam * p51_fD B (p51_fD B ((S:num->real^1->complex->complex) 2)) (Lam % x) w /\
              p51_fZ Ssc x w = p51_fZ (S 2) (Lam % x) w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "Ssc" THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom r`; `Lam:real`; `(S:num->real^1->complex->complex) 2`;
                   `x:real^1`; `w:complex`] NS_T46P410A_SCALE_DL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_Un j0 Lam S =
                (\X z. p410a_cU j0 z + Cx(inv Lam) * (Ssc:real^1->complex->complex) X z)`
  SUBST1_TAC THENL
   [EXPAND_TAC "Ssc" THEN REWRITE_TAC[FUN_EQ_THM; p410a_Un]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam (B / Lam) (p51_odom r) (\X:real^1 z. p410a_cU j0 z) /\
                p51_fam (B / Lam) (p51_odom r)
                  (\X z. Cx(inv Lam) * (Ssc:real^1->complex->complex) X z) /\
                p51_fam (B / Lam) (p51_odom r)
                  (\X z. p410a_cU j0 z + Cx(inv Lam) * (Ssc:real^1->complex->complex) X z)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FAM_CONST THEN ASM_REWRITE_TAC[NS_T46P410A_POLY_HOLO];
      MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `\X:real^1 z:complex. Cx(inv Lam)`;
                     `Ssc:real^1->complex->complex`] NS_P55L51_FAM_MUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `\w:complex. Cx(inv Lam)`] NS_P55L51_FAM_CONST) THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `\X:real^1 z. p410a_cU j0 z`;
                     `\X z. Cx(inv Lam) * (Ssc:real^1->complex->complex) X z`] NS_P55L51_FAM_ADD) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x w. x IN interval[vec 0,lift(B / Lam)] /\ w IN p51_odom r
          ==> p51_fD (B / Lam) (\X z. p410a_cU j0 z + Cx(inv Lam) * (Ssc:real^1->complex->complex) X z) x w =
              Cx(inv Lam) * p51_fD (B / Lam) Ssc x w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `\X:real^1 z. p410a_cU j0 z`;
                   `\X z. Cx(inv Lam) * (Ssc:real^1->complex->complex) X z`;
                   `x:real^1`; `w:complex`] NS_P55L51_FD_ADD)) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_C1; NS_P55L51_FD_CONST; COMPLEX_ADD_LID] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `\w:complex. Cx(inv Lam)`;
                   `Ssc:real^1->complex->complex`; `x:real^1`; `w:complex`] NS_T46P410A_FD12_CMUL)) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x w. x IN interval[vec 0,lift(B / Lam)] /\ w IN p51_odom r
          ==> p51_fZ (\X z. p410a_cU j0 z + Cx(inv Lam) * (Ssc:real^1->complex->complex) X z) x w =
              Cx(&4) + Cx(inv Lam) * p51_fZ ((S:num->real^1->complex->complex) 2) (Lam % x) w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `\X:real^1 z. p410a_cU j0 z`;
                   `\X z. Cx(inv Lam) * (Ssc:real^1->complex->complex) X z`;
                   `x:real^1`; `w:complex`] NS_P55L51_FZ_ADD2)) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `\w:complex. Cx(inv Lam)`;
                   `Ssc:real^1->complex->complex`; `x:real^1`; `w:complex`] NS_T46P410A_FZ_CMUL)) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; NS_P55L51_FAM_FCONT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_P55L51_FZ_CONST; ETA_AX; NS_T46P410A_CU_DERIV; COMPLEX_DERIVATIVE_CONST] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p51_fD (B / Lam) (Ssc:real^1->complex->complex) X z =
                Cx Lam * p51_fD B ((S:num->real^1->complex->complex) 2) (Lam % X) z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fD (B / Lam) (\X z. Cx(inv Lam) * p51_fD (B / Lam) (Ssc:real^1->complex->complex) X z) X z` THEN
    CONJ_TAC THENL [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `\w:complex. Cx(inv Lam)`;
                   `p51_fD (B / Lam) (Ssc:real^1->complex->complex)`; `X:real^1`; `z:complex`]
                  NS_T46P410A_FD12_CMUL)) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; NS_P55L51_FAM_FD];
    MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `0`; `\X:real^1 z. p410a_cU j0 z`;
                   `\X z. Cx(inv Lam) * (Ssc:real^1->complex->complex) X z`;
                   `X:real^1`; `z:complex`] NS_P55L51_FM_ADD)) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_T46P410A_FM_CONST] THEN
    MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `0`; `Cx(inv Lam)`; `Ssc:real^1->complex->complex`;
                   `X:real^1`; `z:complex`] NS_P55L51_FM_CMUL) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "Ssc" THEN REWRITE_TAC[NS_T46P410A_FM_SCALE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_DIV_1; COMPLEX_MUL_LID] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fM 0 (\X z. Cx(&4) + Cx(inv Lam) *
                                p51_fZ ((S:num->real^1->complex->complex) 2) (Lam % X) z) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B / Lam` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `p51_fcont (B / Lam) (p51_odom r)
                    (\X z. p51_fZ ((S:num->real^1->complex->complex) 2) (Lam % X) z)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN
      MP_TAC(ISPECL [`B:real`; `p51_odom r`; `Lam:real`; `p51_fZ ((S:num->real^1->complex->complex) 2)`]
                    NS_T46P410D_FAM_SCALE) THEN
      ASM_SIMP_TAC[NS_P55L51_FAM_FZ];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `0`; `\X:real^1 z:complex. Cx(&4)`;
                   `\X z. Cx(inv Lam) * p51_fZ ((S:num->real^1->complex->complex) 2) (Lam % X) z`;
                   `X:real^1`; `z:complex`] NS_P55L51_FM_ADD)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST];
        MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `\X:real^1 z:complex. Cx(inv Lam)`;
                       `\X z. p51_fZ ((S:num->real^1->complex->complex) 2) (Lam % X) z`]
                      NS_P55L51_FCONT_MUL) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NS_T46P410A_FM_CONST] THEN
    MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `0`; `Cx(inv Lam)`;
                   `\X z. p51_fZ ((S:num->real^1->complex->complex) 2) (Lam % X) z`;
                   `X:real^1`; `z:complex`] NS_P55L51_FM_CMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_T46P410A_FM_SCALE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_DIV_1; COMPLEX_MUL_LID] THEN CONV_TAC COMPLEX_RING]);;

let NS_T46P410A_PN_VALS = prove
 (`!(G:complex->complex) h j0 sg Lam C B r (S:num->real^1->complex->complex) X z.
     &0 < B /\ &0 < Lam /\ &0 < r /\ G holomorphic_on p51_odom r /\
     (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) holomorphic_on p51_odom r /\
     p51_fam B (p51_odom r) (S 0) /\
     X IN interval[vec 0,lift(B / Lam)] /\ z IN p51_odom r
     ==> p51_fam (B / Lam) (p51_odom r) (p410a_Pn G h j0 sg Lam C S) /\
         p410a_Pn G h j0 sg Lam C S X z =
           G z + Cx(inv Lam) * (p410a_qf h j0 sg Lam C z *
                                p51_famI (\X z. S 0 X z * S 0 X z) (Lam % X) z) /\
         p51_fD (B / Lam) (p410a_Pn G h j0 sg Lam C S) X z =
           p410a_qf h j0 sg Lam C z * (S 0 (Lam % X) z * S 0 (Lam % X) z) /\
         p51_fZ (p410a_Pn G h j0 sg Lam C S) X z =
           complex_derivative G z +
           Cx(inv Lam) * (complex_derivative (p410a_qf h j0 sg Lam C) z *
                          p51_famI (\X z. S 0 X z * S 0 X z) (Lam % X) z +
                          p410a_qf h j0 sg Lam C z *
                          p51_fZ (p51_famI (\X z. S 0 X z * S 0 X z)) (Lam % X) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < B / Lam` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `Lam % X IN interval[vec 0,lift B]` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410D_IN_SCALED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q = p410a_qf h j0 sg Lam C` THEN
  SUBGOAL_THEN `(q:complex->complex) holomorphic_on p51_odom r` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    SUBGOAL_THEN `p410a_qf h j0 sg Lam C = \z. (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) z pow 2`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p410a_qf]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC `Q = \X z. (S:num->real^1->complex->complex) 0 X z * S 0 X z` THEN
  SUBGOAL_THEN `p51_fam B (p51_odom r) (Q:real^1->complex->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC NS_P55L51_FAM_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r`; `Lam:real`; `Q:real^1->complex->complex`]
                NS_T46P410D_FAM_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `F2 = \X z. (q:complex->complex) z * (Q:real^1->complex->complex) (Lam % X) z` THEN
  SUBGOAL_THEN `p51_fam (B / Lam) (p51_odom r) (F2:real^1->complex->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "F2" THEN
    MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `\X:real^1 z:complex. (q:complex->complex) z`;
                   `\X z. (Q:real^1->complex->complex) (Lam % X) z`] NS_P55L51_FAM_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_P55L51_FAM_CONST THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_Pn G h j0 sg Lam C S =
                (\X z. (G:complex->complex) z + p51_fX (p51_fM 0 F2) X z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; p410a_Pn; p51_fX] THEN REPEAT GEN_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MAP_EVERY EXPAND_TAC ["F2"; "Q"; "q"] THEN REWRITE_TAC[FUN_EQ_THM; p410a_Fn; p410a_qf] THEN
    REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam (B / Lam) (p51_odom r) (\X:real^1 z. (G:complex->complex) z) /\
                p51_fam (B / Lam) (p51_odom r) (p51_fX (p51_fM 0 (F2:real^1->complex->complex)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FAM_CONST THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC NS_T46P410A_FAM_FX THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410A_FAM_FM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fM 0 (F2:real^1->complex->complex) X z = q z * p51_fM 0 Q (Lam % X) z`
  ASSUME_TAC THENL
   [EXPAND_TAC "F2" THEN
    MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `0`; `q:complex->complex`;
                   `\X z. (Q:real^1->complex->complex) (Lam % X) z`; `X:real^1`; `z:complex`]
                  NS_T46P410A_FM_ZMUL) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_FCONT; NS_T46P410A_FM_SCALE];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(drop X) = Cx(inv Lam) * Cx(drop(Lam % X))` ASSUME_TAC THENL
   [REWRITE_TAC[DROP_CMUL; GSYM CX_MUL; CX_INJ] THEN
    UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FAM_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    BETA_TAC THEN REWRITE_TAC[p51_fX] THEN ASM_REWRITE_TAC[p51_famI; p51_fX] THEN
    CONV_TAC COMPLEX_RING;
    MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `\X:real^1 z. (G:complex->complex) z`;
                   `p51_fX (p51_fM 0 (F2:real^1->complex->complex))`; `X:real^1`; `z:complex`]
                  NS_P55L51_FD_ADD)) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_C1; NS_P55L51_FD_CONST; COMPLEX_ADD_LID] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `0`; `F2:real^1->complex->complex`;
                   `X:real^1`; `z:complex`] NS_P55L51_FD_XM) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "F2" THEN EXPAND_TAC "Q" THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `\X:real^1 z. (G:complex->complex) z`;
                 `p51_fX (p51_fM 0 (F2:real^1->complex->complex))`; `X:real^1`; `z:complex`]
                NS_P55L51_FZ_ADD2)) THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_P55L51_FZ_CONST; ETA_AX] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `p51_fM 0 (F2:real^1->complex->complex)`;
                 `X:real^1`; `z:complex`] NS_T46P410A_FZ_FX) THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FCONT; NS_T46P410A_FAM_FM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `0`; `F2:real^1->complex->complex`;
                 `X:real^1`; `z:complex`] NS_P55L51_FZ_M) THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!x w. x IN interval[vec 0,lift(B / Lam)] /\ w IN p51_odom r
          ==> p51_fZ (F2:real^1->complex->complex) x w =
              complex_derivative q w * Q (Lam % x) w + q w * p51_fZ Q (Lam % x) w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "F2" THEN
    MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `q:complex->complex`;
                   `\X z. (Q:real^1->complex->complex) (Lam % X) z`; `x:real^1`; `w:complex`]
                  NS_T46P410A_FZ_CMUL) THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[p51_fZ; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_fM 0 (p51_fZ (F2:real^1->complex->complex)) X z =
    complex_derivative q z * p51_fM 0 Q (Lam % X) z + q z * p51_fM 0 (p51_fZ Q) (Lam % X) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fM 0 (\X z. complex_derivative (q:complex->complex) z * (Q:real^1->complex->complex) (Lam % X) z +
                                q z * p51_fZ Q (Lam % X) z) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B / Lam` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `p51_fcont (B / Lam) (p51_odom r) (\X z. (Q:real^1->complex->complex) (Lam % X) z) /\
                  p51_fcont (B / Lam) (p51_odom r) (\X z. p51_fZ (Q:real^1->complex->complex) (Lam % X) z)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`B:real`; `p51_odom r`; `Lam:real`; `p51_fZ (Q:real^1->complex->complex)`]
                    NS_T46P410D_FAM_SCALE) THEN
      ASM_SIMP_TAC[NS_P55L51_FAM_FZ];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`B / Lam`; `p51_odom r`; `0`;
                   `\X z. complex_derivative (q:complex->complex) z * (Q:real^1->complex->complex) (Lam % X) z`;
                   `\X z. (q:complex->complex) z * p51_fZ (Q:real^1->complex->complex) (Lam % X) z`;
                   `X:real^1`; `z:complex`] NS_P55L51_FM_ADD)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L51_FCONT_CONST THEN
      ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; NS_P55L51_ODOM_OPEN; ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `0`; `complex_derivative (q:complex->complex)`;
                   `\X z. (Q:real^1->complex->complex) (Lam % X) z`; `X:real^1`; `z:complex`]
                  NS_T46P410A_FM_ZMUL) THEN
    MP_TAC(ISPECL [`B / Lam`; `p51_odom r`; `0`; `q:complex->complex`;
                   `\X z. p51_fZ (Q:real^1->complex->complex) (Lam % X) z`; `X:real^1`; `z:complex`]
                  NS_T46P410A_FM_ZMUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[NS_T46P410A_FM_SCALE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r`; `p51_fM 0 (Q:real^1->complex->complex)`;
                 `Lam % X:real^1`; `z:complex`] NS_T46P410A_FZ_FX) THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FCONT; NS_T46P410A_FAM_FM] THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r`; `0`; `Q:real^1->complex->complex`;
                 `Lam % X:real^1`; `z:complex`] NS_P55L51_FZ_M) THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FCONT] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[p51_famI] THEN REWRITE_TAC[p51_fX] THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Fragment f13 (Prop B.2, part 13): the real profile (B.12) solves the     *)
(* stress-free equations (B.15) on 0 <= Lam X <= 4.1, |eta| <= 1.           *)
(* ========================================================================= *)

(* The complex derivative of a holomorphic function that is real on a real  *)
(* interval is the real derivative.                                          *)
let NS_T46P410A_CDERIV_ALONG_REAL = prove
 (`!(f:complex->complex) (g:real->real) g' S t e.
     open S /\ f holomorphic_on S /\ Cx t IN S /\ &0 < e /\
     (!s. abs(s - t) < e ==> f(Cx s) = Cx(g s)) /\
     (g has_real_derivative g') (atreal t)
     ==> complex_derivative f (Cx t) = Cx g'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) complex_differentiable at (Cx t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT]; ALL_TAC] THEN
  SUBGOAL_THEN `real(complex_derivative f (Cx t))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_REAL_CDERIV THEN EXISTS_TAC `e:real` THEN
    ASM_SIMP_TAC[REAL_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(Re(complex_derivative f (Cx t))) = complex_derivative f (Cx t)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM REAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(g has_real_derivative Re(complex_derivative f (Cx t))) (atreal t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_REAL_DERIVATIVE_AT_GEN THEN
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `e:real`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN `Re(complex_derivative f (Cx t)) = g'` (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`g:real->real`; `t:real`] THEN ASM_REWRITE_TAC[]);;

(* d/dz (phi_s / C) = Lam zeta phi_s / C on the real axis.                     *)
let NS_T46P410A_CPHIS_DC = prove
 (`!h j0 sg Lam C S t.
     &0 < sg /\ open S /\ (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) holomorphic_on S /\
     Cx t IN S
     ==> complex_derivative (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) (Cx t) =
         Cx Lam * (Cx(inv C) * p410a_cphis h j0 sg Lam (Cx t)) * p410a_czeta h j0 sg (Cx t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. Cx(inv C) * p410a_cphis h j0 sg Lam z`;
                 `\s. inv C * p410_phis h j0 sg Lam s`;
                 `inv C * (Lam * p410_zeta h j0 sg t * p410_phis h j0 sg Lam t)`;
                 `S:complex->bool`; `t:real`; `&1`] NS_T46P410A_CDERIV_ALONG_REAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_T46P410A_CPHIS_REAL; CX_MUL];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      ASM_SIMP_TAC[NS_T46P410D_PHIS_DERIV; ETA_AX]];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[NS_T46P410A_CPHIS_REAL; NS_T46P410A_CREAL; CX_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

(* Radial averages of a represented profile.                                  *)
let NS_T46P410A_AVG_RE = prove
 (`!B O (f:real^2->real^1) (Fm:real^1->complex->complex) X eta.
     p51_fcont B O Fm /\ lift X IN interval[vec 0,lift B] /\ Cx eta IN O /\
     (!s. &0 <= s /\ s <= &1
          ==> f(vector[s * X; eta]) = lift(Re(Fm (lift(s * X)) (Cx eta))))
     ==> ns_avg f X eta = Re(p51_fM 0 Fm (lift X) (Cx eta))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_avg; p51_fM; ns_pv] THEN
  MP_TAC(ISPEC `\t:real^1. Cx(drop t pow 0) * (Fm:real^1->complex->complex) (drop t % lift X) (Cx eta)`
               NS_P55L51_CINT_RE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  REWRITE_TAC[LIFT_DROP; real_pow; COMPLEX_MUL_LID; GSYM LIFT_CMUL] THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* Smoothness of the scaled profiles.                                         *)
let NS_T46P410A_SCALE_SMOOTH = prove
 (`!Lam (f:real^2->real^1).
     smooth_map_on (:real^2) f
     ==> smooth_map_on (:real^2) (\w:real^2. lift(drop(f(vector[Lam * w$1; w$2]))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  SUBGOAL_THEN `(\w:real^2. (f:real^2->real^1)(vector[Lam * w$1; w$2])) =
                f o (\w:real^2. vector[Lam * w$1; w$2]:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^2)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  SUBGOAL_THEN `(\w:real^2. vector[Lam * w$1; w$2]:real^2) =
                (\w:real^2. vector[Lam * w$1; w$2]:real^2) o (\w:real^2. w)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID] THEN
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_T46P410A_NATF_SMOOTH = prove
 (`!h j0 sg Lam C (Phi:real^2->real^1).
     &0 < sg /\ &0 < C /\ smooth_map_on (:real^2) Phi
     ==> smooth_map_on (:real^2) (p410_natF h j0 sg Lam C Phi)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410_natF] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`p410_phis h j0 sg Lam`; `(:real^1)`] NS_T46P410_LIFT_COMP_SMOOTH) THEN
    ASM_SIMP_TAC[NS_T46P410D_PHIS_SMOOTH; OPEN_UNIV; IN_UNIV; UNIV_GSPEC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410_SL_DIV THEN
  REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
  ASM_SIMP_TAC[NS_T46P410A_SCALE_SMOOTH] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410A_NATU_SMOOTH = prove
 (`!j0 Lam (u:real^2->real^1).
     smooth_map_on (:real^2) u ==> smooth_map_on (:real^2) (p410_natU j0 Lam u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410_natU; p410_Us] THEN
  MATCH_MP_TAC NS_T46P410_SL_ADD THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [NS_T46P410_SMOOTH_LIFT_TAC THEN SIMP_TAC[NS_T46P410_SL_COORD; OPEN_UNIV];
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC NS_T46P410_SL_MUL THEN
    ASM_SIMP_TAC[OPEN_UNIV; NS_T46P410A_SCALE_SMOOTH; NS_T46P410_SL_CONST]]);;

(* The profiles F and U are represented by the families Fn and Un on the     *)
(* closed rectangle [0, 4.1 / Lam] x [-1,1].                                  *)
let NS_T46P410A_NATF_REP = prove
 (`!h j0 sg Lam C r c (S:num->real^1->complex->complex) (Phi:real^2->real^1).
     &0 < sg /\ &0 < Lam /\ &0 < C /\ &0 < r /\ &0 < c /\ c < &23 / &5 /\
     (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) holomorphic_on p51_odom r /\
     p51_famr (&5) (p51_odom r) (S 0) /\ smooth_map_on (:real^2) Phi /\
     (!w:real^2. &0 < w$1 /\ w$1 < &23 / &5 /\ abs(w$2) < &1 ==> Phi w = p51_sl (S 0) w)
     ==> !l w. ALL (\i. i = 1 \/ i = 2) l /\ w IN ns_bp_cstrip (&0) (c / Lam)
               ==> iterated_partial l (p410_natF h j0 sg Lam C Phi) w =
                   lift(Re(p51_DL (&5 / Lam) l (p410a_Fn h j0 sg Lam C S) (lift(w$1)) (Cx(w$2)))) /\
                   real(p51_DL (&5 / Lam) l (p410a_Fn h j0 sg Lam C S) (lift(w$1)) (Cx(w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410A_CLOSED_LISTS THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `(&23 / &5) / Lam`; `(:real^2)`] THEN
  ASM_SIMP_TAC[NS_T46P410A_NATF_SMOOTH; OPEN_UNIV; SUBSET_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC;
    REWRITE_TAC[p51_famr] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `&5`; `r:real`;
                     `S:num->real^1->complex->complex`; `vec 0:real^1`; `Cx(&0)`]
                    NS_T46P410A_FN_VALS) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC; ASM_MESON_TAC[p51_famr];
        REWRITE_TAC[NS_T46P410A_IN_IB; DROP_VEC; REAL_LE_REFL] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPECL [`r:real`; `&0`] NS_P55L51_REAL_IN_DOM) THEN
        ASM_SIMP_TAC[REAL_ABS_0; REAL_POS]];
      REWRITE_TAC[p51_rr; p410a_Fn] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_MUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[NS_T46P410A_CPHIS_REAL; GSYM CX_MUL; REAL_CX]; ALL_TAC] THEN
      SUBGOAL_THEN `p51_rr (&5) ((S:num->real^1->complex->complex) 0)` MP_TAC THENL
       [ASM_MESON_TAC[p51_famr]; ALL_TAC] THEN
      REWRITE_TAC[p51_rr] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410D_IN_SCALED THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    REWRITE_TAC[p410_natF; p51_sl; p410a_Fn] THEN
    SUBGOAL_THEN `(Phi:real^2->real^1) (vector[Lam * (w:real^2)$1; w$2]) =
                  p51_sl ((S:num->real^1->complex->complex) 0) (vector[Lam * w$1; w$2])`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN
      ASM_SIMP_TAC[REAL_LT_MUL] THEN
      UNDISCH_TAC `(w:real^2)$1 < (&23 / &5) / Lam` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[p51_sl; VECTOR_2; LIFT_DROP; GSYM LIFT_CMUL] THEN
    ASM_SIMP_TAC[NS_T46P410A_CPHIS_REAL; GSYM CX_MUL; RE_MUL_CX] THEN
    AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_T46P410A_NATU_REP = prove
 (`!j0 Lam r c (S:num->real^1->complex->complex) (u:real^2->real^1).
     &0 < Lam /\ &0 < r /\ &0 < c /\ c < &23 / &5 /\
     p51_famr (&5) (p51_odom r) (S 2) /\ smooth_map_on (:real^2) u /\
     (!w:real^2. &0 < w$1 /\ w$1 < &23 / &5 /\ abs(w$2) < &1 ==> u w = p51_sl (S 2) w)
     ==> !l w. ALL (\i. i = 1 \/ i = 2) l /\ w IN ns_bp_cstrip (&0) (c / Lam)
               ==> iterated_partial l (p410_natU j0 Lam u) w =
                   lift(Re(p51_DL (&5 / Lam) l (p410a_Un j0 Lam S) (lift(w$1)) (Cx(w$2)))) /\
                   real(p51_DL (&5 / Lam) l (p410a_Un j0 Lam S) (lift(w$1)) (Cx(w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410A_CLOSED_LISTS THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `(&23 / &5) / Lam`; `(:real^2)`] THEN
  ASM_SIMP_TAC[NS_T46P410A_NATU_SMOOTH; OPEN_UNIV; SUBSET_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC;
    REWRITE_TAC[p51_famr] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`j0:real`; `Lam:real`; `&5`; `r:real`;
                     `S:num->real^1->complex->complex`; `vec 0:real^1`; `Cx(&0)`]
                    NS_T46P410A_UN_VALS) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC; ASM_MESON_TAC[p51_famr];
        REWRITE_TAC[NS_T46P410A_IN_IB; DROP_VEC; REAL_LE_REFL] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPECL [`r:real`; `&0`] NS_P55L51_REAL_IN_DOM) THEN
        ASM_SIMP_TAC[REAL_ABS_0; REAL_POS]];
      REWRITE_TAC[p51_rr; p410a_Un] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_ADD THEN CONJ_TAC THENL
       [REWRITE_TAC[NS_T46P410A_CREAL; REAL_CX]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_MUL THEN REWRITE_TAC[REAL_CX] THEN
      SUBGOAL_THEN `p51_rr (&5) ((S:num->real^1->complex->complex) 2)` MP_TAC THENL
       [ASM_MESON_TAC[p51_famr]; ALL_TAC] THEN
      REWRITE_TAC[p51_rr] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410D_IN_SCALED THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    REWRITE_TAC[p410_natU; p51_sl; p410a_Un] THEN
    SUBGOAL_THEN `(u:real^2->real^1) (vector[Lam * (w:real^2)$1; w$2]) =
                  p51_sl ((S:num->real^1->complex->complex) 2) (vector[Lam * w$1; w$2])`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN
      ASM_SIMP_TAC[REAL_LT_MUL] THEN
      UNDISCH_TAC `(w:real^2)$1 < (&23 / &5) / Lam` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[p51_sl; VECTOR_2; LIFT_DROP; GSYM LIFT_CMUL] THEN
    REWRITE_TAC[RE_ADD; RE_MUL_CX; NS_T46P410A_CREAL; RE_CX] THEN
    AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_T46P410A_FN_RR = prove
 (`!h j0 sg Lam C (S:num->real^1->complex->complex).
     &0 < sg /\ &0 < Lam /\ p51_rr (&5) (S 0) ==> p51_rr (&5 / Lam) (p410a_Fn h j0 sg Lam C S)`,
  REWRITE_TAC[p51_rr; p410a_Fn] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_MUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410A_CPHIS_REAL; GSYM CX_MUL; REAL_CX]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410D_IN_SCALED THEN ASM_REWRITE_TAC[]);;

let NS_T46P410A_PRESS_REP = prove
 (`!h j0 sg (Pi0:real->real) O (G:complex->complex) Lam C r
    (S:num->real^1->complex->complex) (Phi:real^2->real^1).
     &0 < sg /\ &0 < Lam /\ &0 < C /\ &0 < r /\
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     G holomorphic_on p51_odom r /\ (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta)) /\
     (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) holomorphic_on p51_odom r /\
     p51_famr (&5) (p51_odom r) (S 0) /\ smooth_map_on (:real^2) Phi /\
     (!w:real^2. &0 < w$1 /\ w$1 < &23 / &5 /\ abs(w$2) < &1 ==> Phi w = p51_sl (S 0) w)
     ==> !l w. ALL (\i. i = 1 \/ i = 2) l /\ w IN ns_bp_cstrip (&0) ((&41 / &10) / Lam)
               ==> iterated_partial l (p410_press Pi0 (p410_natF h j0 sg Lam C Phi)) w =
                   lift(Re(p51_DL (&5 / Lam) l (p410a_Pn G h j0 sg Lam C S) (lift(w$1)) (Cx(w$2)))) /\
                   real(p51_DL (&5 / Lam) l (p410a_Pn G h j0 sg Lam C S) (lift(w$1)) (Cx(w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `O:real^1->bool` NS_T46P410_LINE_THICK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `r:real`; `&9 / &2`;
                 `S:num->real^1->complex->complex`; `Phi:real^2->real^1`] NS_T46P410A_NATF_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC NS_T46P410A_CLOSED_LISTS THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `(&9 / &2) / Lam`;
                        `ns_bp_box (-- &1) ((&9 / &2) / Lam + &1) (&1 + e)`] THEN
  REWRITE_TAC[NS_T46P410_BOX_OPEN] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    REWRITE_TAC[p51_famr] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:complex->complex`; `h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`;
                     `&5`; `r:real`; `S:num->real^1->complex->complex`; `vec 0:real^1`; `Cx(&0)`]
                    NS_T46P410A_PN_VALS) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC; ASM_MESON_TAC[p51_famr];
        REWRITE_TAC[NS_T46P410A_IN_IB; DROP_VEC; REAL_LE_REFL] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        MP_TAC(SPECL [`r:real`; `&0`] NS_P55L51_REAL_IN_DOM) THEN
        ASM_SIMP_TAC[REAL_ABS_0; REAL_POS]];
      ALL_TAC] THEN
    SUBGOAL_THEN `p51_rr (&5 / Lam)
                   (p51_fM 0 (\X z. p410a_Fn h j0 sg Lam C (S:num->real^1->complex->complex) X z *
                                    p410a_Fn h j0 sg Lam C S X z))` MP_TAC THENL
     [MATCH_MP_TAC NS_T46P410A_RR_FM THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN
        MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `&5`; `r:real`;
                       `S:num->real^1->complex->complex`; `vec 0:real^1`; `Cx(&0)`]
                      NS_T46P410A_FN_VALS) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [REAL_ARITH_TAC; ASM_MESON_TAC[p51_famr];
          REWRITE_TAC[NS_T46P410A_IN_IB; DROP_VEC; REAL_LE_REFL] THEN
          MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
          MP_TAC(SPECL [`r:real`; `&0`] NS_P55L51_REAL_IN_DOM) THEN
          ASM_SIMP_TAC[REAL_ABS_0; REAL_POS]];
        MATCH_MP_TAC NS_P55L51_RR_MUL THEN REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC NS_T46P410A_FN_RR THEN ASM_MESON_TAC[p51_famr]];
      ALL_TAC] THEN
    REWRITE_TAC[p51_rr; p410a_Pn] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_ADD THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_CX]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_MUL THEN REWRITE_TAC[REAL_CX] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_T46P410_PRESS_SMOOTH THEN EXISTS_TAC `O:real^1->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_SIMP_TAC[NS_T46P410A_NATF_SMOOTH; SUBSET_UNIV]];
    REWRITE_TAC[SUBSET; ns_bp_cstrip; ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  REWRITE_TAC[p410_press; p51_sl; p410a_Pn; LIFT_DROP] THEN
  SUBGOAL_THEN `(G:complex->complex)(Cx((w:real^2)$2)) = Cx(Pi0(w$2))` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_CX] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_T46P410A_AVG_RE THEN
  MAP_EVERY EXISTS_TAC [`&5 / Lam`; `p51_odom r`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FCONT_MUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN
    MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `&5`; `r:real`;
                   `S:num->real^1->complex->complex`; `vec 0:real^1`; `Cx(&0)`]
                  NS_T46P410A_FN_VALS) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC; ASM_MESON_TAC[p51_famr];
      REWRITE_TAC[NS_T46P410A_IN_IB; DROP_VEC; REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`r:real`; `&0`] NS_P55L51_REAL_IN_DOM) THEN
      ASM_SIMP_TAC[REAL_ABS_0; REAL_POS]];
    REWRITE_TAC[NS_T46P410A_IN_IB; LIFT_DROP] THEN
    SUBGOAL_THEN `(w:real^2)$1 <= &5 / Lam` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&9 / &2) / Lam` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV2_EQ] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MP_TAC(SPECL [`r:real`; `(w:real^2)$2`] NS_P55L51_REAL_IN_DOM) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `vector[s * (w:real^2)$1; w$2]:real^2`] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `p410_natF h j0 sg Lam C Phi`)) (concl th))) THEN
  REWRITE_TAC[ALL; p51_DL; iterated_partial; VECTOR_2] THEN ANTS_TAC THENL
   [REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(w:real^2)$1` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[p410_sq; LIFT_DROP; LIFT_EQ] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o ONCE_DEPTH_CONV) [GSYM th]) THEN
  REWRITE_TAC[GSYM CX_MUL; RE_CX; REAL_POW_2]);;

(* Common facts at a real point for the sfree identities.                     *)
let NS_T46P410A_PT_FACTS = prove
 (`!h j0 sg (G:complex->complex) Om r Lam C t.
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ &0 < Lam /\ &0 < C /\ &0 < r /\
     open Om /\ G holomorphic_on Om /\ p51_cdom (&4 * r) SUBSET Om /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z)) /\
     abs t <= &1
     ==> Cx t IN p51_odom r /\
         ~(p410a_cL h (Cx t) = Cx(&0)) /\ ~(p410a_cQ h j0 sg (Cx t) = Cx(&0)) /\
         (!j. p410a_kcs h j0 sg G j holomorphic_on p51_odom r) /\
         p410a_qf h j0 sg Lam C holomorphic_on p51_odom r /\
         G holomorphic_on p51_odom r /\
         (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) holomorphic_on p51_odom r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_odom r SUBSET p51_odom (&4 * r) /\ p51_odom (&4 * r) SUBSET Om`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN ASM_REAL_ARITH_TAC;
      ASM_MESON_TAC[NS_P55L51_ODOM_CDOM; SUBSET_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx t IN p51_odom r /\ Cx t IN p51_cdom (&4 * r)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`r:real`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
    MP_TAC(SPECL [`&4 * r`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `Cx t` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `&1 / &2 < norm(p410a_cL h (Cx t))` THEN ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx t` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `sg pow 2 / &2 < norm(p410a_cQ h j0 sg (Cx t))` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
    MP_TAC(SPEC `sg:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `p51_odom (&4 * r)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                  `r:real`] NS_T46P410A_KCS_HOLO) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `p51_odom (&4 * r)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410A_QF_HOLO THEN
    MAP_EVERY EXISTS_TAC [`G:complex->complex`; `Om:complex->bool`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_TRANS];
    MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                  `r:real`] NS_T46P410A_COEF_HOLO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET]]);;

(* The first stress-free equation at the family level.                       *)
let NS_T46P410A_SFREE_C1 = prove
 (`!h j0 sg (G:complex->complex) Om r Lam C (S:num->real^1->complex->complex) x t.
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ &0 < Lam /\ &0 < C /\ &0 < r /\
     open Om /\ G holomorphic_on Om /\ p51_cdom (&4 * r) SUBSET Om /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z)) /\
     (!i. i <= 3 ==> p51_fam (&5) (p51_odom r) (S i)) /\
     p410a_inteq (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C) (inv Lam) (&5) r S /\
     x IN interval[vec 0,lift(&5 / Lam)] /\ abs t <= &1
     ==> --(Cx(&2) * p410a_cL h (Cx t) *
            (Cx(drop x) * p51_fD (&5 / Lam) (p51_fD (&5 / Lam) (p410a_Fn h j0 sg Lam C S)) x (Cx t) +
             Cx(&2) * p51_fD (&5 / Lam) (p410a_Fn h j0 sg Lam C S) x (Cx t))) =
         --((Cx(&1) - Cx(&2) * Cx(&1 / &2 - h) * Cx t * p51_fM 0 (p410a_Un j0 Lam S) x (Cx t) -
             p410a_cd (Cx t) * p51_fM 0 (p51_fZ (p410a_Un j0 Lam S)) x (Cx t)) *
            (p410a_Fn h j0 sg Lam C S x (Cx t) +
             Cx(drop x) * p51_fD (&5 / Lam) (p410a_Fn h j0 sg Lam C S) x (Cx t))) -
         Cx h * (Cx(&1) - Cx(&2) * Cx t * p410a_Un j0 Lam S x (Cx t)) *
           p410a_Fn h j0 sg Lam C S x (Cx t) -
         (Cx(&1 / &2 - h) * Cx t + p410a_cd (Cx t) * p410a_Un j0 Lam S x (Cx t)) *
           p51_fZ (p410a_Fn h j0 sg Lam C S) x (Cx t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                `r:real`; `Lam:real`; `C:real`; `t:real`] NS_T46P410A_PT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Lam % x IN interval[vec 0,lift(&5)]` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410D_IN_SCALED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `&5`; `r:real`;
                 `S:num->real^1->complex->complex`; `x:real^1`; `Cx t`] NS_T46P410A_FN_VALS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `0 <= 3`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`j0:real`; `Lam:real`; `&5`; `r:real`;
                 `S:num->real^1->complex->complex`; `x:real^1`; `Cx t`] NS_T46P410A_UN_VALS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `2 <= 3`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p410a_kcs h j0 sg (G:complex->complex)`; `p410a_qf h j0 sg Lam C`; `inv Lam`;
                 `&5`; `r:real`; `S:num->real^1->complex->complex`; `Lam % x:real^1`; `Cx t`]
                NS_T46P410A_INTEQ_ODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "S1" (CONJUNCT1 th) THEN
                       LABEL_TAC "ODE1" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN `p51_fZ (p51_fM 0 ((S:num->real^1->complex->complex) 2)) (Lam % x) (Cx t) =
                p51_fM 0 (p51_fZ (S 2)) (Lam % x) (Cx t)` (LABEL_TAC "FZM") THENL
   [MATCH_MP_TAC NS_P55L51_FZ_M THEN MAP_EVERY EXISTS_TAC [`&5`; `p51_odom r`] THEN
    ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN; NS_P55L51_FAM_FCONT; ARITH_RULE `2 <= 3`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Cx t`; `Cx h`; `Cx(&1 / &2 - h)`; `p410a_cL h (Cx t)`; `p410a_cd (Cx t)`;
    `p410a_cU j0 (Cx t)`; `p410a_cchi h j0 sg (Cx t)`; `p410a_czeta h j0 sg (Cx t)`;
    `p410a_cH h j0 (Cx t)`; `Cx Lam`; `Cx(inv Lam)`;
    `Cx(inv C) * p410a_cphis h j0 sg Lam (Cx t)`;
    `complex_derivative (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) (Cx t)`;
    `(S:num->real^1->complex->complex) 0 (Lam % x) (Cx t)`;
    `p51_fD (&5) ((S:num->real^1->complex->complex) 0) (Lam % x) (Cx t)`;
    `p51_fD (&5) (p51_fD (&5) ((S:num->real^1->complex->complex) 0)) (Lam % x) (Cx t)`;
    `p51_fZ ((S:num->real^1->complex->complex) 0) (Lam % x) (Cx t)`;
    `(S:num->real^1->complex->complex) 2 (Lam % x) (Cx t)`;
    `p51_fM 0 ((S:num->real^1->complex->complex) 2) (Lam % x) (Cx t)`;
    `p51_fM 0 (p51_fZ ((S:num->real^1->complex->complex) 2)) (Lam % x) (Cx t)`;
    `Cx(drop(Lam % x))`; `Cx(drop x)`;
    `p410a_kcs h j0 sg (G:complex->complex) 0 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 1 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 2 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 3 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 4 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 5 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 6 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 7 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 8 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 9 (Cx t)`;
    `p410a_R1 (p410a_kcs h j0 sg (G:complex->complex)) (inv Lam) S (Lam % x) (Cx t)`]
   NS_T46P410A_ALG_E1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[DROP_CMUL; GSYM CX_MUL; CX_INJ] THEN
      UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC NS_T46P410A_CPHIS_DC THEN EXISTS_TAC `p51_odom r` THEN
      ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN];
      USE_THEN "ODE1" MP_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[p410a_R1; p410a_Bu] THEN USE_THEN "S1" SUBST1_TAC THEN
      USE_THEN "FZM" SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[p410a_kcs; p410a_cW] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CX_MUL] THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs; p410a_cW] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CX_MUL] THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CX_MUL] THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_czeta; p410a_cchi] THEN
      UNDISCH_TAC `~(p410a_cQ h j0 sg (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_cH] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[p410a_Un] THEN CONV_TAC COMPLEX_RING);;

(* The second stress-free equation at the family level.                      *)
let NS_T46P410A_SFREE_C2 = prove
 (`!h j0 sg (G:complex->complex) Om r Lam C (S:num->real^1->complex->complex) x t.
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ &0 < Lam /\ &0 < C /\ &0 < r /\
     open Om /\ G holomorphic_on Om /\ p51_cdom (&4 * r) SUBSET Om /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z)) /\
     (!i. i <= 3 ==> p51_fam (&5) (p51_odom r) (S i)) /\
     p410a_inteq (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C) (inv Lam) (&5) r S /\
     x IN interval[vec 0,lift(&5 / Lam)] /\ abs t <= &1
     ==> --(Cx(&2) * p410a_cL h (Cx t) *
            (Cx(drop x) * p51_fD (&5 / Lam) (p51_fD (&5 / Lam) (p410a_Un j0 Lam S)) x (Cx t) +
             p51_fD (&5 / Lam) (p410a_Un j0 Lam S) x (Cx t))) =
         --((Cx(&1) - Cx(&2) * Cx(&1 / &2 - h) * Cx t * p51_fM 0 (p410a_Un j0 Lam S) x (Cx t) -
             p410a_cd (Cx t) * p51_fM 0 (p51_fZ (p410a_Un j0 Lam S)) x (Cx t)) *
            Cx(drop x) * p51_fD (&5 / Lam) (p410a_Un j0 Lam S) x (Cx t)) -
         Cx(&1 / &2 + h) * (Cx(&1) - Cx(&2) * Cx t * p410a_Un j0 Lam S x (Cx t)) *
           p410a_Un j0 Lam S x (Cx t) -
         (Cx(&1 / &2 - h) * Cx t + p410a_cd (Cx t) * p410a_Un j0 Lam S x (Cx t)) *
           p51_fZ (p410a_Un j0 Lam S) x (Cx t) -
         p410a_cd (Cx t) * p51_fZ (p410a_Pn G h j0 sg Lam C S) x (Cx t) +
         Cx(&4) * Cx(&1 / &2 + h) * Cx t * p410a_Pn G h j0 sg Lam C S x (Cx t) +
         Cx(&2) * Cx t * Cx(drop x) * p51_fD (&5 / Lam) (p410a_Pn G h j0 sg Lam C S) x (Cx t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                `r:real`; `Lam:real`; `C:real`; `t:real`] NS_T46P410A_PT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Lam % x IN interval[vec 0,lift(&5)]` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410D_IN_SCALED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j0:real`; `Lam:real`; `&5`; `r:real`;
                 `S:num->real^1->complex->complex`; `x:real^1`; `Cx t`] NS_T46P410A_UN_VALS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `2 <= 3`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G:complex->complex`; `h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `&5`;
                 `r:real`; `S:num->real^1->complex->complex`; `x:real^1`; `Cx t`]
                NS_T46P410A_PN_VALS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `0 <= 3`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p410a_kcs h j0 sg (G:complex->complex)`; `p410a_qf h j0 sg Lam C`; `inv Lam`;
                 `&5`; `r:real`; `S:num->real^1->complex->complex`; `Lam % x:real^1`; `Cx t`]
                NS_T46P410A_INTEQ_ODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "S3" (CONJUNCT1(CONJUNCT2 th)) THEN
                       LABEL_TAC "ODE2" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN `p51_fZ (p51_fM 0 ((S:num->real^1->complex->complex) 2)) (Lam % x) (Cx t) =
                p51_fM 0 (p51_fZ (S 2)) (Lam % x) (Cx t)` (LABEL_TAC "FZM") THENL
   [MATCH_MP_TAC NS_P55L51_FZ_M THEN MAP_EVERY EXISTS_TAC [`&5`; `p51_odom r`] THEN
    ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN; NS_P55L51_FAM_FCONT; ARITH_RULE `2 <= 3`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_fZ (\X z. p410a_qf h j0 sg Lam C z *
                  p51_famI (\X z. (S:num->real^1->complex->complex) 0 X z * S 0 X z) X z)
           (Lam % x) (Cx t) =
    complex_derivative (p410a_qf h j0 sg Lam C) (Cx t) *
      p51_famI (\X z. S 0 X z * S 0 X z) (Lam % x) (Cx t) +
    p410a_qf h j0 sg Lam C (Cx t) * p51_fZ (p51_famI (\X z. S 0 X z * S 0 X z)) (Lam % x) (Cx t)`
  (LABEL_TAC "FZQ") THENL
   [MATCH_MP_TAC NS_T46P410A_FZ_CMUL THEN MAP_EVERY EXISTS_TAC [`&5`; `p51_odom r`] THEN
    ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN
    MATCH_MP_TAC NS_T46P410A_FAM_FAMI THEN REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_P55L51_FAM_MUL THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 3`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Cx t`; `Cx h`; `Cx(&1 / &2 - h)`; `Cx(&1 / &2 + h)`; `p410a_cL h (Cx t)`; `p410a_cd (Cx t)`;
    `p410a_cU j0 (Cx t)`; `p410a_cH h j0 (Cx t)`; `Cx Lam`; `Cx(inv Lam)`;
    `Cx(inv C) * p410a_cphis h j0 sg Lam (Cx t)`;
    `(S:num->real^1->complex->complex) 0 (Lam % x) (Cx t)`;
    `(S:num->real^1->complex->complex) 2 (Lam % x) (Cx t)`;
    `p51_fD (&5) ((S:num->real^1->complex->complex) 2) (Lam % x) (Cx t)`;
    `p51_fD (&5) (p51_fD (&5) ((S:num->real^1->complex->complex) 2)) (Lam % x) (Cx t)`;
    `p51_fZ ((S:num->real^1->complex->complex) 2) (Lam % x) (Cx t)`;
    `p51_fM 0 ((S:num->real^1->complex->complex) 2) (Lam % x) (Cx t)`;
    `p51_fM 0 (p51_fZ ((S:num->real^1->complex->complex) 2)) (Lam % x) (Cx t)`;
    `Cx(drop(Lam % x))`; `Cx(drop x)`;
    `p410a_kcs h j0 sg (G:complex->complex) 2 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 3 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 5 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 7 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 8 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 9 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 10 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 11 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 12 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 13 (Cx t)`;
    `p410a_kcs h j0 sg (G:complex->complex) 14 (Cx t)`;
    `p410a_R2 (p410a_kcs h j0 sg (G:complex->complex)) (p410a_qf h j0 sg Lam C) (inv Lam) S
              (Lam % x) (Cx t)`;
    `(G:complex->complex) (Cx t)`; `complex_derivative (G:complex->complex) (Cx t)`;
    `p410a_qf h j0 sg Lam C (Cx t)`; `complex_derivative (p410a_qf h j0 sg Lam C) (Cx t)`;
    `p51_famI (\X z. (S:num->real^1->complex->complex) 0 X z * S 0 X z) (Lam % x) (Cx t)`;
    `p51_fZ (p51_famI (\X z. (S:num->real^1->complex->complex) 0 X z * S 0 X z)) (Lam % x) (Cx t)`]
   NS_T46P410A_ALG_E2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[DROP_CMUL; GSYM CX_MUL; CX_INJ] THEN
      UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
      USE_THEN "ODE2" MP_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[p410a_R2; p410a_Bu] THEN USE_THEN "S3" SUBST1_TAC THEN
      USE_THEN "FZM" SUBST1_TAC THEN USE_THEN "FZQ" SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[p410a_kcs; p410a_cW] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CX_MUL] THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CX_MUL] THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CX_MUL] THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_kcs; p410a_cZ] THEN CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(p410a_cL h (Cx t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[p410a_qf];
      REWRITE_TAC[p410a_cH] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(inv Lam) * Cx Lam = Cx(&1)` MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_qf h j0 sg Lam C (Cx t) = (Cx(inv C) * p410a_cphis h j0 sg Lam (Cx t)) pow 2`
  MP_TAC THENL [REWRITE_TAC[p410a_qf]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[p410a_Un] THEN CONV_TAC COMPLEX_RING);;

let NS_T46P410A_AVG_CX = prove
 (`!B O (f:real^2->real^1) (Fm:real^1->complex->complex) X eta.
     p51_fcont B O Fm /\ lift X IN interval[vec 0,lift B] /\ Cx eta IN O /\
     (!s. &0 <= s /\ s <= &1
          ==> f(vector[s * X; eta]) = lift(Re(Fm (lift(s * X)) (Cx eta))) /\
              real(Fm (lift(s * X)) (Cx eta)))
     ==> Cx(ns_avg f X eta) = p51_fM 0 Fm (lift X) (Cx eta)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `f:real^2->real^1`; `Fm:real^1->complex->complex`;
                 `X:real`; `eta:real`] NS_T46P410A_AVG_RE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM REAL] THEN REWRITE_TAC[p51_fM] THEN
  MP_TAC(ISPEC `\t:real^1. Cx(drop t pow 0) * (Fm:real^1->complex->complex) (drop t % lift X) (Cx eta)`
               NS_T46P410A_INTEGRAL_REAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN STRIP_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC REAL_MUL THEN REWRITE_TAC[REAL_CX; GSYM LIFT_CMUL] THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_CX]]);;

(* The atoms of the stress-free equations as family values.                  *)
let NS_T46P410A_UN_FAM = prove
 (`!j0 Lam r (S:num->real^1->complex->complex).
     &0 < Lam /\ &0 < r /\ p51_fam (&5) (p51_odom r) (S 2)
     ==> p51_fam (&5 / Lam) (p51_odom r) (p410a_Un j0 Lam S) /\
         p51_fam (&5 / Lam) (p51_odom r) (p51_fZ (p410a_Un j0 Lam S))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j0:real`; `Lam:real`; `&5`; `r:real`; `S:num->real^1->complex->complex`;
                 `vec 0:real^1`; `Cx(&0)`] NS_T46P410A_UN_VALS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      REWRITE_TAC[NS_T46P410A_IN_IB; DROP_VEC; REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`r:real`; `&0`] NS_P55L51_REAL_IN_DOM) THEN
      ASM_SIMP_TAC[REAL_ABS_0; REAL_POS]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_FAM_FZ THEN
  ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC);;

let ATOM_TAC lab l =
  REWRITE_TAC[ns_pv; ns_pX; ns_peta; p410_pXX] THEN
  USE_THEN lab (MP_TAC o SPECL [l; `vector[X; eta]:real^2`]) THEN
  REWRITE_TAC[ALL; VECTOR_2; ARITH] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "H" (MP_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[iterated_partial; p51_DL; ARITH];;

let AVG_TAC lab l =
  MATCH_MP_TAC NS_T46P410A_AVG_CX THEN MAP_EVERY EXISTS_TAC [`&5 / Lam`; `p51_odom r`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN
    MP_TAC(ISPECL [`j0:real`; `Lam:real`; `r:real`; `S:num->real^1->complex->complex`]
                  NS_T46P410A_UN_FAM) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[p51_famr]; SIMP_TAC[]];
    REWRITE_TAC[NS_T46P410A_IN_IB; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`r:real`; `eta:real`] NS_P55L51_REAL_IN_DOM) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    USE_THEN lab (MP_TAC o SPECL [l; `vector[s * X; eta]:real^2`]) THEN
    REWRITE_TAC[ALL; VECTOR_2; ARITH] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[iterated_partial; p51_DL; ARITH]];;

let NS_T46P410A_SFREE_ATOMS = prove
 (`!h j0 sg (Pi0:real->real) O (G:complex->complex) r Lam C
    (S:num->real^1->complex->complex) (Phi:real^2->real^1) (u:real^2->real^1) X eta.
     &0 < sg /\ &0 < Lam /\ &0 < C /\ &0 < r /\
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     G holomorphic_on p51_odom r /\ (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta)) /\
     (\z. Cx(inv C) * p410a_cphis h j0 sg Lam z) holomorphic_on p51_odom r /\
     p51_famr (&5) (p51_odom r) (S 0) /\ p51_famr (&5) (p51_odom r) (S 2) /\
     smooth_map_on (:real^2) Phi /\ smooth_map_on (:real^2) u /\
     (!w:real^2. &0 < w$1 /\ w$1 < &23 / &5 /\ abs(w$2) < &1
                 ==> Phi w = p51_sl (S 0) w /\ u w = p51_sl (S 2) w) /\
     &0 <= X /\ Lam * X <= &41 / &10 /\ abs eta <= &1
     ==> Cx(ns_pv (p410_natF h j0 sg Lam C Phi) X eta) =
           p410a_Fn h j0 sg Lam C S (lift X) (Cx eta) /\
         Cx(ns_pX (p410_natF h j0 sg Lam C Phi) X eta) =
           p51_fD (&5 / Lam) (p410a_Fn h j0 sg Lam C S) (lift X) (Cx eta) /\
         Cx(p410_pXX (p410_natF h j0 sg Lam C Phi) X eta) =
           p51_fD (&5 / Lam) (p51_fD (&5 / Lam) (p410a_Fn h j0 sg Lam C S)) (lift X) (Cx eta) /\
         Cx(ns_peta (p410_natF h j0 sg Lam C Phi) X eta) =
           p51_fZ (p410a_Fn h j0 sg Lam C S) (lift X) (Cx eta) /\
         Cx(ns_pv (p410_natU j0 Lam u) X eta) = p410a_Un j0 Lam S (lift X) (Cx eta) /\
         Cx(ns_pX (p410_natU j0 Lam u) X eta) =
           p51_fD (&5 / Lam) (p410a_Un j0 Lam S) (lift X) (Cx eta) /\
         Cx(p410_pXX (p410_natU j0 Lam u) X eta) =
           p51_fD (&5 / Lam) (p51_fD (&5 / Lam) (p410a_Un j0 Lam S)) (lift X) (Cx eta) /\
         Cx(ns_peta (p410_natU j0 Lam u) X eta) = p51_fZ (p410a_Un j0 Lam S) (lift X) (Cx eta) /\
         Cx(ns_avg (p410_natU j0 Lam u) X eta) = p51_fM 0 (p410a_Un j0 Lam S) (lift X) (Cx eta) /\
         Cx(ns_avg_eta (p410_natU j0 Lam u) X eta) =
           p51_fM 0 (p51_fZ (p410a_Un j0 Lam S)) (lift X) (Cx eta) /\
         Cx(ns_pv (p410_press Pi0 (p410_natF h j0 sg Lam C Phi)) X eta) =
           p410a_Pn G h j0 sg Lam C S (lift X) (Cx eta) /\
         Cx(ns_pX (p410_press Pi0 (p410_natF h j0 sg Lam C Phi)) X eta) =
           p51_fD (&5 / Lam) (p410a_Pn G h j0 sg Lam C S) (lift X) (Cx eta) /\
         Cx(ns_peta (p410_press Pi0 (p410_natF h j0 sg Lam C Phi)) X eta) =
           p51_fZ (p410a_Pn G h j0 sg Lam C S) (lift X) (Cx eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Lam:real`; `C:real`; `r:real`; `&41 / &10`;
                 `S:num->real^1->complex->complex`; `Phi:real^2->real^1`] NS_T46P410A_NATF_REP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN REAL_ARITH_TAC; DISCH_THEN(LABEL_TAC "RF")] THEN
  MP_TAC(ISPECL [`j0:real`; `Lam:real`; `r:real`; `&41 / &10`;
                 `S:num->real^1->complex->complex`; `u:real^2->real^1`] NS_T46P410A_NATU_REP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN REAL_ARITH_TAC; DISCH_THEN(LABEL_TAC "RU")] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Pi0:real->real`; `O:real^1->bool`;
                 `G:complex->complex`; `Lam:real`; `C:real`; `r:real`;
                 `S:num->real^1->complex->complex`; `Phi:real^2->real^1`] NS_T46P410A_PRESS_REP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "RP")] THEN
  SUBGOAL_THEN `!s. &0 <= s /\ s <= &1
                    ==> vector[s * X; eta]:real^2 IN ns_bp_cstrip (&0) ((&41 / &10) / Lam)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Lam * X:real` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(s * X) * Lam = s * (Lam * X)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[X; eta]:real^2 IN ns_bp_cstrip (&0) ((&41 / &10) / Lam)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_MUL_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!l (f:real^2->real^1) (Fm:real^1->complex->complex).
                  (iterated_partial l f (vector[X; eta]) =
                   lift(Re(p51_DL (&5 / Lam) l Fm (lift X) (Cx eta))) /\
                   real(p51_DL (&5 / Lam) l Fm (lift X) (Cx eta)))
                  ==> Cx(drop(iterated_partial l f (vector[X; eta]))) =
                      p51_DL (&5 / Lam) l Fm (lift X) (Cx eta)`
  (LABEL_TAC "H") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN ASM_REWRITE_TAC[GSYM REAL]; ALL_TAC] THEN
  REWRITE_TAC[NS_AVG_ETA_EQ] THEN
  REPEAT CONJ_TAC THENL
   [ATOM_TAC "RF" `[]:num list`; ATOM_TAC "RF" `[1]`; ATOM_TAC "RF" `[1;1]`; ATOM_TAC "RF" `[2]`;
    ATOM_TAC "RU" `[]:num list`; ATOM_TAC "RU" `[1]`; ATOM_TAC "RU" `[1;1]`; ATOM_TAC "RU" `[2]`;
    AVG_TAC "RU" `[]:num list`; AVG_TAC "RU" `[2]`;
    ATOM_TAC "RP" `[]:num list`; ATOM_TAC "RP" `[1]`; ATOM_TAC "RP" `[2]`]);;

(* The profile (B.12) solves the stress-free equations (B.15).               *)
let NS_T46P410A_SFREE_OF = prove
 (`!h j0 sg (Pi0:real->real) O Om (G:complex->complex) r Lam C
    (S:num->real^1->complex->complex) (Phi:real^2->real^1) (u:real^2->real^1).
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ &0 < Lam /\ &0 < C /\ &0 < r /\
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     open Om /\ G holomorphic_on Om /\ (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta)) /\
     p51_cdom (&4 * r) SUBSET Om /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z)) /\
     (!i. i <= 3 ==> p51_famr (&5) (p51_odom r) (S i)) /\
     p410a_inteq (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C) (inv Lam) (&5) r S /\
     smooth_map_on (:real^2) Phi /\ smooth_map_on (:real^2) u /\
     (!w:real^2. &0 < w$1 /\ w$1 < &23 / &5 /\ abs(w$2) < &1
                 ==> Phi w = p51_sl (S 0) w /\ u w = p51_sl (S 2) w) /\
     (!Y eta. &0 <= Y /\ Y <= &41 / &10 /\ abs eta <= &1 ==> &0 < drop(Phi(vector[Y; eta])))
     ==> !X eta. &0 <= X /\ Lam * X <= &41 / &10 /\ abs eta <= &1
                 ==> p410_sfree h Pi0 (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                `r:real`; `Lam:real`; `C:real`; `eta:real`] NS_T46P410A_PT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= 3 ==> p51_fam (&5) (p51_odom r) ((S:num->real^1->complex->complex) i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[p51_famr]; ALL_TAC] THEN
  SUBGOAL_THEN `lift X IN interval[vec 0,lift(&5 / Lam)]` ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46P410A_IN_IB; LIFT_DROP] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Pi0:real->real`; `O:real^1->bool`;
                 `G:complex->complex`; `r:real`; `Lam:real`; `C:real`;
                 `S:num->real^1->complex->complex`; `Phi:real^2->real^1`; `u:real^2->real^1`;
                 `X:real`; `eta:real`] NS_T46P410A_SFREE_ATOMS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `0 <= 3 /\ 2 <= 3`]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "AT") THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                 `r:real`; `Lam:real`; `C:real`; `S:num->real^1->complex->complex`;
                 `lift X`; `eta:real`] NS_T46P410A_SFREE_C1) THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                 `r:real`; `Lam:real`; `C:real`; `S:num->real^1->complex->complex`;
                 `lift X`; `eta:real`] NS_T46P410A_SFREE_C2) THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "AT" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[NS_T46P410A_CREAL; LIFT_DROP] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; GSYM CX_SUB; GSYM CX_NEG; CX_INJ] THEN
  DISCH_THEN(LABEL_TAC "R2") THEN DISCH_THEN(LABEL_TAC "R1") THEN
  SUBGOAL_THEN `~(ns_pv (p410_natF h j0 sg Lam C Phi) X eta = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pv; p410_natF; LIFT_DROP; VECTOR_2] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[p410_phis; REAL_EXP_POS_LT]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p410_sfree; ns_profSq; ns_profl; ns_profW; ns_profHc; ns_profSn] THEN
  CONJ_TAC THENL
   [USE_THEN "R1" MP_TAC THEN
    UNDISCH_TAC `~(ns_pv (p410_natF h j0 sg Lam C Phi) X eta = &0)` THEN CONV_TAC REAL_FIELD;
    USE_THEN "R2" MP_TAC THEN CONV_TAC REAL_RING]);;

(* ========================================================================= *)
(* Fragment f14 (Prop B.2, part 14): the holomorphic collars, the profile    *)
(* clauses of p410_natprof, and the assembly of NS_T46P410_B2.               *)
(* ========================================================================= *)

(* A represented profile has a holomorphic collar.                            *)
let NS_T46P410A_HCOL_OF = prove
 (`!B r c d (Fm:real^1->complex->complex) (f:real^2->real^1) V.
     &0 < c /\ c < d /\ d <= B /\ &0 < r /\ p51_famr B (p51_odom r) Fm /\
     open V /\ smooth_map_on V f /\ ns_bp_cstrip (&0) d SUBSET V /\
     (!w:real^2. &0 < w$1 /\ w$1 < d /\ abs(w$2) < &1 ==> f w = p51_sl Fm w)
     ==> p410_hcol (&0) c f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `r:real`; `c:real`; `d:real`; `Fm:real^1->complex->complex`;
                 `f:real^2->real^1`; `V:real^2->bool`] NS_T46P410A_CLOSED_LISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "CL") THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p410_hcol] THEN EXISTS_TAC `p51_odom (r / &2)` THEN
  REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(SPECL [`r / &2`; `eta:real`] NS_P55L51_REAL_IN_DOM) THEN
    ASM_SIMP_TAC[REAL_HALF];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `p51_fam B (p51_odom r) (p51_DL B l (Fm:real^1->complex->complex))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FAM_DL THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
    ASM_MESON_TAC[p51_famr];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L51_FAM_FCONT) THEN
  REWRITE_TAC[p51_fcont] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_odom (r / &2) SUBSET p51_cdom (r / &2) /\ p51_cdom (r / &2) SUBSET p51_odom r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L51_ODOM_CDOM] THEN MATCH_MP_TAC NS_P55L51_CDOM_ODOM THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `interval[vec 0,lift c] SUBSET interval[vec 0:real^1,lift B]` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `bounded(IMAGE (\p:real^(1,2)finite_sum. p51_DL B l (Fm:real^1->complex->complex) (fstcart p) (sndcart p))
                  (interval[vec 0,lift c] PCROSS p51_cdom (r / &2)))`
  MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0:real^1,lift B] PCROSS p51_odom r` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC PCROSS_MONO THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COMPACT_PCROSS THEN REWRITE_TAC[COMPACT_INTERVAL] THEN
      MATCH_MP_TAC NS_P55L51_CDOM_COMPACT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE; FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MAP_EVERY EXISTS_TAC [`\Y z. p51_DL B l (Fm:real^1->complex->complex) (lift Y) z`; `b:real`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `Y:real` THEN STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `p51_odom r` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_T46P410A_IN_IB; LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC;
      ASM SET_TAC[]];
    REWRITE_TAC[LIFT_DROP; ETA_AX; LIFT_NUM] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[vec 0:real^1,lift B] PCROSS p51_odom r` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PCROSS_MONO THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[NS_T46P410A_IN_IB; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    REPEAT STRIP_TAC THEN
    USE_THEN "CL" (MP_TAC o SPECL [`l:num list`; `vector[Y; eta]:real^2`]) THEN
    REWRITE_TAC[NS_T46P410_IN_CSTRIP; VECTOR_2] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[GSYM REAL]]);;

(* The cutoff chi takes values in [0, 1].                                    *)
let NS_T46P410A_CHI_01 = prove
 (`!h j0 sg eta. &0 < sg ==> &0 <= p410_chi h j0 sg eta /\ p410_chi h j0 sg eta <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p410_chi] THEN
  SUBGOAL_THEN `&0 < p410_Hs h j0 eta pow 2 + sg pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_ADD THEN ASM_SIMP_TAC[REAL_LE_POW_2; REAL_POW_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_POW_2; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
  MP_TAC(SPEC `sg:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* The two leading orders W00, W02 are real on the real segment.             *)
let NS_T46P410A_ORD0_RR = prove
 (`!h j0 sg (G:complex->complex) (Pi0:real->real) Om q B.
     open Om /\ G holomorphic_on Om /\ (!s. abs s <= &1 ==> Cx s IN Om) /\
     (!s. abs s <= &1 ==> G(Cx s) = Cx(Pi0 s)) /\ &0 <= h /\ h < &1 / &100
     ==> p51_rr B (p410a_ord (p410a_kcs h j0 sg G) q 0 0) /\
         p51_rr B (p410a_ord (p410a_kcs h j0 sg G) q 0 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p51_rr] THEN CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `t:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Pi0:real->real`;
                 `Om:complex->bool`; `q:complex->complex`; `X:real^1`; `t:real`]
                NS_T46P410A_ORD0_REAL) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[REAL_CX]);;

(* The rescaled differences Dn = (S - W0) / eps.                            *)
let NS_T46P410A_DV_REL = prove
 (`!eps (W:num->num->real^1->complex->complex) i X z.
     ~(eps = &0) ==> Cx eps * p410a_dv eps W i X z = p410a_sv eps W i X z - W 0 i X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410a_dv; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; COMPLEX_MUL_LID]);;

let NS_T46P410A_DV_RR = prove
 (`!eps B (W:num->num->real^1->complex->complex) i.
     p51_rr B (p410a_sv eps W i) /\ p51_rr B (W 0 i) ==> p51_rr B (p410a_dv eps W i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_rr; p410a_dv] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_MUL THEN REWRITE_TAC[REAL_CX] THEN MATCH_MP_TAC REAL_SUB THEN
  ASM_SIMP_TAC[]);;

(* The (B.13) bounds for the Phi part: Phi - f0(Y chi) = eps Dn0 on the strip. *)
let NS_T46P410A_C5_PHI = prove
 (`!h j0 sg (Pi0:real->real) Om (G:complex->complex) r Lam q
    (S0:real^1->complex->complex) (D:real^1->complex->complex) (Phi:real^2->real^1)
    (Cb:num->num->real).
     &0 <= h /\ h < &1 / &100 /\ &0 < sg /\ &0 < Lam /\ &0 < r /\
     open Om /\ G holomorphic_on Om /\ (!s. abs s <= &1 ==> Cx s IN Om) /\
     (!s. abs s <= &1 ==> G(Cx s) = Cx(Pi0 s)) /\
     p51_famr (&5) (p51_odom r) D /\ smooth_map_on (:real^2) Phi /\
     (!w:real^2. &0 < w$1 /\ w$1 < &23 / &5 /\ abs(w$2) < &1 ==> Phi w = p51_sl S0 w) /\
     (!X z. Cx(inv Lam) * D X z = S0 X z - p410a_ord (p410a_kcs h j0 sg G) q 0 0 X z) /\
     (!a m x w. x IN interval[vec 0,lift(&5)] /\ w IN p51_cdom (r / &2)
                ==> norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1)) D x w) <= Cb a m)
     ==> !l Y eta. ALL (\i. i = 1 \/ i = 2) l /\ &0 <= Y /\ Y <= &41 / &10 /\ abs eta <= &1
                   ==> abs(drop(iterated_partial l
                         (\w:real^2. Phi w - lift(p410_f0(w$1 * p410_chi h j0 sg (w$2))))
                         (vector[Y; eta]))) <=
                       Cb (LENGTH(FILTER (\j. j = 1) l)) (LENGTH(FILTER (\j. j = 2) l)) / Lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!l. Cb (LENGTH(FILTER (\j. j = 1) l)) (LENGTH(FILTER (\j. j = 2) l)) / Lam =
                    inv Lam * Cb (LENGTH(FILTER (\j. j = 1) l)) (LENGTH(FILTER (\j. j = 2) l))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[real_div] THEN MATCH_ACCEPT_TAC REAL_MUL_SYM; ALL_TAC] THEN
  MP_TAC(ISPECL [`&5`; `r:real`; `&23 / &5`; `D:real^1->complex->complex`; `inv Lam`;
                 `\w:real^2. Phi w - lift(p410_f0(w$1 * p410_chi h j0 sg (w$2)))`;
                 `(:real^2)`; `Cb:num->num->real`] NS_T46P410A_B13_ONE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV;
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[REAL_LT_INV_EQ];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[OPEN_UNIV];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
    ASM_SIMP_TAC[OPEN_UNIV; NS_T46P410A_F0CHI_SMOOTH];
    REWRITE_TAC[SUBSET_UNIV];
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[p51_sl] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Pi0:real->real`;
                   `Om:complex->bool`; `q:complex->complex`; `lift((w:real^2)$1)`; `(w:real^2)$2`]
                  NS_T46P410A_ORD0_REAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[RE_SUB; RE_CX; LIFT_DROP; LIFT_SUB];
    ASM_REWRITE_TAC[]]);;

(* The (B.13) bounds for the u part: u + Y Zs / (2 Lh) = eps Dn2 on the strip. *)
let NS_T46P410A_C5_U = prove
 (`!h j0 sg (Pi0:real->real) O Om (G:complex->complex) r Lam q
    (S2:real^1->complex->complex) (D:real^1->complex->complex) (u:real^2->real^1)
    (Cb:num->num->real).
     &0 <= h /\ h < &1 / &100 /\ &0 < Lam /\ &0 < r /\
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     open Om /\ G holomorphic_on Om /\ (!s. abs s <= &1 ==> Cx s IN Om) /\
     (!s. abs s <= &1 ==> G(Cx s) = Cx(Pi0 s)) /\
     p51_famr (&5) (p51_odom r) D /\ smooth_map_on (:real^2) u /\
     (!w:real^2. &0 < w$1 /\ w$1 < &23 / &5 /\ abs(w$2) < &1 ==> u w = p51_sl S2 w) /\
     (!X z. Cx(inv Lam) * D X z = S2 X z - p410a_ord (p410a_kcs h j0 sg G) q 0 2 X z) /\
     (!a m x w. x IN interval[vec 0,lift(&5)] /\ w IN p51_cdom (r / &2)
                ==> norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1)) D x w) <= Cb a m)
     ==> !l Y eta. ALL (\i. i = 1 \/ i = 2) l /\ &0 <= Y /\ Y <= &41 / &10 /\ abs eta <= &1
                   ==> abs(drop(iterated_partial l
                         (\w:real^2. u w + lift(w$1 * p410_Zs h j0 Pi0 (w$2) /
                                                (&2 * ns_Lh h (w$2))))
                         (vector[Y; eta]))) <=
                       Cb (LENGTH(FILTER (\j. j = 1) l)) (LENGTH(FILTER (\j. j = 2) l)) / Lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!l. Cb (LENGTH(FILTER (\j. j = 1) l)) (LENGTH(FILTER (\j. j = 2) l)) / Lam =
                    inv Lam * Cb (LENGTH(FILTER (\j. j = 1) l)) (LENGTH(FILTER (\j. j = 2) l))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[real_div] THEN MATCH_ACCEPT_TAC REAL_MUL_SYM; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `Pi0:real->real`; `O:real^1->bool`]
                NS_T46P410A_ZS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&5`; `r:real`; `&23 / &5`; `D:real^1->complex->complex`; `inv Lam`;
                 `\w:real^2. u w + lift(w$1 * p410_Zs h j0 Pi0 (w$2) / (&2 * ns_Lh h (w$2)))`;
                 `{w:real^2 | lift(w$2) IN O /\ abs(w$2) < &2}`; `Cb:num->num->real`]
                NS_T46P410A_B13_ONE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV;
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[REAL_LT_INV_EQ];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REAL_ARITH_TAC];
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[p51_sl] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Pi0:real->real`;
                   `Om:complex->bool`; `q:complex->complex`; `lift((w:real^2)$1)`; `(w:real^2)$2`]
                  NS_T46P410A_ORD0_REAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    REWRITE_TAC[RE_SUB; RE_CX; LIFT_DROP; GSYM LIFT_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* The profile clauses of p410_natprof from a solution S of the integral     *)
(* equations (B = 5, radius r) with jet bounds Cb for Dn0, Dn2.             *)
let NS_T46P410A_PROF_OF = prove
 (`!h j0 sg (Pi0:real->real) O Om (G:complex->complex) r Lam C
    (S:num->real^1->complex->complex) (D0:real^1->complex->complex) D2 (Cb:num->num->real).
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ &0 < Lam /\ &0 < C /\ &0 < r /\ r < &1 /\
     open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop) /\
     open Om /\ (!s. abs s <= &1 ==> Cx s IN Om) /\ G holomorphic_on Om /\
     (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta)) /\
     p51_cdom (&4 * r) SUBSET Om /\
     (!z. z IN p51_cdom (&4 * r)
          ==> sg pow 2 / &2 < norm(p410a_cQ h j0 sg z) /\ &1 / &2 < norm(p410a_cL h z)) /\
     (!i. i <= 3 ==> p51_famr (&5) (p51_odom r) (S i)) /\
     p410a_inteq (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C) (inv Lam) (&5) r S /\
     p51_famr (&5) (p51_odom r) D0 /\ p51_famr (&5) (p51_odom r) D2 /\
     (!X z. Cx(inv Lam) * D0 X z =
            S 0 X z - p410a_ord (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C) 0 0 X z) /\
     (!X z. Cx(inv Lam) * D2 X z =
            S 2 X z - p410a_ord (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C) 0 2 X z) /\
     (!a m x w. x IN interval[vec 0,lift(&5)] /\ w IN p51_cdom (r / &2)
                ==> norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1)) D0 x w) <= Cb a m /\
                    norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1)) D2 x w) <= Cb a m) /\
     &4 * Cb 0 0 < Lam
     ==> ?(Phi:real^2->real^1) (u:real^2->real^1).
           p410_natprof h Pi0 j0 sg Lam C
             (\l. Cb (LENGTH(FILTER (\j. j = 1) l)) (LENGTH(FILTER (\j. j = 2) l))) Phi u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p51_famr (&5) (p51_odom r) ((S:num->real^1->complex->complex) 0) /\
                p51_famr (&5) (p51_odom r) ((S:num->real^1->complex->complex) 2)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `0 <= 3 /\ 2 <= 3`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a m x w. x IN interval[vec 0,lift(&5)] /\ w IN p51_cdom (r / &2)
               ==> norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1)) D0 x w) <= Cb a m) /\
    (!a m x w. x IN interval[vec 0,lift(&5)] /\ w IN p51_cdom (r / &2)
               ==> norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1)) D2 x w) <= Cb a m)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&5`; `r:real`; `&21 / &5`; `(S:num->real^1->complex->complex) 0`]
                NS_P55L51_EXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_MESON_TAC[p51_famr];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&21 / &5 + &5) / &2 = &23 / &5`] THEN
  DISCH_THEN(X_CHOOSE_THEN `Phi:real^2->real^1` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`&5`; `r:real`; `&21 / &5`; `(S:num->real^1->complex->complex) 2`]
                NS_P55L51_EXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_MESON_TAC[p51_famr];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&21 / &5 + &5) / &2 = &23 / &5`] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real^2->real^1` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Pi0:real->real`; `Om:complex->bool`;
                 `G:complex->complex`; `r:real`; `Lam:real`; `p410a_qf h j0 sg Lam C`;
                 `(S:num->real^1->complex->complex) 0`; `D0:real^1->complex->complex`;
                 `Phi:real^2->real^1`; `Cb:num->num->real`] NS_T46P410A_C5_PHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "C5P")] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Pi0:real->real`; `O:real^1->bool`;
                 `Om:complex->bool`; `G:complex->complex`; `r:real`; `Lam:real`;
                 `p410a_qf h j0 sg Lam C`; `(S:num->real^1->complex->complex) 2`;
                 `D2:real^1->complex->complex`; `u:real^2->real^1`; `Cb:num->num->real`]
                NS_T46P410A_C5_U) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "C5U")] THEN
  SUBGOAL_THEN `!Y eta. &0 <= Y /\ Y <= &41 / &10 /\ abs eta <= &1
                        ==> &0 < drop(Phi(vector[Y; eta]:real^2))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `abs(drop(Phi(vector[Y; eta]:real^2)) - p410_f0(Y * p410_chi h j0 sg eta)) <=
                  Cb 0 0 / Lam` MP_TAC THENL
     [USE_THEN "C5P" (MP_TAC o SPECL [`[]:num list`; `Y:real`; `eta:real`]) THEN
      REWRITE_TAC[ALL; FILTER; LENGTH; iterated_partial; DROP_SUB; LIFT_DROP; VECTOR_2] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `eta:real`] NS_T46P410A_CHI_01) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `Y * p410_chi h j0 sg eta` NS_T46P410D_F0_POS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Y * &1` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `Cb 0 0 / Lam < &1 / &4` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&5`; `r:real`; `&41 / &10`; `&23 / &5`; `(S:num->real^1->complex->complex) 0`;
                 `Phi:real^2->real^1`; `(:real^2)`] NS_T46P410A_CLOSED_LISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "CLP")] THEN
  MP_TAC(ISPECL [`&5`; `r:real`; `&41 / &10`; `&23 / &5`; `(S:num->real^1->complex->complex) 2`;
                 `u:real^2->real^1`; `(:real^2)`] NS_T46P410A_CLOSED_LISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "CLU")] THEN
  SUBGOAL_THEN `!w:real^2. &0 < w$1 /\ w$1 < &23 / &5 /\ abs(w$2) < &1
                           ==> Phi w = p51_sl ((S:num->real^1->complex->complex) 0) w /\
                               u w = p51_sl (S 2) w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Phi:real^2->real^1`; `u:real^2->real^1`] THEN
  REWRITE_TAC[p410_natprof] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `(:real^2)` THEN ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV];
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`r:real`; `eta:real`] NS_P55L51_REAL_IN_DOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p410a_kcs h j0 sg G`; `p410a_qf h j0 sg Lam C`; `inv Lam`; `&5`; `r:real`;
                   `S:num->real^1->complex->complex`; `Cx eta`] NS_T46P410A_INTEQ_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `Phi(vector[&0; eta]:real^2) =
                  lift(Re((S:num->real^1->complex->complex) 0 (vec 0) (Cx eta))) /\
                  u(vector[&0; eta]:real^2) = lift(Re(S 2 (vec 0) (Cx eta)))`
    MP_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "CLP" (MP_TAC o SPECL [`[]:num list`; `vector[&0; eta]:real^2`]);
        USE_THEN "CLU" (MP_TAC o SPECL [`[]:num list`; `vector[&0; eta]:real^2`])] THEN
      (REWRITE_TAC[ALL; iterated_partial; p51_DL; NS_T46P410_IN_CSTRIP; VECTOR_2; LIFT_NUM] THEN
       ANTS_TAC THENL
        [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RE_CX; LIFT_NUM];
    MATCH_MP_TAC(ISPECL [`&5`; `r:real`; `&41 / &10`; `&23 / &5`;
                         `(S:num->real^1->complex->complex) 0`; `Phi:real^2->real^1`;
                         `(:real^2)`] NS_T46P410A_HCOL_OF) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`&5`; `r:real`; `&41 / &10`; `&23 / &5`;
                         `(S:num->real^1->complex->complex) 2`; `u:real^2->real^1`;
                         `(:real^2)`] NS_T46P410A_HCOL_OF) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Pi0:real->real`; `O:real^1->bool`;
                         `Om:complex->bool`; `G:complex->complex`; `r:real`; `Lam:real`;
                         `C:real`; `S:num->real^1->complex->complex`; `Phi:real^2->real^1`;
                         `u:real^2->real^1`] NS_T46P410A_SFREE_OF) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "C5P" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "C5U" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Prop B.2: the natural profile (B.12) with the (B.13) bounds.              *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410_B2 = prove
 (`!h (Pi0:real->real) j0 sg.
     &0 < h /\ h < &1 / &100 /\ &0 < j0 /\ j0 <= &1 / &20 /\ &0 < sg /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
          smooth_map_on O (lift o Pi0 o drop)) /\
     (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
             (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta)))
     ==> ?Lam0 (Cf:num list->real).
           &0 < Lam0 /\
           !Lam. Lam0 <= Lam
                 ==> ?C0. &0 < C0 /\
                          !C. C0 <= C
                              ==> ?(Phi:real^2->real^1) (u:real^2->real^1).
                                    p410_natprof h Pi0 j0 sg Lam C Cf Phi u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `Om:complex->bool`] NS_T46P410A_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `r < &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p51_odom (&2 * r) SUBSET p51_odom (&4 * r)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                 `r:real`] NS_T46P410A_KCS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cb:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!j. p410a_kcs h j0 sg G j holomorphic_on p51_odom (&2 * r)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `p51_odom (&4 * r)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                   `r:real`] NS_T46P410A_KCS_HOLO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!i t. abs t < &1 ==> real(p410a_kcs h j0 sg G i (Cx t))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Pi0:real->real`;
                   `Om:complex->bool`] NS_T46P410A_KCS_REAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2 * r`; `&5`; `cb:real`] NS_T46P410A_WB_ORD) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` (X_CHOOSE_THEN `K:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "WB"))))) THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `P = {p:(complex->complex)#real |
          FST p holomorphic_on p51_odom (&2 * r) /\
          (!w. w IN p51_odom (&2 * r) ==> norm(FST p w) <= &1) /\
          &0 < SND p /\ &8 * SND p * K * &5 / (&2 * r) <= &1 /\
          (!k. p410a_wball (&2 * r) (&5) k (p410a_maj M K k)
                 (p410a_ord (p410a_kcs h j0 sg G) (FST p)))}` THEN
  MP_TAC(ISPECL [`p410a_kcs h j0 sg G`; `&2 * r`; `&5`; `cb:real`; `M:real`; `K:real`;
                 `P:((complex->complex)#real)->bool`] NS_T46P410A_SUM_JETS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      EXPAND_TAC "P" THEN SIMP_TAC[IN_ELIM_THM]];
    REWRITE_TAC[REAL_ARITH `(&2 * r) / &2 = r`] THEN DISCH_THEN(LABEL_TAC "SJ")] THEN
  SUBGOAL_THEN
   `!a m. ?c. !p x w.
        p IN P /\ x IN interval[vec 0,lift(&5)] /\ w IN p51_cdom (r / &2)
        ==> norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1))
                  (p410a_dv (SND p) (p410a_ord (p410a_kcs h j0 sg G) (FST p)) 0) x w) <= c /\
            norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1))
                  (p410a_dv (SND p) (p410a_ord (p410a_kcs h j0 sg G) (FST p)) 2) x w) <= c`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `p410a_ujw r (&5) a P (\p:(complex->complex)#real.
          p410a_dv (SND p) (p410a_ord (p410a_kcs h j0 sg G) (FST p)) 0) /\
      p410a_ujw r (&5) a P (\p:(complex->complex)#real.
          p410a_dv (SND p) (p410a_ord (p410a_kcs h j0 sg G) (FST p)) 2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "SJ" (MP_TAC o SPECL [`a:num`; `0`]);
        USE_THEN "SJ" (MP_TAC o SPECL [`a:num`; `2`])] THEN
      (REWRITE_TAC[ARITH_RULE `0 <= 3 /\ 2 <= 3`] THEN SIMP_TAC[]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:real`; `&5`; `a:num`; `P:((complex->complex)#real)->bool`;
                   `\p:(complex->complex)#real.
                      p410a_dv (SND p) (p410a_ord (p410a_kcs h j0 sg G) (FST p)) 0`;
                   `m:num`] NS_T46P410A_UJW_PT) THEN
    ASM_REWRITE_TAC[REAL_ARITH `&0 < &5`] THEN DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
    MP_TAC(ISPECL [`r:real`; `&5`; `a:num`; `P:((complex->complex)#real)->bool`;
                   `\p:(complex->complex)#real.
                      p410a_dv (SND p) (p410a_ord (p410a_kcs h j0 sg G) (FST p)) 2`;
                   `m:num`] NS_T46P410A_UJW_PT) THEN
    ASM_REWRITE_TAC[REAL_ARITH `&0 < &5`] THEN DISCH_THEN(X_CHOOSE_TAC `c2:real`) THEN
    EXISTS_TAC `max c0 c2` THEN REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_MAX] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cb:num->num->real` (LABEL_TAC "CB")) THEN
  SUBGOAL_THEN `&0 < &8 * K * &5 / (&2 * r)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &8`] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `&8 * K * &5 / (&2 * r) + &4 * abs((Cb:num->num->real) 0 0) + &1` THEN
  EXISTS_TAC `\l:num list. (Cb:num->num->real) (LENGTH(FILTER (\j. j = 1) l))
                                                (LENGTH(FILTER (\j. j = 2) l))` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `(Cb:num->num->real) 0 0` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `Lam:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Lam /\ &4 * (Cb:num->num->real) 0 0 < Lam` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `(Cb:num->num->real) 0 0` REAL_ABS_POS) THEN
    MP_TAC(SPEC `(Cb:num->num->real) 0 0` REAL_ABS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&8 * inv Lam * K * &5 / (&2 * r) <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `&8 * inv Lam * K * &5 / (&2 * r) = (&8 * K * &5 / (&2 * r)) / Lam`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPEC `(Cb:num->num->real) 0 0` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * inv Lam * K * &5 / (&2 * r) < &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < inv Lam * K * &5 / (&2 * r)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                 `r:real`; `Lam:real`] NS_T46P410A_QF_C0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C0:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410a_qf h j0 sg Lam C holomorphic_on p51_odom (&2 * r)` ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `p51_odom (&4 * r)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Om:complex->bool`;
                   `r:real`; `Lam:real`; `C:real`] NS_T46P410A_QF_HOLO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN p51_odom (&2 * r) ==> norm(p410a_qf h j0 sg Lam C w) <= &1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. abs t < &1 ==> real(p410a_qf h j0 sg Lam C (Cx t))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410A_QF_REAL; REAL_CX]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. p410a_wball (&2 * r) (&5) k (p410a_maj M K k)
                      (p410a_ord (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C))`
  ASSUME_TAC THENL [USE_THEN "WB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(p410a_qf h j0 sg Lam C, inv Lam) IN (P:((complex->complex)#real)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a m x w. x IN interval[vec 0,lift(&5)] /\ w IN p51_cdom (r / &2)
              ==> norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1))
                     (p410a_dv (inv Lam) (p410a_ord (p410a_kcs h j0 sg G)
                                           (p410a_qf h j0 sg Lam C)) 0) x w) <= Cb a m /\
                  norm(p51_DL (&5) (APPEND (REPLICATE m 2) (REPLICATE a 1))
                     (p410a_dv (inv Lam) (p410a_ord (p410a_kcs h j0 sg G)
                                           (p410a_qf h j0 sg Lam C)) 2) x w) <= Cb a m`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "CB" (MP_TAC o SPECL [`a:num`; `m:num`; `(p410a_qf h j0 sg Lam C, inv Lam)`;
                                   `x:real^1`; `w:complex`]) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410a_hyp (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C) (&2 * r) (&5) cb`
  ASSUME_TAC THENL
   [REWRITE_TAC[p410a_hyp] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`p410a_kcs h j0 sg G`; `p410a_qf h j0 sg Lam C`; `&2 * r`; `&5`; `cb:real`;
                 `M:real`; `K:real`; `inv Lam`] NS_T46P410A_SUM_FAMR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&2 * r) / &2 = r`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[p51_famr] th)) THEN
  MP_TAC(ISPECL [`p410a_kcs h j0 sg G`; `p410a_qf h j0 sg Lam C`; `&2 * r`; `&5`; `cb:real`;
                 `M:real`; `K:real`; `inv Lam`] NS_T46P410A_SUM_INTEQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&2 * r) / &2 = r`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i <= 3 ==> p51_fam (&5) (p51_odom r)
          (p410a_dv (inv Lam) (p410a_ord (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C)) i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "SJ" (MP_TAC o SPECL [`0`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[p410a_ujw; p410a_jw] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `A:real`
      (MP_TAC o SPEC `(p410a_qf h j0 sg Lam C, inv Lam)`))) THEN
    ASM_REWRITE_TAC[FST; SND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `G:complex->complex`; `Pi0:real->real`;
                 `Om:complex->bool`; `p410a_qf h j0 sg Lam C`; `&5`] NS_T46P410A_ORD0_RR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `p51_famr (&5) (p51_odom r)
      (p410a_dv (inv Lam) (p410a_ord (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C)) 0) /\
    p51_famr (&5) (p51_odom r)
      (p410a_dv (inv Lam) (p410a_ord (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C)) 2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p51_famr] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 3 /\ 2 <= 3`; NS_T46P410A_DV_RR];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(inv Lam = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `j0:real`; `sg:real`; `Pi0:real->real`; `O:real^1->bool`;
                 `Om:complex->bool`; `G:complex->complex`; `r:real`; `Lam:real`; `C:real`;
                 `p410a_sv (inv Lam) (p410a_ord (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C))`;
                 `p410a_dv (inv Lam) (p410a_ord (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C)) 0`;
                 `p410a_dv (inv Lam) (p410a_ord (p410a_kcs h j0 sg G) (p410a_qf h j0 sg Lam C)) 2`;
                 `Cb:num->num->real`] NS_T46P410A_PROF_OF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_T46P410A_DV_REL]; DISCH_THEN MATCH_ACCEPT_TAC]);;

