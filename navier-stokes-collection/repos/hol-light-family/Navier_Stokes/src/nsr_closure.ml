(* ========================================================================= *)
(* Unit nsr_closure: the end of the proof of the comparison lemma on R^3     *)
(* (paper Lemma 10.5). Absorption, Gronwall with a rate, the limit R to      *)
(* infinity (9.2), the rate bound (9.1) and the comparison lemma             *)
(* NS_R3_COMPARISON_STATEMENT itself, proved from the statements of          *)
(* nsr_bridge, nsr_energy_w, nsr_flux, nsr_sobolev and nsr_pressure_id;      *)
(* ns_smooth_elem gives the smoothness of powers of the cutoff.              *)
(*                                                                           *)
(* The labels name the steps of this proof (they are not equation numbers of *)
(* the paper): (3.4) the weighted energy identity                            *)
(* NSR_WEIGHTED_ENERGY_IDENTITY; (4.1) the Sobolev step NSR_CUTOFF_SOBOLEV;  *)
(* (5.1)-(5.3) the coupling, Laplacian and transport bounds                  *)
(* NSR_COUPLING_BOUND, NSR_LAPLACIAN_TERM_BOUND, NSR_TRANSPORT_BOUND; (8.4)  *)
(* the pressure flux envelope NSR_PRESSURE_FLUX_ENVELOPE; (9.1) the rate     *)
(* bound NSR_RATE_BOUND; (9.2) the limit NSR_ENERGY_LIMIT_ZERO.              *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;
needs "src/ns_smooth_elem.ml";;
needs "src/nsr_bridge.ml";;
needs "src/nsr_energy_w.ml";;
needs "src/nsr_flux.ml";;
needs "src/nsr_sobolev.ml";;
needs "src/nsr_pressure_id.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pure real analysis: absorption by a case split (no Young inequality),   *)
(* absorption of the whole flux envelope, and Gronwall with a rate.         *)
(* ------------------------------------------------------------------------- *)

(* The large-A case of the absorption: with s = sqrt X, X <= 2A and         *)
(* d s >= 8, the cubic and quadratic terms are dominated by d A^2.          *)
let NSR_CLOSURE_ABSORB_BIG = prove
 (`!d A s. &0 < d /\ &1 <= s /\ &8 <= d * s /\ s pow 2 <= &2 * A
           ==> s pow 2 * s + s pow 2 <= d * A pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s pow 2 * &1 <= s pow 2 * s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&8 * (s pow 2 * s) <= (d * s) * (s pow 2 * s)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s pow 2) pow 2 <= (&2 * A) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `d * (s pow 2) pow 2 <= d * (&2 * A) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NSR_CLOSURE_DIV_LE_SELF = prove
 (`!x R. &0 <= x /\ &1 <= R ==> x / R <= x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]);;

let NSR_ABSORPTION = prove
 (`!d. &0 < d
      ==> ?K. &0 <= K /\
              !A R. &0 <= A /\ &1 <= R
                    ==> ((A + inv R) * sqrt(A + inv R) + (A + inv R)) / R <=
                        d * A pow 2 + K / R`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a0 = max (&1) (&64 / d pow 2)` THEN
  SUBGOAL_THEN `&1 <= a0 /\ &64 / d pow 2 <= a0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a0" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `(a0 + &1) * sqrt(a0 + &1) + (a0 + &1)` THEN
  SUBGOAL_THEN `&0 <= sqrt(a0 + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`A:real`; `R:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv R /\ inv R <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `X = A + inv R` THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt X` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X * sqrt X + X` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d * A pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE];
    ALL_TAC] THEN
  ASM_CASES_TAC `A <= a0` THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ x <= y ==> x <= a + y`) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b /\ x <= y ==> a + x <= b + y`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt X pow 2 = X` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= sqrt X` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `X:real`] SQRT_MONO_LE) THEN REWRITE_TAC[SQRT_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&8 <= d * sqrt X` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d * sqrt X) pow 2 < &8 pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT2 THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_POW_MUL] THEN
    SUBGOAL_THEN `&64 < X * d pow 2` MP_TAC THENL
     [SUBGOAL_THEN `&0 < d pow 2` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
      SUBGOAL_THEN `&64 / d pow 2 < X` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_LDIV_EQ]];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:real`; `A:real`; `sqrt X`] NSR_CLOSURE_ABSORB_BIG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X * sqrt X + X`; `R:real`] NSR_CLOSURE_DIV_LE_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ((a0 + &1) * sqrt(a0 + &1) + (a0 + &1)) / R`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* The envelope (B^(1/2)+1)(A/R + R^-2) + R^(-3/2) B is at most              *)
(* ((B^(1/2)+1) X + B)/R with X = A + 1/R.                                  *)
let NSR_CLOSURE_ENV_LE = prove
 (`!R A B. &0 <= B /\ &1 <= R
           ==> nsr_envelope R A B <= ((sqrt B + &1) * (A + inv R) + B) / R`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_envelope] THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= sqrt R` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `R:real`] SQRT_MONO_LE) THEN REWRITE_TAC[SQRT_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `R <= R * sqrt R` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `B * inv(R * sqrt R) <= B * inv R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / R pow 2 = inv R * inv R` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_LID; REAL_POW_2; REAL_INV_MUL]; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN ASM_REAL_ARITH_TAC);;

(* The polynomial step: B <= Q X gives sqrt B <= sqrt Q sqrt X, and every   *)
(* term is dominated by c0 (X^(3/2) + X).                                   *)
let NSR_CLOSURE_ENV_POLY = prove
 (`!Q B X. &1 <= Q /\ &0 <= B /\ &0 <= X /\ B <= Q * X
           ==> (sqrt B + &1) * X + B + B * sqrt B <=
               (sqrt Q + Q * sqrt Q + &1 + Q) * (X * sqrt X + X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= Q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt Q /\ &0 <= sqrt X /\ &0 <= sqrt B`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt B <= sqrt Q * sqrt X` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SQRT_MUL] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sqrt B + &1) * X <= (sqrt Q * sqrt X + &1) * X` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `B * sqrt B <= (Q * X) * (sqrt Q * sqrt X)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X * sqrt X /\ &0 <= Q * X * sqrt X /\
                &0 <= sqrt Q * X /\ &0 <= Q * sqrt Q * X`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NSR_ENVELOPE_ABSORB = prove
 (`!Q CP d.
     &1 <= Q /\ &0 <= CP /\ &0 < d
     ==> ?D. &0 <= D /\
             !A B R. &0 <= A /\ &0 <= B /\ &1 <= R /\ B <= Q * (A + inv R)
                     ==> CP * nsr_envelope R A B + CP * B * sqrt B / R <=
                         d * A pow 2 + D / R`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c0 = sqrt Q + Q * sqrt Q + &1 + Q` THEN
  SUBGOAL_THEN `&0 <= sqrt Q` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= c0` ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= a /\ &0 <= b /\ &1 <= q ==> &0 <= a + b + &1 + q`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `C = CP * c0 + &1` THEN
  SUBGOAL_THEN `&0 <= CP * c0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `d / C` NSR_ABSORPTION) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C * K` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`A:real`; `B:real`; `R:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A:real`; `R:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = A + inv R` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN MATCH_MP_TAC REAL_LE_ADD THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `A:real`; `B:real`] NSR_CLOSURE_ENV_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Q:real`; `B:real`; `X:real`] NSR_CLOSURE_ENV_POLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt X /\ &0 <= sqrt B` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CP * nsr_envelope R A B <= CP * (((sqrt B + &1) * X + B) / R)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CP * (((sqrt B + &1) * X + B + B * sqrt B) * inv R) <=
    CP * ((c0 * (X * sqrt X + X)) * inv R)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (X * sqrt X + X) * inv R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C * ((X * sqrt X + X) / R) <= C * (d / C * A pow 2 + K / R)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `C * (d / C * A pow 2 + K / R) = d * A pow 2 + (C * K) / R`
  SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&1 <= C` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ((X * sqrt X + X) * inv R) * &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_MUL_RID]; ALL_TAC] THEN
  UNDISCH_TAC `C * ((X * sqrt X + X) / R) <= d * A pow 2 + (C * K) / R` THEN
  UNDISCH_TAC `CP * nsr_envelope R A B <= CP * (((sqrt B + &1) * X + B) / R)` THEN
  UNDISCH_TAC
   `CP * (((sqrt B + &1) * X + B + B * sqrt B) * inv R) <=
    CP * ((c0 * (X * sqrt X + X)) * inv R)` THEN
  EXPAND_TAC "C" THEN REWRITE_TAC[real_div] THEN
  UNDISCH_TAC `&0 <= ((X * sqrt X + X) * inv R) * &1` THEN
  REAL_ARITH_TAC);;

(* Gronwall with a rate: e' <= c e + M and e(0) = 0 give e(t) <= M t e^(ct). *)
let NSR_GRONWALL_RATE = prove
 (`!(e:real->real) e' c M tmax.
     &0 <= c /\ &0 <= M /\ e(&0) = &0 /\
     (!t. t IN real_interval[&0,tmax]
          ==> (e has_real_derivative e' t) (atreal t within real_interval[&0,tmax]) /\
              e' t <= c * e t + M)
     ==> !t. t IN real_interval[&0,tmax] ==> e t <= M * t * exp(c * t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. M * x - exp(--(c * x)) * (e:real->real) x`;
                 `\x. M - exp(--(c * x)) * ((e':real->real) x - c * e x)`;
                 `real_interval[&0,tmax]`; `&0`; `t:real`]
         HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      NSPU_DIFF_TAC [ASSUME `((e:real->real) has_real_derivative e' x)
                             (atreal x within real_interval[&0,tmax])`] THEN
      REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= c * x` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < exp(--(c * x)) /\ exp(--(c * x)) <= &1`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[REAL_EXP_POS_LT] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `exp(--(c * x)) * ((e':real->real) x - c * e x) <=
                    exp(--(c * x)) * M` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `exp(--(c * x)) * M <= &1 * M` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[IN_REAL_INTERVAL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0; REAL_SUB_REFL] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < exp(c * t)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `exp(c * t) * (exp(--(c * t)) * (e:real->real) t) <=
                exp(c * t) * (M * t)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_MUL_ASSOC; REAL_EXP_NEG_MUL; REAL_MUL_LID] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The limit R to infinity (9.2): a bound E_R(t) <= D / R for all            *)
(* large R forces w = 0, by a bump at the point and the vanishing of a      *)
(* continuous nonnegative function with zero integral.                      *)
(* ------------------------------------------------------------------------- *)

(* Time slices of a field continuous on the closed slab are continuous.    *)
let NSR_CLOSURE_SLICE_CONT = prove
 (`!tmax (w:real^3->real->real^3) t.
     (\z. w (fstcart z) (drop(sndcart z))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     &0 <= t /\ t <= tmax
     ==> (\x. w x t) continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (w:real^3->real->real^3) x t) =
                (\z. w (fstcart z) (drop(sndcart z))) o
                (\x. pastecart x (lift t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; SNDCART_PASTECART;
                LIFT_DROP; IN_UNIV] THEN
    ASM_REWRITE_TAC[]]);;

(* Continuous functions vanishing outside a ball are integrable.            *)
let NSR_CLOSURE_INTEGRABLE_BALL = prove
 (`!(f:real^3->real^1) r.
     f continuous_on (:real^3) /\ (!x. r <= norm x ==> f x = vec 0)
     ==> f integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INTEGRABLE_ON_SUPERSET THEN
  EXISTS_TAC `interval[--(abs r % vec 1):real^3,abs r % vec 1]` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^3` THEN
    REWRITE_TAC[IN_INTERVAL; NOT_FORALL_THM; NOT_IMP] THEN
    REWRITE_TAC[VECTOR_NEG_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT;
                REAL_MUL_RID] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`x:real^3`; `i:num`] COMPONENT_LE_NORM) THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV]]);;

(* A continuous nonnegative integrable function with integral <= 0 is 0.    *)
let NSR_CLOSURE_ZERO_INTEGRAL = prove
 (`!(h:real^3->real).
     (\x. lift(h x)) continuous_on (:real^3) /\ (!x. &0 <= h x) /\
     (\x. lift(h x)) integrable_on (:real^3) /\
     drop(integral (:real^3) (\x. lift(h x))) <= &0
     ==> !x. h x = &0`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\x. lift((h:real^3->real) x)) has_integral vec 0) (:real^3)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `integral (:real^3) (\x. lift((h:real^3->real) x)) = vec 0`
     (fun th -> ASM_MESON_TAC[th; HAS_INTEGRAL_INTEGRAL]) THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= &0 ==> x = &0`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. lift((h:real^3->real) x)`; `(:real^3)`]
    HAS_INTEGRAL_NEGLIGIBLE_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_1; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `{x:real^3 | x IN (:real^3) /\ ~(lift(h x) = vec 0)} = {}`
  MP_TAC THENL
   [MATCH_MP_TAC(MESON[OPEN_NOT_NEGLIGIBLE]
      `open (s:real^3->bool) /\ negligible s ==> s = {}`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{x:real^3 | x IN (:real^3) /\ ~(lift(h x) = vec 0)} =
                  {x | (\x. lift(h x)) x IN (:real^1) DIFF {vec 0}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN
    UNDISCH_TAC `(\x. lift((h:real^3->real) x)) continuous_on (:real^3)` THEN
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV];
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; IN_UNIV] THEN
    REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN MESON_TAC[]]);;

(* A quantity bounded by D / R for all large R is at most 0.                *)
let NSR_CLOSURE_LE_DIV_ALL = prove
 (`!a D R2. &0 < R2 /\ (!R. R2 <= R ==> a <= D / R) ==> a <= &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= abs D / a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R2 + abs D / a + &1`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y < a ==> a <= y ==> F`) THEN
  SUBGOAL_THEN `&0 < R2 + abs D / a + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
  SUBGOAL_THEN `a * (R2 + abs D / a + &1) = a * R2 + abs D + a` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a * R2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Basic facts on the cutoff psi_R = smooth_bump R (2R), straight from       *)
(* ns_cutoff (a local copy of part of NSR_CUT_FACTS of nsr_kernels.ml, so    *)
(* that this file does not depend on nsr_kernels.ml).                        *)
let NSR_CLOSURE_CUT_BASIC = prove
 (`!R. &0 < R
       ==> smooth_map_on (:real^3) (\x. lift(nsr_cut R x)) /\
           (\x. lift(nsr_cut R x)) continuous_on (:real^3) /\
           (!x. &0 <= nsr_cut R x /\ nsr_cut R x <= &1) /\
           (!x. norm x <= R ==> nsr_cut R x = &1) /\
           (!x. &2 * R <= norm x ==> nsr_cut R x = &0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\x. lift(nsr_cut R x))` ASSUME_TAC THENL
   [REWRITE_TAC[nsr_cut] THEN MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
  REWRITE_TAC[nsr_cut; SMOOTH_BUMP_BOUNDS] THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_BUMP_1; MATCH_MP_TAC SMOOTH_BUMP_0] THEN
  ASM_REAL_ARITH_TAC);;

(* The integrand of the weighted energy is continuous and integrable.       *)
let NSR_CLOSURE_ENERGY_INTEGRABLE = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ W continuous_on (:real^3)
     ==> (\x. lift(nsr_cut R x pow 8 * norm(W x) pow 2)) continuous_on (:real^3) /\
         (\x. lift(nsr_cut R x pow 8 * norm(W x) pow 2)) integrable_on (:real^3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_CLOSURE_CUT_BASIC) THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_cut R x pow 8 * norm((W:real^3->real^3) x) pow 2))
    continuous_on (:real^3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    REWRITE_TAC[o_DEF] THEN CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSR_CLOSURE_INTEGRABLE_BALL THEN
  EXISTS_TAC `&2 * R` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_MUL_LZERO; LIFT_NUM]);;

(* A bump of radius 2 at x0 lies below psi_R^8 once R >= |x0| + 2.          *)
let NSR_CLOSURE_BUMP_LE_CUT = prove
 (`!R (x0:real^3) x.
     norm x0 + &2 <= R ==> smooth_bump (&1) (&2) (x - x0) <= nsr_cut R x pow 8`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL
   [MP_TAC(ISPEC `x0:real^3` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_CLOSURE_CUT_BASIC) THEN
  ASM_CASES_TAC `&2 <= norm(x - x0:real^3)` THENL
   [SUBGOAL_THEN `smooth_bump (&1) (&2) (x - x0:real^3) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC SMOOTH_BUMP_0 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsr_cut R x = &1` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`x:real^3`; `x0:real^3`] NORM_TRIANGLE_SUB) THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_ONE; SMOOTH_BUMP_BOUNDS]]);;

let NSR_ENERGY_LIMIT_ZERO = prove
 (`!tmax (w:real^3->real->real^3) D R0.
     (\z. w (fstcart z) (drop(sndcart z))) continuous_on
       {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
     (!R t. R0 <= R /\ &0 < R /\ &0 <= t /\ t <= tmax
            ==> nsr_energy R (\x. w x t) <= D / R)
     ==> !x t. &0 <= t /\ t <= tmax ==> w x t = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "en")) THEN
  MAP_EVERY X_GEN_TAC [`x0:real^3`; `t:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (w:real^3->real->real^3) x t) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_CLOSURE_SLICE_CONT THEN EXISTS_TAC `tmax:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. lift(smooth_bump (&1) (&2) (x - x0:real^3)))
                continuous_on (:real^3)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\x. lift(smooth_bump (&1) (&2) (x - x0:real^3))) =
                  (\y. lift(smooth_bump (&1) (&2) y)) o (\x. x - x0)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
      REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `h = \x:real^3. smooth_bump (&1) (&2) (x - x0) *
                             norm((w:real^3->real->real^3) x t) pow 2` THEN
  SUBGOAL_THEN `(\x. lift((h:real^3->real) x)) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= (h:real^3->real) x` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[SMOOTH_BUMP_BOUNDS] THEN MATCH_MP_TAC REAL_POW_LE THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. lift((h:real^3->real) x)) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_CLOSURE_INTEGRABLE_BALL THEN
    EXISTS_TAC `norm(x0:real^3) + &2` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
    SUBGOAL_THEN `smooth_bump (&1) (&2) (x - x0:real^3) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC SMOOTH_BUMP_0 THEN
      MP_TAC(ISPECL [`x:real^3`; `x0:real^3`] NORM_TRIANGLE_SUB) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_LZERO; LIFT_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. max (max R0 (&1)) (norm(x0:real^3) + &2) <= R
        ==> drop(integral (:real^3) (\x. lift((h:real^3->real) x))) <= D / R`
  ASSUME_TAC THENL
   [X_GEN_TAC `R:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < R /\ R0 <= R /\ norm(x0:real^3) + &2 <= R`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `nsr_energy R (\x. (w:real^3->real->real^3) x t)` THEN
    CONJ_TAC THENL
     [ALL_TAC; USE_THEN "en" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`R:real`; `\x. (w:real^3->real->real^3) x t`]
      NSR_CLOSURE_ENERGY_INTEGRABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[nsr_energy] THEN MATCH_MP_TAC INTEGRAL_DROP_LE THEN
    ASM_REWRITE_TAC[LIFT_DROP; IN_UNIV] THEN X_GEN_TAC `x:real^3` THEN
    EXPAND_TAC "h" THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[NSR_CLOSURE_BUMP_LE_CUT; REAL_POW_LE; NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`drop(integral (:real^3) (\x. lift((h:real^3->real) x)))`;
                 `D:real`; `max (max R0 (&1)) (norm(x0:real^3) + &2)`]
    NSR_CLOSURE_LE_DIV_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPEC `h:real^3->real` NSR_CLOSURE_ZERO_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x0:real^3`) THEN
  EXPAND_TAC "h" THEN REWRITE_TAC[VECTOR_SUB_REFL] THEN
  SUBGOAL_THEN `smooth_bump (&1) (&2) (vec 0:real^3) = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC SMOOTH_BUMP_1 THEN REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_POW_EQ_0; NORM_EQ_0; ARITH_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Helpers for the rate bound (9.1): the difference stress, divergence of   *)
(* the difference, the flux test as a divergence, the pressure term as a    *)
(* Riesz pairing, signs of A, B and of the envelope, and the final real     *)
(* arithmetic.                                                              *)
(* ------------------------------------------------------------------------- *)

(* g_ij = v_i v_j - u_i u_j is the stress nsr_tensor (v - u) u at time t.  *)
let NSR_CLOSURE_TENSOR = prove
 (`!(u2:real^3->real->real^3) (u1:real^3->real->real^3) t.
     nsr_tensor (\x. u2 x t - u1 x t) (\x. u1 x t) =
     (\i j x. u2 x t$i * u2 x t$j - u1 x t$i * u1 x t$j)`,
  REWRITE_TAC[FUN_EQ_THM; nsr_tensor; VECTOR_SUB_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* Continuity of v_i v_j - u_i u_j on a set where v and u are continuous.   *)
let NSR_CLOSURE_SLAB_G = prove
 (`!s (v:real^(3,1)finite_sum->real^3) (u:real^(3,1)finite_sum->real^3) i j.
     v continuous_on s /\ u continuous_on s
     ==> (\z. lift(v z$i * v z$j - u z$i * u z$j)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
  ASM_REWRITE_TAC[]);;

let NSR_CLOSURE_DIV_SUB = prove
 (`!(V:real^3->real^3) U x.
     V differentiable (at x) /\ U differentiable (at x)
     ==> nsr_div (\x. V x - U x) x = nsr_div V x - nsr_div U x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_div] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_SUB; VECTOR_SUB_COMPONENT; SUM_SUB_NUMSEG]);;

(* Time slices of the two solutions: smoothness and the classical partials. *)
let NSR_CLOSURE_SLICES = prove
 (`!tmax (u1:real^3->real->real^3) (p1:real^3->real->real)
         (u2:real^3->real->real^3) (p2:real^3->real->real) t.
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\ &0 <= t /\ t <= tmax
     ==> smooth_map_on (:real^3) (\x. u1 x t) /\
         smooth_map_on (:real^3) (\x. u2 x t) /\
         smooth_map_on (:real^3) (\x. u2 x t - u1 x t) /\
         (\x. u1 x t) continuous_on (:real^3) /\
         (\x. u2 x t) continuous_on (:real^3) /\
         (\x. u2 x t - u1 x t) continuous_on (:real^3) /\
         (!j i x. 1 <= j /\ j <= 3 /\ 1 <= i /\ i <= 3
                  ==> partial_derivative j (\x. u1 x t) x$i =
                      ns_partial j (\x t. u1 x t$i) x t) /\
         (!j i x. 1 <= j /\ j <= 3 /\ 1 <= i /\ i <= 3
                  ==> partial_derivative j (\x. u2 x t) x$i =
                      ns_partial j (\x t. u2 x t$i) x t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nsr_regular] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `t:real`]
    NSR_SLICE_SMOOTH_FIELD) THEN
  MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `t:real`]
    NSR_SLICE_SMOOTH_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\x. (u2:real^3->real->real^3) x t - u1 x t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]);;

(* div(u2 - u1) = 0 at every time of the slab.                              *)
let NSR_CLOSURE_DIFF_DIV_ZERO = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
         (u2:real^3->real->real^3) (p2:real^3->real->real) t.
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     &0 <= t /\ t <= tmax
     ==> !x. nsr_div (\x. u2 x t - u1 x t) x = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^3` THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `p1:real^3->real->real`;
                 `u2:real^3->real->real^3`; `p2:real^3->real->real`; `t:real`]
    NSR_CLOSURE_SLICES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\x. (u2:real^3->real->real^3) x t`;
                           `\x. (u1:real^3->real->real^3) x t`; `x:real^3`]
    NSR_CLOSURE_DIV_SUB)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[nsr_div] THEN
  SUBGOAL_THEN
   `sum(1..3) (\i. partial_derivative i (\x. (u2:real^3->real->real^3) x t) x$i) =
    sum(1..3) (\i. ns_partial i (\x t. u2 x t$i) x t) /\
    sum(1..3) (\i. partial_derivative i (\x. (u1:real^3->real->real^3) x t) x$i) =
    sum(1..3) (\i. ns_partial i (\x t. u1 x t$i) x t)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_equations_upto nu tmax f (u1:real^3->real->real^3) p1` THEN
  UNDISCH_TAC `ns_equations_upto nu tmax f (u2:real^3->real->real^3) p2` THEN
  REWRITE_TAC[ns_equations_upto] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_SUB_REFL]);;

(* For a divergence-free smooth W, psi^8 W is a test and its divergence is   *)
(* the flux test grad(psi^8) . W.                                           *)
let NSR_CLOSURE_FLUXTEST = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ smooth_map_on (:real^3) W /\ (!x. nsr_div W x = &0)
     ==> nsr_test (\x. nsr_cut R x pow 8 % W x) /\
         (\x. lift(nsr_div (\x. nsr_cut R x pow 8 % W x) x)) = nsr_fluxtest R W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_CLOSURE_CUT_BASIC) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (\x. lift(nsr_cut R x pow 8))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(:real^3)`; `\x:real^3. lift(nsr_cut R x)`; `8`]
      SMOOTH_MAP_ON_LIFT_POW) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. nsr_cut R x pow 8 % (W:real^3->real^3) x) =
                (\x. drop((\y. lift(nsr_cut R y pow 8)) x) % W x)`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[OPEN_UNIV];
      MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `cball(vec 0:real^3,&2 * R)` THEN
      REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0; LIFT_DROP] THEN
      X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `&2 * R <= norm(x:real^3)` THENL
       [ASM_SIMP_TAC[REAL_POW_ZERO; ARITH_EQ; VECTOR_MUL_LZERO];
        DISCH_TAC THEN UNDISCH_TAC `~(&2 * R <= norm(x:real^3))` THEN
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; nsr_fluxtest] THEN X_GEN_TAC `x:real^3` THEN
  AP_TERM_TAC THEN REWRITE_TAC[nsr_div] THEN
  SUBGOAL_THEN `(\x. lift(nsr_cut R x pow 8)) differentiable (at x) /\
                (W:real^3->real^3) differentiable (at x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum(1..3) (\i. partial_derivative i (W:real^3->real^3) x$i) = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[nsr_div]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_MUL; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; SUM_ADD_NUMSEG; SUM_LMUL] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* The pressure flux as a Riesz pairing, signs, and the final arithmetic.  *)
(* ------------------------------------------------------------------------- *)

(* int (p2 - p1) grad(psi^8) . w = sum_ij int g_ij R_ij(grad(psi^8) . w), by  *)
(* the pressure identification with the test psi^8 w (div w = 0).          *)
let NSR_CLOSURE_PRESSURE_TERM = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
         (u2:real^3->real->real^3) (p2:real^3->real->real) m G1 R t.
     &0 < tmax /\ nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     (!t. &0 <= t /\ t <= tmax
          ==> (\x. u2 x t - u1 x t) IN lspace (:real^3) (&2) /\
              lnorm (:real^3) (&2) (\x. u2 x t - u1 x t) <= m) /\
     (!t i j. &0 <= t /\ t <= tmax
              ==> (\x. lift(u2 x t$i * u2 x t$j - u1 x t$i * u1 x t$j))
                    absolutely_integrable_on (:real^3) /\
                  drop(integral (:real^3)
                    (\x. lift(abs(u2 x t$i * u2 x t$j - u1 x t$i * u1 x t$j))))
                  <= G1) /\
     &0 < R /\ &0 <= t /\ t <= tmax
     ==> drop(integral (:real^3)
               (\x. lift((p2 x t - p1 x t) *
                         drop(nsr_fluxtest R (\y. u2 y t - u1 y t) x)))) =
         nsr_rpair (nsr_tensor (\x. u2 x t - u1 x t) (\x. u1 x t))
                   (nsr_fluxtest R (\x. u2 x t - u1 x t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. (u1:real^3->real->real^3) (fstcart z) (drop(sndcart z))) continuous_on
      {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
    (\z. lift((p1:real^3->real->real) (fstcart z) (drop(sndcart z)))) continuous_on
      {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SLAB_CONTINUITY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (u2:real^3->real->real^3) (fstcart z) (drop(sndcart z))) continuous_on
      {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax} /\
    (\z. lift((p2:real^3->real->real) (fstcart z) (drop(sndcart z)))) continuous_on
      {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SLAB_CONTINUITY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nsr_weak_div tmax (\x t. (u2:real^3->real->real^3) x t - u1 x t) /\
    nsr_weak_ns nu tmax (\x t. (u2:real^3->real->real^3) x t - u1 x t)
                (\x t. (p2:real^3->real->real) x t - p1 x t)
                (\i j x t. u2 x t$i * u2 x t$j - u1 x t$i * u1 x t$j)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_WEAK_FORMS THEN EXISTS_TAC `f:real^3->real->real^3` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`nu:real`; `tmax:real`;
                 `\x t. (u2:real^3->real->real^3) x t - u1 x t`;
                 `\x t. (p2:real^3->real->real) x t - p1 x t`;
                 `\i j x t. (u2:real^3->real->real^3) x t$i * u2 x t$j -
                            (u1:real^3->real->real^3) x t$i * u1 x t$j`;
                 `m:real`; `G1:real`] NSR_PRESSURE_IDENTIFICATION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LIFT_SUB] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN REWRITE_TAC[GSYM LIFT_SUB] THEN
      MATCH_MP_TAC NSR_CLOSURE_SLAB_G THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`t:real`; `\x. nsr_cut R x pow 8 % ((u2:real^3->real->real^3) x t - u1 x t)`]) THEN
  MP_TAC(BETA_RULE(ISPECL [`R:real`; `\x. (u2:real^3->real->real^3) x t - u1 x t`]
    NSR_CLOSURE_FLUXTEST)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `p1:real^3->real->real`;
                     `u2:real^3->real->real^3`; `p2:real^3->real->real`; `t:real`]
        NSR_CLOSURE_SLICES) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NSR_CLOSURE_DIFF_DIV_ZERO THEN
      MAP_EVERY EXISTS_TAC [`nu:real`; `tmax:real`; `f:real^3->real->real^3`;
                            `p1:real^3->real->real`; `p2:real^3->real->real`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. nsr_div (\x. nsr_cut R x pow 8 % ((u2:real^3->real->real^3) x t - u1 x t)) x =
        drop(nsr_fluxtest R (\x. u2 x t - u1 x t) x)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:real^3` THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:real^3`) THEN REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  REWRITE_TAC[NSR_CLOSURE_TENSOR]);;

let NSR_CLOSURE_ENV_POS = prove
 (`!R A B. &0 < R /\ &0 <= A /\ &0 <= B ==> &0 <= nsr_envelope R A B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_envelope] THEN
  SUBGOAL_THEN `&0 <= sqrt B /\ &0 <= sqrt R` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; REAL_POS]];
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]]);;

(* B = || psi^4 W ||_6 >= 0 for continuous W.                               *)
let NSR_CLOSURE_BL6_POS = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ W continuous_on (:real^3) ==> &0 <= nsr_bl6 R W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_bl6] THEN
  MATCH_MP_TAC LNORM_POS_LE THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_CLOSURE_CUT_BASIC) THEN
  SUBGOAL_THEN `(\x. nsr_cut R x pow 4 % (W:real^3->real^3) x) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[lspace; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON] THEN
  MATCH_MP_TAC NSR_CLOSURE_INTEGRABLE_BALL THEN EXISTS_TAC `&2 * R` THEN
  REWRITE_TAC[RPOW_POW] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REAL_POW_ZERO; ARITH_EQ; VECTOR_MUL_LZERO; NORM_0; LIFT_NUM]]);;

(* A = (int psi^8 |grad W|^2)^(1/2) >= 0 for smooth W.                      *)
let NSR_CLOSURE_DISS_POS = prove
 (`!R (W:real^3->real^3).
     &0 < R /\ smooth_map_on (:real^3) W ==> &0 <= nsr_diss R W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_diss] THEN
  MATCH_MP_TAC SQRT_POS_LE THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NSR_CLOSURE_CUT_BASIC) THEN
  SUBGOAL_THEN `!j. partial_derivative j (W:real^3->real^3) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. lift(nsr_gradsq (W:real^3->real^3) x)) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nsr_gradsq; SUM_3; LIFT_ADD] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DROP_POS THEN REWRITE_TAC[LIFT_DROP; IN_UNIV] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSR_CLOSURE_INTEGRABLE_BALL THEN EXISTS_TAC `&2 * R` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      ASM_REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_MUL_LZERO; LIFT_NUM]];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[nsr_gradsq] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
      REWRITE_TAC[REAL_LE_POW_2]]]);;

(* (4.1) in the form needed by the absorption: B <= Q (A + 1/R).            *)
let NSR_CLOSURE_SOBOLEV_Q = prove
 (`!A B R C1 m.
     &0 <= A /\ &1 <= R /\ &0 <= m /\ B <= &4 * (A + &4 * C1 * m / R)
     ==> B <= (&4 + &16 * abs C1 * m) * (A + inv R)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (abs C1 - C1) * m * inv R /\ &0 <= abs C1 * m * A /\
                &0 <= abs C1 * m * inv R`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `B <= &4 * (A + &4 * C1 * m / R)` THEN
  REWRITE_TAC[real_div] THEN ASM_REAL_ARITH_TAC);;

(* The final arithmetic of (9.1).                                           *)
let NSR_CLOSURE_RATE_ARITH = prove
 (`!nu A B E R lap tr pr cpl CL aCL C1 aC1 m G CP env D1.
     &0 < nu /\ &0 <= A /\ &0 <= B /\ &1 <= R /\ &0 <= m /\ &0 <= CP /\
     &0 <= env /\ CL <= aCL /\ &0 <= aCL /\ C1 <= aC1 /\ &0 <= aC1 /\
     abs lap <= CL * m pow 2 / R pow 2 /\
     abs tr <= &8 * C1 * m * sqrt m / R * (B * sqrt B) /\
     abs cpl <= G * E /\
     abs pr <= CP * env /\
     (&2 * CP + &8 * aC1 * m * sqrt m) * env +
     (&2 * CP + &8 * aC1 * m * sqrt m) * B * sqrt B / R <=
     (&2 * nu) * A pow 2 + D1 / R
     ==> --(&2 * nu * A pow 2) + nu * lap + tr + &2 * pr - &2 * cpl <=
         &2 * G * E + (nu * aCL * m pow 2 + D1) / R`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt m /\ &0 <= sqrt B` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv R /\ inv R <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_INV_LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= nu * aCL * m pow 2 * inv R * (&1 - inv R) /\
    &0 <= nu * (aCL - CL) * m pow 2 * inv R pow 2 /\
    &0 <= (aC1 - C1) * m * sqrt m * inv R * B * sqrt B /\
    &0 <= aC1 * m * sqrt m * env /\
    &0 <= CP * B * sqrt B * inv R`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nu * lap <= nu * (CL * m pow 2 * inv R pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `abs lap <= CL * m pow 2 / R pow 2` THEN
    REWRITE_TAC[real_div; GSYM REAL_POW_INV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `(&2 * CP + &8 * aC1 * m * sqrt m) * env +
    (&2 * CP + &8 * aC1 * m * sqrt m) * B * sqrt B / R <=
    (&2 * nu) * A pow 2 + D1 / R` THEN
  UNDISCH_TAC `abs tr <= &8 * C1 * m * sqrt m / R * (B * sqrt B)` THEN
  REWRITE_TAC[real_div] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The rate bound (9.1): E_R' <= 2 G E_R + D / R for R >= R0, from the       *)
(* weighted energy identity (3.4), the bounds (5.1)-(5.3), the pressure     *)
(* flux envelope (8.4) with the Sobolev step (4.1), and the absorption.     *)
(* ------------------------------------------------------------------------- *)

let NSR_RATE_BOUND = prove
 (`!nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
      (u2:real^3->real->real^3) (p2:real^3->real->real) (K:real^3->bool) M.
     &0 < nu /\ &0 < tmax /\ compact K /\
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     (!x t. &0 <= t /\ t <= tmax /\ ~(x IN K) ==> u1 x t = vec 0) /\
     (!t. &0 <= t /\ t <= tmax
          ==> (\x. lift(norm(u2 x t) pow 2)) integrable_on (:real^3) /\
              drop(integral (:real^3) (\x. lift(norm(u2 x t) pow 2))) <= M)
     ==> ?G D R0. &0 <= G /\ &0 <= D /\ &1 <= R0 /\
                  !R t. R0 <= R /\ &0 <= t /\ t <= tmax
                        ==> &2 * drop(integral (:real^3)
                                (\x. lift(nsr_cut R x pow 8 *
                                          sum(1..3) (\i. (u2 x t$i - u1 x t$i) *
                                            (ns_partial 0 (\x t. u2 x t$i) x t -
                                             ns_partial 0 (\x t. u1 x t$i) x t))))) <=
                            &2 * G * nsr_energy R (\x. u2 x t - u1 x t) + D / R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!m i. 1 <= i /\ i <= 3
           ==> ns_regular_upto m tmax (\x t. (u1:real^3->real->real^3) x t$i)) /\
    (!m i. 1 <= i /\ i <= 3
           ==> ns_regular_upto m tmax (\x t. (u2:real^3->real->real^3) x t$i))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[nsr_regular]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `K:real^3->bool`]
    NSR_COMPACT_FIELD_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:real` (X_CHOOSE_THEN `G:real`
    (X_CHOOSE_THEN `R0:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "CB")))))) THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `u2:real^3->real->real^3`;
                 `K:real^3->bool`; `M:real`] NSR_L2_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real` (X_CHOOSE_THEN `G1:real`
    (X_CHOOSE_THEN `U3:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "L2"))))))) THEN
  MP_TAC(ISPECL [`m:real`; `U3:real`; `G1:real`] NSR_PRESSURE_FLUX_ENVELOPE) THEN
  DISCH_THEN(X_CHOOSE_THEN `CP:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ENV"))) THEN
  SUBGOAL_THEN `&0 <= abs nsr_C1 * m /\ &0 <= abs nsr_C1 * m * sqrt m`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= sqrt m` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&4 + &16 * abs nsr_C1 * m`;
                 `&2 * CP + &8 * abs nsr_C1 * m * sqrt m`; `&2 * nu`]
    NSR_ENVELOPE_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ABS"))) THEN
  MAP_EVERY EXISTS_TAC
   [`G:real`; `nu * abs(&8 * sqrt(&3) * nsr_C2 + &56 * nsr_C1 pow 2) * m pow 2 + D1`;
    `R0:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "CB" (MP_TAC o SPECL [`vec 0:real^3`; `&0`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= s ==> s <= g ==> &0 <= g`) THEN
    SIMP_TAC[SUM_POS_LE_NUMSEG; REAL_ABS_POS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `t:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= R /\ &0 < R` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `p1:real^3->real->real`;
                 `u2:real^3->real->real^3`; `p2:real^3->real->real`; `t:real`]
    NSR_CLOSURE_SLICES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "L2" (MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "G1t"))))) THEN
  (* signs of A, B and of the envelope *)
  SUBGOAL_THEN
   `&0 <= nsr_diss R (\x. (u2:real^3->real->real^3) x t - u1 x t) /\
    &0 <= nsr_bl6 R (\x. (u2:real^3->real->real^3) x t - u1 x t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NSR_CLOSURE_DISS_POS; MATCH_MP_TAC NSR_CLOSURE_BL6_POS] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= nsr_envelope R (nsr_diss R (\x. (u2:real^3->real->real^3) x t - u1 x t))
                         (nsr_bl6 R (\x. (u2:real^3->real->real^3) x t - u1 x t))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_CLOSURE_ENV_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* (5.2) the Laplacian term *)
  MP_TAC(BETA_RULE(ISPECL [`R:real`; `\x. (u2:real^3->real->real^3) x t - u1 x t`;
                           `m:real`] NSR_LAPLACIAN_TERM_BOUND)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* (5.3) the transport term *)
  MP_TAC(BETA_RULE(ISPECL [`R:real`; `\x. (u2:real^3->real->real^3) x t - u1 x t`;
                           `\x. (u2:real^3->real->real^3) x t`; `m:real`]
    NSR_TRANSPORT_BOUND)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    USE_THEN "CB" (MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_SUB_RZERO];
    DISCH_TAC] THEN
  (* (5.1) the coupling term *)
  SUBGOAL_THEN
   `!x. sum(1..3) (\i. sum(1..3) (\j. ((u2:real^3->real->real^3) x t - u1 x t)$i *
                                       (u2 x t - u1 x t)$j *
                                       partial_derivative j (\x. u1 x t) x$i)) =
        sum(1..3) (\i. sum(1..3) (\j. (u2 x t$i - u1 x t$i) * (u2 x t$j - u1 x t$j) *
                                       ns_partial j (\x t. u1 x t$i) x t))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN
    STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[VECTOR_SUB_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`R:real`; `\x. (u2:real^3->real->real^3) x t - u1 x t`;
                           `\x. (u1:real^3->real->real^3) x t`; `G:real`]
    NSR_COUPLING_BOUND)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN
    USE_THEN "CB" (MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= g ==> a <= g`) THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN
    STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  (* (8.4) the pressure flux *)
  MP_TAC(ISPECL [`nu:real`; `tmax:real`; `f:real^3->real->real^3`;
                 `u1:real^3->real->real^3`; `p1:real^3->real->real`;
                 `u2:real^3->real->real^3`; `p2:real^3->real->real`;
                 `m:real`; `G1:real`; `R:real`; `t:real`] NSR_CLOSURE_PRESSURE_TERM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "L2" (fun th -> MESON_TAC[th]); DISCH_TAC] THEN
  USE_THEN "ENV" (MP_TAC o BETA_RULE o ISPECL
   [`R:real`; `\x. (u2:real^3->real->real^3) x t - u1 x t`;
    `\x. (u1:real^3->real->real^3) x t`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NSR_CLOSURE_TENSOR]; DISCH_TAC] THEN
  (* (4.1) and the absorption *)
  MP_TAC(ISPECL [`R:real`; `\x. (u2:real^3->real->real^3) x t - u1 x t`; `m:real`]
    NSR_CUTOFF_SOBOLEV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`nsr_diss R (\x. (u2:real^3->real->real^3) x t - u1 x t)`;
                 `nsr_bl6 R (\x. (u2:real^3->real->real^3) x t - u1 x t)`;
                 `R:real`; `nsr_C1`; `m:real`] NSR_CLOSURE_SOBOLEV_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "ABS" (MP_TAC o SPECL
   [`nsr_diss R (\x. (u2:real^3->real->real^3) x t - u1 x t)`;
    `nsr_bl6 R (\x. (u2:real^3->real->real^3) x t - u1 x t)`; `R:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* (3.4) and the final arithmetic *)
  MP_TAC(ISPECL [`nu:real`; `tmax:real`; `f:real^3->real->real^3`;
                 `u1:real^3->real->real^3`; `p1:real^3->real->real`;
                 `u2:real^3->real->real^3`; `p2:real^3->real->real`;
                 `R:real`; `t:real`] NSR_WEIGHTED_ENERGY_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSR_CLOSURE_RATE_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`nsr_bl6 R (\x. (u2:real^3->real->real^3) x t - u1 x t)`;
    `&8 * sqrt(&3) * nsr_C2 + &56 * nsr_C1 pow 2`; `nsr_C1`; `abs nsr_C1`; `CP:real`;
    `nsr_envelope R (nsr_diss R (\x. (u2:real^3->real->real^3) x t - u1 x t))
                    (nsr_bl6 R (\x. (u2:real^3->real->real^3) x t - u1 x t))`] THEN
  ASM_REWRITE_TAC[REAL_ABS_LE; REAL_ABS_POS]);;

(* ------------------------------------------------------------------------- *)
(* The comparison lemma on R^3 (paper Lemma 10.5) at any nu > 0: the case    *)
(* tmax = 0 is the initial condition; otherwise the rate bound, Gronwall     *)
(* with E_R(0) = 0 and the limit R to infinity for w = u2 - u1.             *)
(* ------------------------------------------------------------------------- *)

(* E_R(t) <= D T exp(2 G T) / R from the rate bound and Gronwall.           *)
let NSR_CLOSURE_ENERGY_DECAY = prove
 (`!tmax (u1:real^3->real->real^3) (p1:real^3->real->real)
         (u2:real^3->real->real^3) (p2:real^3->real->real) G D R0.
     nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2 /\
     (!x. u1 x (&0) = u2 x (&0)) /\ &0 <= G /\ &0 <= D /\
     (!R t. R0 <= R /\ &0 <= t /\ t <= tmax
            ==> &2 * drop(integral (:real^3)
                    (\x. lift(nsr_cut R x pow 8 *
                              sum(1..3) (\i. (u2 x t$i - u1 x t$i) *
                                (ns_partial 0 (\x t. u2 x t$i) x t -
                                 ns_partial 0 (\x t. u1 x t$i) x t))))) <=
                &2 * G * nsr_energy R (\x. u2 x t - u1 x t) + D / R)
     ==> !R t. R0 <= R /\ &0 < R /\ &0 <= t /\ t <= tmax
               ==> nsr_energy R (\x. u2 x t - u1 x t) <=
                   (D * tmax * exp(&2 * G * tmax)) / R`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "RB")))))) THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `t:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s. nsr_energy R (\x. (u2:real^3->real->real^3) x s - u1 x s)`;
    `\s. &2 * drop(integral (:real^3)
            (\x. lift(nsr_cut R x pow 8 *
                      sum(1..3) (\i. ((u2:real^3->real->real^3) x s$i -
                                      (u1:real^3->real->real^3) x s$i) *
                        (ns_partial 0 (\x t. u2 x t$i) x s -
                         ns_partial 0 (\x t. u1 x t$i) x s)))))`;
    `&2 * G`; `D / R`; `tmax:real`] NSR_GRONWALL_RATE) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[nsr_energy] THEN
      ASM_REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_POW_ZERO; ARITH_EQ;
                      REAL_MUL_RZERO; LIFT_NUM; INTEGRAL_0; DROP_VEC];
      X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NSR_WEIGHTED_ENERGY_DERIV THEN
        MAP_EVERY EXISTS_TAC [`p1:real^3->real->real`; `p2:real^3->real->real`] THEN
        ASM_REWRITE_TAC[];
        USE_THEN "RB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `D / R * t * exp(&2 * G * t)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `t * exp(&2 * G * t) <= tmax * exp(&2 * G * tmax)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `G * t <= G * tmax` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= D * inv R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D * inv R) * (t * exp(&2 * G * t)) <=
                (D * inv R) * (tmax * exp(&2 * G * tmax))` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_R3_COMPARISON = prove
 (`NS_R3_COMPARISON_STATEMENT`,
  REWRITE_TAC[NS_R3_COMPARISON_STATEMENT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `tmax = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN
    STRIP_TAC THEN SUBGOAL_THEN `t = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < tmax` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nsr_regular tmax u1 p1 /\ nsr_regular tmax u2 p2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[nsr_regular] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`nu:real`; `tmax:real`; `f:real^3->real->real^3`;
                 `u1:real^3->real->real^3`; `p1:real^3->real->real`;
                 `u2:real^3->real->real^3`; `p2:real^3->real->real`;
                 `K:real^3->bool`; `M:real`] NSR_RATE_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real` (X_CHOOSE_THEN `D:real`
    (X_CHOOSE_THEN `R0:real` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `p1:real^3->real->real`;
                 `u2:real^3->real->real^3`; `p2:real^3->real->real`;
                 `G:real`; `D:real`; `R0:real`] NSR_CLOSURE_ENERGY_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tmax:real`; `\x t. (u2:real^3->real->real^3) x t - u1 x t`;
                 `D * tmax * exp(&2 * G * tmax)`; `R0:real`] NSR_ENERGY_LIMIT_ZERO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`tmax:real`; `u2:real^3->real->real^3`; `p2:real^3->real->real`]
        NSR_SLAB_CONTINUITY);
      MP_TAC(ISPECL [`tmax:real`; `u1:real^3->real->real^3`; `p1:real^3->real->real`]
        NSR_SLAB_CONTINUITY)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
  ASM_REWRITE_TAC[VECTOR_SUB_EQ] THEN MESON_TAC[]);;

