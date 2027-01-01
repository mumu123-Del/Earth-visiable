(* ========================================================================= *)
(* File ns_pf_cov_hsest.ml: the column estimates (7.28) of Proposition 7.5   *)
(* per label with uniform constants, NS_PF_HS_COL_EST (piece (B) of          *)
(* NS_PF_COV_H_SBOX2 in ns_pf_cov_hsbox.ml): for bands beyond a threshold N, *)
(* h0 <= sqrt(S) h <= C and sqrt(S) |col - h m| <= C h, h the scalar and m   *)
(* the leading direction of ns_pf_cov_hscol.ml.  Route: t-coordinates        *)
(* v = (t + r0)/c_i, Gaussian envelope bounds (ns_pf_cov_env.ml), the pulse  *)
(* frame of pulse_strong, the y-ratio clause of hpulse, and atn-type         *)
(* integral bounds.                                                          *)
(*                                                                           *)
(* Fragment s0: scalar and integral tools.                                   *)
(* ========================================================================= *)

needs "src/ns_pf_cov_hscol.ml";;
needs "src/ns_pf_cov_env.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_PF_HSE_EXP_INV = prove
 (`!y. &0 <= y ==> exp(--y) <= inv(&1 + y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 + y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_EXP_NEG; real_div; REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_EXP_LE_X]);;

let NS_PF_HSE_EXP_INV2 = prove
 (`!y. &0 <= y ==> (&1 + y) * exp(--y) <= &4 * inv(&1 + y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 + y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < exp y` ASSUME_TAC THENL [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + y) pow 2 <= &4 * exp y` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&1 + y / &2) pow 2 <= exp y` ASSUME_TAC THENL
     [SUBGOAL_THEN `exp y = exp(y / &2) pow 2` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_EXP_LE_X] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&4 * (&1 + y / &2) pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `(&1 + y / &2) pow 2 = &1 + y + y pow 2 / &4`;
                  REAL_ARITH `(&1 + y) pow 2 = &1 + &2 * y + y pow 2`] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_NEG] THEN
  SUBGOAL_THEN `(&1 + y) * inv(exp y) = ((&1 + y) pow 2 * inv(exp y)) * inv(&1 + y) /\
                &4 * inv(&1 + y) = ((&4 * exp y) * inv(exp y)) * inv(&1 + y)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MAP_EVERY UNDISCH_TAC [`&0 < &1 + y`; `&0 < exp y`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* sqrt(a) |t| <= (1 + a t^2) / 2.                                          *)
let NS_PF_HSE_AMGM = prove
 (`!a t. &0 <= a ==> sqrt a * abs t <= (&1 + a * t pow 2) / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a * t pow 2 = (sqrt a * abs t) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; REAL_POW2_ABS] THEN ASM_SIMP_TAC[SQRT_POW_2]; ALL_TAC] THEN
  MP_TAC(SPEC `sqrt a * abs t - &1` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* The integral of 1 / (1 + a t^2) over [-A, A].                             *)
let NS_PF_HSE_ATN_HAS = prove
 (`!a A. &0 < a /\ &0 <= A
     ==> ((\t. inv(&1 + a * t pow 2)) has_real_integral
          (atn(sqrt a * A) / sqrt a - atn(sqrt a * --A) / sqrt a)) (real_interval[--A,A])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt a` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. atn(sqrt a * t) / sqrt a`; `\t. inv(&1 + a * t pow 2)`; `--A`; `A:real`]
    REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  SUBGOAL_THEN `sqrt a pow 2 = a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + a * x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= z ==> &0 < &1 + z`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN REAL_DIFF_TAC THEN
  MAP_EVERY UNDISCH_TAC [`sqrt a pow 2 = a`; `&0 < sqrt a`; `&0 < &1 + a * x pow 2`] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_HSE_ATN_INT = prove
 (`!a A. &0 < a /\ &0 <= A
     ==> (\t. inv(&1 + a * t pow 2)) real_integrable_on real_interval[--A,A] /\
         real_integral (real_interval[--A,A]) (\t. inv(&1 + a * t pow 2)) <= pi / sqrt a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_HSE_ATN_HAS) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[real_integrable_on]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `&0 < sqrt a` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `atn(sqrt a * A) / sqrt a - atn(sqrt a * --A) / sqrt a =
                inv(sqrt a) * (atn(sqrt a * A) - atn(sqrt a * --A)) /\
                pi / sqrt a = inv(sqrt a) * pi` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `sqrt a * A` ATN_BOUND) THEN MP_TAC(SPEC `sqrt a * --A` ATN_BOUND) THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_HSE_S0_LOADED\n";;

(* ========================================================================= *)
(* Fragment s1: the frame algebra of (7.28).  With n the phase normal, th    *)
(* the pulse (n . th = 0), Ka = n_tan / |n_tan|, Na its rotation and the     *)
(* y-ratio clause y = c0 sqrt(1+s^2) th_1 + O(e th_1),                       *)
(*   th_1 th_tan = th_1^2 (c0 sqrt(1+u^2) N - sigma u K) + error,            *)
(* the error bounded by th_1^2 (|s - sigma u| + e + d/B) up to constants,    *)
(* where |n - B (s, K)| <= d componentwise.                                  *)
(* ========================================================================= *)

let NS_PF_HSE_NORM2_LIP = prove
 (`!x1 x2 y1 y2. abs(sqrt(x1 pow 2 + x2 pow 2) - sqrt(y1 pow 2 + y2 pow 2)) <=
                 abs(x1 - y1) + abs(x2 - y2)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `sqrt(x1 pow 2 + x2 pow 2) = norm(vector[x1; x2]:real^2) /\
                sqrt(y1 pow 2 + y2 pow 2) = norm(vector[y1; y2]:real^2)` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[vector_norm; DOT_2; VECTOR_2; REAL_POW_2]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `norm(vector[x1; x2] - vector[y1; y2]:real^2)` THEN
  REWRITE_TAC[REAL_ABS_SUB_NORM] THEN
  MP_TAC(ISPEC `vector[x1; x2] - vector[y1; y2]:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2]);;

(* sqrt(1 + s^2) is 1-Lipschitz in |s|.                                      *)
let NS_PF_HSE_SQRT1_LIP = prove
 (`!s u sg. (sg = &1 \/ sg = --(&1))
            ==> abs(sqrt(&1 + s pow 2) - sqrt(&1 + u pow 2)) <= abs(s - sg * u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&1`; `s:real`; `&1`; `sg * u`] NS_PF_HSE_NORM2_LIP) THEN
  ASM_REWRITE_TAC[REAL_POW_ONE; REAL_POW_MUL; REAL_SUB_REFL; REAL_ABS_NUM; REAL_ADD_LID] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_NEG; REAL_POW_ONE; ARITH; REAL_MUL_LID]);;

print_string "NS_PF_HSE_S1A_LOADED\n";;

(* The frame algebra, with explicit error terms.                              *)
let NS_PF_HSE_FRAME = prove
 (`!n1 n2 n3 a1 a2 a3 k1 k2 B s c0 u sg d e.
     k1 pow 2 + k2 pow 2 = &1 /\ &0 < B /\ &0 <= d /\ &4 * d <= B /\
     abs(n1 - B * s) <= d /\ abs(n2 - B * k1) <= d /\ abs(n3 - B * k2) <= d /\
     n1 * a1 + n2 * a2 + n3 * a3 = &0 /\ &0 < a1 /\
     abs((a2 * n3 - a3 * n2) / sqrt(n2 pow 2 + n3 pow 2) - c0 * sqrt(&1 + s pow 2) * a1) <= e * a1 /\
     (sg = &1 \/ sg = --(&1))
     ==> abs(a1 * a2 - a1 pow 2 * (c0 * sqrt(&1 + u pow 2) * k2 - sg * u * k1)) +
         abs(a1 * a3 - a1 pow 2 * (--(c0 * sqrt(&1 + u pow 2) * k1) - sg * u * k2)) <=
         a1 pow 2 * (&2 * (&1 + abs c0) * abs(s - sg * u) + &2 * e +
                     d / B * (&4 + &20 * abs s + &12 * abs c0 * sqrt(&1 + s pow 2)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ABBREV_TAC `r = sqrt(n2 pow 2 + n3 pow 2)` THEN
  SUBGOAL_THEN `abs(r - B) <= &2 * d` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    MP_TAC(SPECL [`n2:real`; `n3:real`; `B * k1`; `B * k2`] NS_PF_HSE_NORM2_LIP) THEN
    SUBGOAL_THEN `sqrt((B * k1) pow 2 + (B * k2) pow 2) = B` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL; GSYM REAL_ADD_LDISTRIB] THEN ASM_REWRITE_TAC[REAL_MUL_RID] THEN
      MATCH_MP_TAC POW_2_SQRT THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `B / &2 <= r /\ &0 < r` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r pow 2 = n2 pow 2 + n3 pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC SQRT_POW_2 THEN
    MP_TAC(SPEC `n2:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `n3:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs k1 <= &1 /\ abs k2 <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ABS_SQUARE_LE_1] THEN
    MP_TAC(SPEC `k1:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `k2:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(n2 / r) <= &1 /\ abs(n3 / r) <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ABS_SQUARE_LE_1; REAL_POW_DIV] THEN
    SUBGOAL_THEN `&0 < r pow 2` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    MP_TAC(SPEC `n2:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `n3:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the error terms *)
  ABBREV_TAC `E1 = n1 / r - s` THEN ABBREV_TAC `E2 = n2 / r - k1` THEN ABBREV_TAC `E3 = n3 / r - k2` THEN
  ABBREV_TAC `Y = (a2 * n3 - a3 * n2) / r` THEN
  ABBREV_TAC `Q = Y / a1 - c0 * sqrt(&1 + s pow 2)` THEN
  ABBREV_TAC `D = sqrt(&1 + s pow 2) - sqrt(&1 + u pow 2)` THEN
  SUBGOAL_THEN `abs E1 <= (&2 * d / B) * (&1 + &2 * abs s)` ASSUME_TAC THENL
   [EXPAND_TAC "E1" THEN
    SUBGOAL_THEN `n1 / r - s = ((n1 - B * s) + s * (B - r)) / r` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < r ==> abs r = r`; REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `d + abs s * (&2 * d)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `abs x <= a /\ abs y <= b ==> abs(x + y) <= a + b`) THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `((&2 * d / B) * (&1 + &2 * abs s)) * (B / &2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= a`) THEN UNDISCH_TAC `&0 < B` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n k. abs(n - B * k) <= d /\ abs k <= &1 ==> abs(n / r - k) <= &6 * d / B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `n / r - k = ((n - B * k) + k * (B - r)) / r` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < r ==> abs r = r`; REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `d + &1 * (&2 * d)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `abs x <= a /\ abs y <= b ==> abs(x + y) <= a + b`) THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&6 * d / B) * (B / &2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= a`) THEN UNDISCH_TAC `&0 < B` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs E2 <= &6 * d / B /\ abs E3 <= &6 * d / B` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E2"; "E3"] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs Q <= e` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN EXPAND_TAC "Y" THEN
    SUBGOAL_THEN `(a2 * n3 - a3 * n2) / r / a1 - c0 * sqrt(&1 + s pow 2) =
                  ((a2 * n3 - a3 * n2) / r - c0 * sqrt(&1 + s pow 2) * a1) / a1` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < a1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < r ==> abs r = r`; REAL_LE_LDIV_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs D <= abs(s - sg * u)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC NS_PF_HSE_SQRT1_LIP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the two identities *)
  SUBGOAL_THEN
   `a1 * a2 - a1 pow 2 * (c0 * sqrt(&1 + u pow 2) * k2 - sg * u * k1) =
    a1 pow 2 * (--((s - sg * u) * k1) - s * E2 - E1 * (n2 / r) + c0 * D * k2 +
                c0 * sqrt(&1 + s pow 2) * E3 + Q * (n3 / r)) /\
    a1 * a3 - a1 pow 2 * (--(c0 * sqrt(&1 + u pow 2) * k1) - sg * u * k2) =
    a1 pow 2 * (--((s - sg * u) * k2) - s * E3 - E1 * (n3 / r) - c0 * D * k1 -
                c0 * sqrt(&1 + s pow 2) * E2 - Q * (n2 / r))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MAP_EVERY EXPAND_TAC ["E1"; "E2"; "E3"; "Q"; "Y"; "D"] THEN
    UNDISCH_TAC `n1 * a1 + n2 * a2 + n3 * a3 = &0` THEN
    UNDISCH_TAC `r pow 2 = n2 pow 2 + n3 pow 2` THEN
    MAP_EVERY UNDISCH_TAC [`&0 < r`; `&0 < a1`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_POW2_ABS] THEN
  REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN
  SUBGOAL_THEN `&0 <= sqrt(&1 + s pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((s - sg * u) * k1) <= abs(s - sg * u) /\ abs((s - sg * u) * k2) <= abs(s - sg * u) /\
    abs(s * E2) <= abs s * (&6 * d / B) /\ abs(s * E3) <= abs s * (&6 * d / B) /\
    abs(E1 * (n2 / r)) <= (&2 * d / B) * (&1 + &2 * abs s) /\
    abs(E1 * (n3 / r)) <= (&2 * d / B) * (&1 + &2 * abs s) /\
    abs(c0 * D * k2) <= abs c0 * abs(s - sg * u) /\ abs(c0 * D * k1) <= abs c0 * abs(s - sg * u) /\
    abs(c0 * sqrt(&1 + s pow 2) * E3) <= abs c0 * sqrt(&1 + s pow 2) * (&6 * d / B) /\
    abs(c0 * sqrt(&1 + s pow 2) * E2) <= abs c0 * sqrt(&1 + s pow 2) * (&6 * d / B) /\
    abs(Q * (n3 / r)) <= e /\ abs(Q * (n2 / r)) <= e`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    REPEAT CONJ_TAC THEN
    TRY(GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[REAL_ABS_POS] THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN NO_TAC) THEN
    TRY(GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REWRITE_TAC[REAL_ABS_POS] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[REAL_MUL_ASSOC] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LE_MUL] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[REAL_ABS_POS] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_REWRITE_TAC[REAL_ABS_POS] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[REAL_ABS_POS] THEN NO_TAC) THEN
    NO_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d / B * abs s * abs c0 * sqrt(&1 + s pow 2) /\ &0 <= d / B /\
                &0 <= d / B * abs s /\ &0 <= d / B * abs c0 * sqrt(&1 + s pow 2)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= d / B` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[real_div]) THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_HSE_S1_LOADED\n";;

(* ========================================================================= *)
(* Fragment s2: the canonical point of rectangle coordinate t, the label     *)
(* frame |K| = 1, and the pointwise column error                              *)
(*   |q(t) - w(t) m| <= w(t) (A1 |t| + A2 / S),                               *)
(* w = (1/2) psi^2 th_1^2, from the frame algebra of s1.                      *)
(* ========================================================================= *)

(* The canonical point.                                                      *)
let NS_PF_HSE_CANON = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3) t.
     ns_slot_system c g /\ x IN ns_cdom (ns69_h c) /\ abs t <= ns69g_r0 g
     ==> pastecart x (ns_pf_hs_yz c g lab (vector[&0; t])) IN ns_Ecl c g lab /\
         ns_vcoord c g lab (ns_pf_hs_yz c g lab (vector[&0; t])) =
         (t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab) /\
         &0 <= ns_vcoord c g lab (ns_pf_hs_yz c g lab (vector[&0; t])) /\
         ns_vcoord c g lab (ns_pf_hs_yz c g lab (vector[&0; t])) <= ns_Ls c g lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `vector[&0; t]:real^2`]
    NS_PF_HS_YZ_FACTS) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_pf_hs_yz c g lab (vector[&0; t]) IN ns_rect c g (ns69g_r0 g) lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`&0`; `t:real`; `vec 0:real^2`] THEN
    ASM_REWRITE_TAC[NS_PF_HS_ZVEC_0; NS_PF_HS_YZ_JPOW; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_Ecl; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `ns_pf_hs_yz c g lab (vector[&0; t])`] NS_PF_CLASSES_VCOORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[ns_vcoord]);;

(* The label frame is orthonormal.                                            *)
let NS_PF_HSE_LK_UNIT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab))
     ==> ns_lK c g lab$1 pow 2 + ns_lK c g lab$2 pow 2 = &1 /\
         ns_lN c g lab = vector[ns_lK c g lab$2; --(ns_lK c g lab$1)]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_lK; VECTOR_2; REAL_POW_NEG; ARITH; REAL_NEG_NEG] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_lN; VECTOR_MUL_COMPONENT; REAL_POW_MUL] THEN
    SUBGOAL_THEN `ns_shear c (ns_lband lab) (ns69g_x0 g lab)$1 pow 2 +
                  ns_shear c (ns_lband lab) (ns69g_x0 g lab)$2 pow 2 =
                  norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) pow 2` MP_TAC THENL
     [REWRITE_TAC[NORM_POW_2; DOT_2; REAL_POW_2]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab))` THEN
    REWRITE_TAC[REAL_POW_INV] THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]]);;

print_string "NS_PF_HSE_S2A_LOADED\n";;

(* The slope at the canonical point.                                          *)
let NS_PF_HSE_SLOPE = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab t.
     &0 < ns69g_r0 g /\ &0 < us /\ abs t <= ns69g_r0 g
     ==> abs(ns_lslope c g us lab ((t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)) -
             ns_lsign lab * us) = us * abs t / (&2 * ns69g_r0 g) /\
         abs(ns_lslope c g us lab ((t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab))) <=
         &3 * us / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_lslope c g us lab ((t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)) =
                ns_lsign lab * (us + us * t / (&2 * ns69g_r0 g))` SUBST1_TAC THENL
   [REWRITE_TAC[ns_lslope; ns_Ls] THEN AP_TERM_TAC THEN
    MAP_EVERY UNDISCH_TAC [`&0 < ns69g_r0 g`; `&0 < ns_cband (ns69_h c) (ns_lband lab)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_lsign lab) = &1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_lsign] THEN COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  REWRITE_TAC[REAL_ARITH `(u + x) - u = x:real`] THEN
  SUBGOAL_THEN `&0 < &2 * ns69g_r0 g` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_NUM; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  SUBGOAL_THEN `abs(us * t / (&2 * ns69g_r0 g)) <= us / &2` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_ABS_NUM; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    SUBGOAL_THEN `abs t / (&2 * ns69g_r0 g) <= &1 / &2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `us * abs t / (&2 * ns69g_r0 g) <= us * &1 / &2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* The pointwise column error.                                                *)
let NS_PF_HSE_POINT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 Cs cs
    (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab (x:real^3) t L2.
     ns69_setup c g us /\ &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_pf_pulse_strong c g us Cs cs Bf Bl E /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c) /\ x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     abs t <= ns69g_r0 g /\ &0 < cs /\ &4 * Cs <= cs * ns_bS (ns_lband lab) /\
     &0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\ abs(ns_lc0 c g lab) <= L2
     ==> c1 * ns_lenv c g us lab ((t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab))
           <= ns_pf_hs_th c g th lab x t$1 /\
         ns_pf_hs_th c g th lab x t$1
           <= Cp * ns_lenv c g us lab ((t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)) /\
         norm(ns_pf_hs_q c g th lab x t -
              ((&1 / &2) * ns69g_psi g ((t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2 *
               ns_pf_hs_th c g th lab x t$1 pow 2) % ns_pf_hs_m c g us lab)
         <= ((&1 / &2) * ns69g_psi g ((t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2 *
             ns_pf_hs_th c g th lab x t$1 pow 2) *
            ((&1 + L2) * us / ns69g_r0 g * abs t +
             (&2 * Cp + Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us)) / ns_bS (ns_lband lab))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^3`; `t:real`]
    NS_PF_HSE_CANON) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = pastecart (x:real^3) (ns_pf_hs_yz c g lab (vector[&0; t]))` THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) = x /\
                sndcart p = ns_pf_hs_yz c g lab (vector[&0; t])` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_hs_th c g th lab x t = th lab (p:real^(3,2)finite_sum)` SUBST1_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[ns_pf_hs_th]; ALL_TAC] THEN
  ABBREV_TAC `v = (t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)` THEN
  SUBGOAL_THEN `&0 <= v /\ v <= ns_Ls c g lab` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  (* hpulse at p *)
  UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* pulse_strong at p *)
  UNDISCH_TAC `ns_pf_pulse_strong c g us Cs cs Bf Bl E` THEN REWRITE_TAC[ns_pf_pulse_strong] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `lab:num#(int#int#int)#bool`)
    (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (* frame and slope facts *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_HSE_LK_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `t:real`]
    NS_PF_HSE_SLOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (p:real^(3,2)finite_sum)$1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `c1 * ns_lenv c g us lab v` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[NS_PF_COV_LENV_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN
    UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `S = ns_bS (ns_lband lab)` THEN
  ABBREV_TAC `nv = ns_lnorm c g us lab p` THEN ABBREV_TAC `a = (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `B = ns_lBs c g us lab` THEN ABBREV_TAC `sl = ns_lslope c g us lab v` THEN
  ABBREV_TAC `k1 = ns_lK c g lab$1` THEN ABBREV_TAC `k2 = ns_lK c g lab$2` THEN
  ABBREV_TAC `c0 = ns_lc0 c g lab` THEN ABBREV_TAC `sg = ns_lsign lab` THEN
  SUBGOAL_THEN `abs((nv:real^3)$1 - B * sl) <= Cs / S /\ abs((nv:real^3)$2 - B * k1) <= Cs / S /\
                abs((nv:real^3)$3 - B * k2) <= Cs / S` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `norm(nv - B % vector[sl; k1; k2]:real^3) <= Cs / S` MP_TAC THENL
     [MP_TAC(ISPEC `ns_lnormd c g us lab p` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MP_TAC th) THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= z ==> x <= z`) THENL
     [MP_TAC(ISPECL [`nv - B % vector[sl; k1; k2]:real^3`; `1`] COMPONENT_LE_NORM);
      MP_TAC(ISPECL [`nv - B % vector[sl; k1; k2]:real^3`; `2`] COMPONENT_LE_NORM);
      MP_TAC(ISPECL [`nv - B % vector[sl; k1; k2]:real^3`; `3`] COMPONENT_LE_NORM)] THEN
    REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_3];
    ALL_TAC] THEN
  SUBGOAL_THEN `sg = &1 \/ sg = --(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN REWRITE_TAC[ns_lsign] THEN COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < B /\ &0 < Cs` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * (Cs / S) <= B` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `cs:real` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`(nv:real^3)$1`; `(nv:real^3)$2`; `(nv:real^3)$3`; `(a:real^3)$1`; `(a:real^3)$2`; `(a:real^3)$3`; `k1:real`; `k2:real`; `B:real`; `sl:real`;
                `c0:real`; `us:real`; `sg:real`; `Cs / S`; `Cp / S`] NS_PF_HSE_FRAME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `nv dot (a:real^3) = &0` THEN REWRITE_TAC[DOT_3] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  (* the vector form *)
  SUBGOAL_THEN
   `ns_pf_hs_q c g th lab x t -
    (&1 / &2 * ns69g_psi g ((t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2 * (a:real^3)$1 pow 2) %
    ns_pf_hs_m c g us lab =
    (&1 / &2 * ns69g_psi g ((t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) %
    vector[(a:real^3)$1 * (a:real^3)$2 - (a:real^3)$1 pow 2 * (c0 * sqrt(&1 + us pow 2) * k2 - sg * us * k1);
           (a:real^3)$1 * (a:real^3)$3 - (a:real^3)$1 pow 2 * (--(c0 * sqrt(&1 + us pow 2) * k1) - sg * us * k2)]:real^2`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_hs_q; ns_pf_hs_th; ns_pf_hs_m] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT;
                VECTOR_2] THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `W = &1 / &2 * ns69g_psi g ((t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2` THEN
  SUBGOAL_THEN `&0 <= W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 * ns69g_psi g ((t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2 * (a:real^3)$1 pow 2 =
                W * a$1 pow 2` SUBST1_TAC THENL
   [EXPAND_TAC "W" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `vector[(a:real^3)$1 * a$2 - a$1 pow 2 * (c0 * sqrt(&1 + us pow 2) * k2 - sg * us * k1);
                       a$1 * a$3 - a$1 pow 2 * (--(c0 * sqrt(&1 + us pow 2) * k1) - sg * us * k2)]:real^2`
    NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_2] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP (REAL_ARITH `x <= y ==> y <= z ==> x <= z`) th)) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  (* the scalar bound *)
  SUBGOAL_THEN `abs(sl - sg * us) = us * abs t / (&2 * ns69g_r0 g)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["sl"; "sg"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs sl <= &3 * us / &2` ASSUME_TAC THENL
   [EXPAND_TAC "sl" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs c0 <= L2` ASSUME_TAC THENL [EXPAND_TAC "c0" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&1 + sl pow 2) <= &1 + abs sl` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN REWRITE_TAC[REAL_POW2_ABS] THEN
    MP_TAC(SPEC `sl:real` REAL_LE_POW_2) THEN REWRITE_TAC[REAL_ARITH `(&1 + x) pow 2 = &1 + &2 * x + x pow 2`] THEN
    SUBGOAL_THEN `abs sl pow 2 = sl pow 2` MP_TAC THENL [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
    MP_TAC(SPEC `sl:real` REAL_ABS_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt(&1 + sl pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN MP_TAC(SPEC `sl:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (&1 + abs c0) * abs(sl - sg * us) <= (&1 + L2) * us / ns69g_r0 g * abs t`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&2 * (&1 + abs c0) * us * abs t / (&2 * ns69g_r0 g) =
                  (&1 + abs c0) * (us / ns69g_r0 g * abs t)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + L2) * us / ns69g_r0 g * abs t = (&1 + L2) * (us / ns69g_r0 g * abs t)`
    SUBST1_TAC THENL [REWRITE_TAC[REAL_MUL_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cs / S / B * (&4 + &20 * abs sl + &12 * abs c0 * sqrt(&1 + sl pow 2)) <=
                Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us) / S` ASSUME_TAC THENL
   [SUBGOAL_THEN `Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us) / S =
                  (Cs / S / cs) * (&4 + &30 * us + &12 * L2 + &18 * L2 * us)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < S` THEN UNDISCH_TAC `&0 < cs` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `&0 <= Cs / S` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[GSYM real_div] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 <= y ==> &0 <= &4 + &20 * x + &12 * y`) THEN
      REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      SUBGOAL_THEN `abs c0 * sqrt(&1 + sl pow 2) <= L2 * (&1 + &3 * us / &2)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (Cp / S) + Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us) / S =
                (&2 * Cp + Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us)) / S` ASSUME_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_HSE_S2_LOADED\n";;

(* ========================================================================= *)
(* Fragment s3: the t-integrals.  w(t) = (1/2) psi^2 th_1^2 is continuous,  *)
(* h = K0 int w with K0 = (1 + bg^2) int chig^2 > 0, and the envelope gives  *)
(* the Gaussian bounds in t: P = exp(-k t^2 / (4 r0 c_i)) up to k1 <= k <= k2.*)
(* ========================================================================= *)

(* A continuous nonnegative function positive at an interior point has a     *)
(* positive integral.                                                         *)
let NS_PF_HSE_INT_POS = prove
 (`!f a b x0. f real_continuous_on real_interval[a,b] /\
              (!x. x IN real_interval[a,b] ==> &0 <= f x) /\
              a < x0 /\ x0 < b /\ &0 < f x0
              ==> &0 < real_integral (real_interval[a,b]) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `(f:real->real) real_continuous_on real_interval[a,b]`) THEN
  REWRITE_TAC[real_continuous_on] THEN DISCH_THEN(MP_TAC o SPEC `x0:real`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(f:real->real) x0 / &2`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))) THEN
  ABBREV_TAC `e = min d (min (x0 - a) (b - x0)) / &2` THEN
  SUBGOAL_THEN `&0 < e /\ e < d /\ a <= x0 - e /\ x0 + e <= b` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real->real) real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real->real) real_integrable_on real_interval[x0 - e,x0 + e]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `real_interval[a,b]` THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LTE_TRANS `real_integral (real_interval[x0 - e,x0 + e]) (f:real->real)` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `real_integral (real_interval[x0 - e,x0 + e]) (\x:real. f(x0) / &2)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_ARITH `&0 < e ==> x0 - e <= x0 + e`] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN
      X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      USE_THEN "cont" (MP_TAC o SPEC `x:real`) THEN
      ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_INTEGRAL_SUBSET_LE THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC]);;

(* The weight w is continuous on [-r0, r0].                                   *)
let NS_PF_HSE_W_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> (\t. lift(&1 / &2 * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2 *
                   ns_pf_hs_th c g th lab x (drop t)$1 pow 2)) continuous_on
         interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `lab:num#(int#int#int)#bool`;
                `x:real^3`] NS_PF_HS_TH_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t. lift(&1 / &2 * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2 *
              ns_pf_hs_th c g th lab x (drop t)$1 pow 2)) =
    (\t. (&1 / &2 * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) %
         lift(ns_pf_hs_th c g th lab x (drop t)$1 pow 2))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    REWRITE_TAC[REAL_POW_2; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN
    TRY(MATCH_MP_TAC(TAUT `p ==> p /\ p`)) THEN
    MATCH_MP_TAC NS_PF_HS_REAL_COMPOSE_GEN THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\t:real^1. lift((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g))) =
                  (\t. inv(&2 * ns69g_r0 g) % t + lift(ns69g_r0 g * inv(&2 * ns69g_r0 g)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; DROP_ADD; DROP_CMUL] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    REWRITE_TAC[REAL_POW_2; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN
    TRY CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_HSE_S3A_LOADED\n";;

(* Vector integrals of lifted real functions over lifted intervals.           *)
let NS_PF_HSE_RINT = prove
 (`!f a b. f real_continuous_on real_interval[a,b]
           ==> f real_integrable_on real_interval[a,b] /\
               drop(integral (interval[lift a,lift b]) (\t. lift(f(drop t)))) =
               real_integral (real_interval[a,b]) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `f real_integrable_on real_interval[a,b]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL; IMAGE_LIFT_REAL_INTERVAL] THEN REWRITE_TAC[o_DEF]);;

(* Integral bounds from pointwise bounds.                                     *)
let NS_PF_HSE_INT_UPPER = prove
 (`!w a C r. &0 < a /\ &0 <= r /\ w real_continuous_on real_interval[--r,r] /\
             (!t. abs t <= r ==> &0 <= w t /\ w t <= C * exp(--(a * t pow 2)))
             ==> real_integral (real_interval[--r,r]) w <= C * pi / sqrt a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN ASM_REWRITE_TAC[REAL_ABS_NUM] THEN
    REWRITE_TAC[REAL_POW_ZERO; ARITH; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `r:real`] NS_PF_HSE_ATN_INT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `real_integral (real_interval[--r,r]) (\t. C * inv(&1 + a * t pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS; REAL_INTEGRABLE_LMUL] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `C * exp(--(a * t pow 2))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_HSE_EXP_INV THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_HSE_INT_TERR = prove
 (`!w a C r. &0 < a /\ &0 <= r /\ w real_continuous_on real_interval[--r,r] /\
             (!t. abs t <= r ==> &0 <= w t /\ w t <= C * exp(--(a * t pow 2)))
             ==> real_integral (real_interval[--r,r]) (\t. w t * abs t) <= &2 * C * pi / a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN ASM_REWRITE_TAC[REAL_ABS_NUM] THEN
    REWRITE_TAC[REAL_POW_ZERO; ARITH; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt a` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `r:real`] NS_PF_HSE_ATN_INT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\t. w t * abs t) real_continuous_on real_interval[--r,r]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\x:real. x`; `real_interval[--r,r]`] REAL_CONTINUOUS_ON_ABS) THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID; ETA_AX];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `real_integral (real_interval[--r,r]) (\t. (&2 * C / sqrt a) * inv(&1 + a * t pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS; REAL_INTEGRABLE_LMUL] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= a * t pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(C * exp(--(a * t pow 2))) * abs t` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    MP_TAC(SPECL [`a:real`; `t:real`] NS_PF_HSE_AMGM) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
    MP_TAC(SPEC `a * t pow 2` NS_PF_HSE_EXP_INV2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs t <= (&1 + a * t pow 2) / (&2 * sqrt a)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < x ==> &0 < &2 * x`] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `C * exp(--(a * t pow 2)) * (&1 + a * t pow 2) / (&2 * sqrt a)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `C * exp(--(a * t pow 2)) * (&1 + a * t pow 2) / (&2 * sqrt a) =
                  (C / (&2 * sqrt a)) * ((&1 + a * t pow 2) * exp(--(a * t pow 2)))` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < sqrt a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `(&2 * C / sqrt a) * inv(&1 + a * t pow 2) = (C / (&2 * sqrt a)) * (&4 * inv(&1 + a * t pow 2))`
    SUBST1_TAC THENL [UNDISCH_TAC `&0 < sqrt a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN
    TRANS_TAC REAL_LE_TRANS `(&2 * C / sqrt a) * (pi / sqrt a)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `sqrt a * sqrt a = a` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_2] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`&0 < sqrt a`; `&0 < a`] THEN
      REPEAT DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN
      MAP_EVERY UNDISCH_TAC [`sqrt a * sqrt a = a`; `&0 < sqrt a`; `&0 < a`] THEN
      CONV_TAC REAL_FIELD]]);;

let NS_PF_HSE_INT_LOWER = prove
 (`!w r dl m0. &0 < dl /\ dl <= r /\ w real_continuous_on real_interval[--r,r] /\
               (!t. abs t <= r ==> &0 <= w t) /\ (!t. abs t <= dl ==> m0 <= w t)
               ==> &2 * dl * m0 <= real_integral (real_interval[--r,r]) w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `w real_integrable_on real_interval[--r,r] /\ w real_integrable_on real_interval[--dl,dl]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `real_interval[--r,r]` THEN
    ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `real_integral (real_interval[--dl,dl]) w` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `real_integral (real_interval[--dl,dl]) (\t:real. m0)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_ARITH `&0 < dl ==> --dl <= dl`] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN
      X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_INTEGRAL_SUBSET_LE THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t -> t = `r:real`)) (concl th))) THEN
    ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_HSE_S3B_LOADED\n";;

(* ========================================================================= *)
(* Fragment s4: the core estimates for one geometry (unscaled), then the    *)
(* S-scaling with uniform constants, and NS_PF_HS_COL_EST.                   *)
(* ========================================================================= *)

(* The envelope in t-coordinates.                                             *)
let NS_PF_HSE_GAUSS_T = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab t.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab /\ &0 < ns69g_r0 g /\ abs t <= ns69g_r0 g
     ==> exp(--(&5 * ns_llam0 c g lab * us pow 2 * t pow 2 /
                (&4 * ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab))))
           <= ns_lenv c g us lab ((t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)) /\
         ns_lenv c g us lab ((t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)) <=
         exp(--(&9 / &8 * ns_llam0 c g lab * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) *
                t pow 2 / (&4 * ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `(t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)`] NS_PF_CE_LENV_GAUSS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_Ls c g lab = (&2 * ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)` SUBST1_TAC THENL
     [REWRITE_TAC[ns_Ls; real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab) - ns_Ls c g lab / &2) pow 2 /
                (&2 * ns_Ls c g lab) = t pow 2 / (&4 * ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < ns69g_r0 g`; `&0 < ns_cband (ns69_h c) (ns_lband lab)`] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[]]);;

print_string "NS_PF_HSE_S4A_LOADED\n";;

let ns_pf_hse_K0 = new_definition
 `ns_pf_hse_K0 (g:ns69geo) =
    (&1 + ns_bg pow 2) *
    drop(integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]) (\t. lift(ns69g_chig g (drop t) pow 2)))`;;

let ns_pf_hse_w = new_definition
 `ns_pf_hse_w (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
              (lab:num#(int#int#int)#bool) (x:real^3) t =
    &1 / &2 * ns69g_psi g ((t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2 *
    ns_pf_hs_th c g th lab x t$1 pow 2`;;

(* The transverse constant K0 is positive.                                    *)
let NS_PF_HSE_K0_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) us. ns69_setup c g us ==> &0 < ns_pf_hse_K0 g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  SUBGOAL_THEN `(\s. ns69g_chig g s pow 2) real_continuous_on real_interval[--(ns69g_r0 g),ns69g_r0 g]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_hse_K0] THEN
  MP_TAC(ISPECL [`\s. ns69g_chig g s pow 2`; `--(ns69g_r0 g)`; `ns69g_r0 g`] NS_PF_HSE_RINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_HSE_INT_POS THEN EXISTS_TAC `s:real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs s < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_POW_2];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_2; REAL_LT_SQUARE] THEN ASM_REWRITE_TAC[]]);;

(* h as a real integral.                                                      *)
let NS_PF_HSE_H_REAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> ns_pf_hse_w c g th lab x real_continuous_on real_interval[--(ns69g_r0 g),ns69g_r0 g] /\
         ns_pf_hs_h c g th lab x =
         ns_pf_hse_K0 g * real_integral (real_interval[--(ns69g_r0 g),ns69g_r0 g]) (ns_pf_hse_w c g th lab x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_HSE_W_CONT) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_pf_hse_w c g th lab x real_continuous_on real_interval[--(ns69g_r0 g),ns69g_r0 g]`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL; o_DEF; ns_pf_hse_w] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_hs_h; ns_pf_hse_K0] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ns_pf_hse_w c g th lab x`; `--(ns69g_r0 g)`; `ns69g_r0 g`] NS_PF_HSE_RINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[ns_pf_hse_w]);;

print_string "NS_PF_HSE_S4B_LOADED\n";;

(* exp(-y)^2 = exp(-2 y) and monotonicity in the rate.                        *)
let NS_PF_HSE_EXP_SQ = prove
 (`!y. exp(--y) pow 2 = exp(--(&2 * y))`,
  GEN_TAC THEN REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* A positivity tactic for products and quotients.                         *)
let NS_PF_HSE_POS_TAC =
  REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_DIV) THEN CONJ_TAC) THEN
  TRY(MATCH_ACCEPT_TAC REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;;

(* The pointwise weight bounds.                                               *)
let NS_PF_HSE_W_PT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 Cs cs
    (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab (x:real^3) t L2.
     ns69_setup c g us /\ &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_pf_pulse_strong c g us Cs cs Bf Bl E /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c) /\ x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     abs t <= ns69g_r0 g /\ &0 < cs /\ &4 * Cs <= cs * ns_bS (ns_lband lab) /\
     &0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\ abs(ns_lc0 c g lab) <= L2
     ==> &0 <= ns_pf_hse_w c g th lab x t /\
         ns_pf_hse_w c g th lab x t <=
         (&1 / &2 * Cp pow 2) *
         exp(--((&9 / &8 * cs * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) /
                 (&2 * ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab))) * t pow 2)) /\
         (abs t <= &2 * ns69g_r0 g / &5 /\ t pow 2 <= ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab)
          ==> &1 / &2 * c1 pow 2 * exp(--(&5 * Cs * us pow 2 / &2)) <= ns_pf_hse_w c g th lab x t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`; `Cs:real`; `cs:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                `lab:num#(int#int#int)#bool`; `x:real^3`; `t:real`; `L2:real`] NS_PF_HSE_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS o
    check (fun th -> can (find_term (fun t -> t = `ns69_setup`)) (concl th))) THEN
  UNDISCH_TAC `ns_pf_pulse_strong c g us Cs cs Bf Bl E` THEN REWRITE_TAC[ns_pf_pulse_strong] THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `t:real`]
    NS_PF_HSE_GAUSS_T) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  ABBREV_TAC `P = ns_lenv c g us lab ((t + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab))` THEN
  ABBREV_TAC `a1 = ns_pf_hs_th c g th lab x t$1` THEN
  ABBREV_TAC `ps = ns69g_psi g ((t + ns69g_r0 g) / (&2 * ns69g_r0 g))` THEN
  ABBREV_TAC `ci = ns_cband (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `r = ns69g_r0 g` THEN ABBREV_TAC `L = ns_llam0 c g lab` THEN
  REWRITE_TAC[ns_pf_hse_w] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < P` ASSUME_TAC THENL [EXPAND_TAC "P" THEN REWRITE_TAC[NS_PF_COV_LENV_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `c1 * P` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ps pow 2 /\ ps pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2; ABS_SQUARE_LE_1] THEN
    EXPAND_TAC "ps" THEN FIRST_X_ASSUM(MP_TAC o SPEC `(t + r) / (&2 * r)` o
      check (fun th -> can (find_term (fun t -> t = `ns69g_psi g s <= &1`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    (* upper bound *)
    SUBGOAL_THEN `a1 pow 2 <= Cp pow 2 * P pow 2` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `P pow 2 <= exp(--((&9 / &8 * cs * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) /
                                    (&2 * r * ci)) * t pow 2))` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `exp(--(&9 / &8 * L * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) *
               t pow 2 / (&4 * r * ci))) pow 2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      REWRITE_TAC[NS_PF_HSE_EXP_SQ; REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
      SUBGOAL_THEN `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` ASSUME_TAC THENL
       [SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
         [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT];
        ALL_TAC] THEN
      ABBREV_TAC `a3 = (&1 + us pow 2) * sqrt(&1 + us pow 2)` THEN
      SUBGOAL_THEN `(&9 / &8 * cs * us pow 2 / a3 / (&2 * r * ci)) * t pow 2 =
                    (cs * (&9 / &8 * us pow 2 * t pow 2 / (a3 * &2 * r * ci))) /\
                    &2 * (&9 / &8 * L * us pow 2 / a3 * t pow 2 / (&4 * r * ci)) =
                    L * (&9 / &8 * us pow 2 * t pow 2 / (a3 * &2 * r * ci))`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THEN MAP_EVERY UNDISCH_TAC [`&0 < a3`; `&0 < r`; `&0 < ci`] THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN NS_PF_HSE_POS_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&1 / &2 * &1 * Cp pow 2 * P pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 / &2 * &1 * Cp pow 2 * P pow 2 = (&1 / &2 * Cp pow 2) * P pow 2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    (* lower bound near the centre *)
    STRIP_TAC THEN
    SUBGOAL_THEN `!s. abs(s - &1 / &2) <= &1 / &5 ==> ns69g_psi g s = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
    SUBGOAL_THEN `ps = &1` SUBST1_TAC THENL
     [EXPAND_TAC "ps" THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t -> t = `&1 / &5`)) (concl th))) THEN
      MP_TAC(SPECL [`t:real`; `r:real`] NS_PF_HS_HALF_SHIFT) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `&0 < &2 * r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ONE; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `c1 * exp(--(&5 * Cs * us pow 2 / &4)) <= a1` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `c1 * P` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `exp(--(&5 * L * us pow 2 * t pow 2 / (&4 * r * ci)))` THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
      SUBGOAL_THEN `t pow 2 / (&4 * r * ci) <= &1 / &4` ASSUME_TAC THENL
       [SUBGOAL_THEN `&0 < &4 * r * ci` ASSUME_TAC THENL
         [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= t pow 2 / (&4 * r * ci)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= L * us pow 2 /\ L * us pow 2 <= Cs * us pow 2` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `&5 * L * us pow 2 * t pow 2 / (&4 * r * ci) = &5 * (L * us pow 2) * (t pow 2 / (&4 * r * ci))`
      SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
      SUBGOAL_THEN `&5 * Cs * us pow 2 / &4 = &5 * (Cs * us pow 2) * (&1 / &4)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(c1 * exp(--(&5 * Cs * us pow 2 / &4))) pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL; NS_PF_HSE_EXP_SQ] THEN
      MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC]]);;

print_string "NS_PF_HSE_S4C_LOADED\n";;

(* The column error as an integral bound.                                     *)
let NS_PF_HSE_VEC = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 Cs cs
    (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab (x:real^3) L2 A1 A2.
     ns69_setup c g us /\ &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_pf_pulse_strong c g us Cs cs Bf Bl E /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c) /\ x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     &0 < cs /\ &4 * Cs <= cs * ns_bS (ns_lband lab) /\
     &0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\ abs(ns_lc0 c g lab) <= L2 /\
     (&1 + L2) * us / ns69g_r0 g = A1 /\
     (&2 * Cp + Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us)) / ns_bS (ns_lband lab) = A2
     ==> norm(ns_pf_cov_col c g th lab x - ns_pf_hs_h c g th lab x % ns_pf_hs_m c g us lab) <=
         ns_pf_hse_K0 g *
         real_integral (real_interval[--(ns69g_r0 g),ns69g_r0 g])
                       (\t. ns_pf_hse_w c g th lab x t * (A1 * abs t + A2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `lab:num#(int#int#int)#bool`;
                `x:real^3`] NS_PF_HSE_H_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `lab:num#(int#int#int)#bool`;
                `x:real^3`] NS_PF_HS_COL_PROD) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_hse_K0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `lab:num#(int#int#int)#bool`;
                `x:real^3`] NS_PF_HS_Q_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_HSE_K0_POS) THEN
  ABBREV_TAC `K0 = ns_pf_hse_K0 g` THEN ABBREV_TAC `r = ns69g_r0 g` THEN
  ABBREV_TAC `w = ns_pf_hse_w c g th lab x` THEN ABBREV_TAC `m = ns_pf_hs_m c g us lab` THEN
  ABBREV_TAC `s = interval[lift(--r),lift r]` THEN
  SUBGOAL_THEN `(\t. lift(w(drop t))) integrable_on s /\
                drop(integral s (\t. lift(w(drop t)))) = real_integral (real_interval[--r,r]) w`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`w:real->real`; `--r`; `r:real`] NS_PF_HSE_RINT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    UNDISCH_TAC `w real_continuous_on real_interval[--r,r]` THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. w(drop t) % m) integrable_on s /\
                integral s (\t. w(drop t) % m) = real_integral (real_interval[--r,r]) w % (m:real^2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(\t. w(drop t) % (m:real^2)) = (\v. drop v % m) o (\t. lift(w(drop t)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    SUBGOAL_THEN `linear (\v:real^1. drop v % (m:real^2))` ASSUME_TAC THENL
     [MATCH_MP_TAC LINEAR_VMUL_DROP THEN REWRITE_TAC[LINEAR_ID]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRABLE_LINEAR; INTEGRAL_LINEAR] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. ns_pf_hs_q c g th lab x (drop t)) integrable_on s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `K0 % integral s (\t. ns_pf_hs_q c g th lab x (drop t)) -
    (K0 * real_integral (real_interval[--r,r]) w) % (m:real^2) =
    K0 % integral s (\t. ns_pf_hs_q c g th lab x (drop t) - w(drop t) % m)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_SUB] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\t. w t * (A1 * abs t + A2)) real_continuous_on real_interval[--r,r]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MP_TAC(ISPECL [`\x:real. x`; `real_interval[--r,r]`] REAL_CONTINUOUS_ON_ABS) THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. w t * (A1 * abs t + A2)`; `--r`; `r:real`] NS_PF_HSE_RINT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN ASM_SIMP_TAC[INTEGRABLE_SUB] THEN CONJ_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    UNDISCH_TAC `(\t. w t * (A1 * abs t + A2)) real_continuous_on real_interval[--r,r]` THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL; o_DEF];
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`; `Cs:real`; `cs:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                `lab:num#(int#int#int)#bool`; `x:real^3`; `drop t`; `L2:real`] NS_PF_HSE_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN EXPAND_TAC "m" THEN
  REWRITE_TAC[ns_pf_hse_w] THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) && rhs(concl th) = `A1:real`)) THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_HSE_S4D_LOADED\n";;

(* ========================================================================= *)
(* Fragment s5: S-scaling with constants uniform in the band, and           *)
(* NS_PF_HS_COL_EST.                                                         *)
(* ========================================================================= *)

let NS_PF_HSE_SC_LOWER = prove
 (`!S ci r0 Tg. &1 <= S /\ &0 < r0 /\ &0 < Tg /\ inv(Tg * S) < ci
     ==> min (&2 * r0 / &5) (sqrt(r0 / Tg)) <= sqrt S * min (&2 * r0 / &5) (sqrt(r0 * ci))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= sqrt S` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `S:real`] SQRT_MONO_LE) THEN ASM_REWRITE_TAC[SQRT_1]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * r0 / &5` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ci` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `inv(Tg * S)` THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(r0 / Tg) <= sqrt S * sqrt(r0 * ci)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SQRT_MUL] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    SUBGOAL_THEN `inv(Tg * S) * (Tg * S) = &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `r0 / Tg = r0 * inv(Tg * S) * S` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < Tg`; `&1 <= S`] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `S * r0 * ci = r0 * ci * S` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * r0 / &5 <= sqrt S * (&2 * r0 / &5)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[real_min] THEN REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_PF_HSE_SC_UPPER = prove
 (`!S ci r0 k X. &0 < S /\ &0 < ci /\ S * ci <= &1 /\ &0 < r0 /\ &0 < k /\ &0 <= X
     ==> sqrt S * (X * pi / sqrt(k / (&2 * r0 * ci))) <= X * pi * sqrt(&2 * r0 / k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < k / (&2 * r0 * ci)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt S * (X * pi / sqrt(k / (&2 * r0 * ci))) =
                X * pi * sqrt(S / (k / (&2 * r0 * ci)))` SUBST1_TAC THENL
   [REWRITE_TAC[SQRT_DIV] THEN
    SUBGOAL_THEN `&0 < sqrt(k / (&2 * r0 * ci))` MP_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SQRT_MONO_LE THEN
  SUBGOAL_THEN `S / (k / (&2 * r0 * ci)) = (S * ci) * (&2 * r0 / k)` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < k`; `&0 < r0`; `&0 < ci`] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN NS_PF_HSE_POS_TAC);;

let NS_PF_HSE_SC_CI = prove
 (`!S ci. &0 < S /\ &0 < ci /\ S * ci <= &1 ==> sqrt S * ci <= inv(sqrt S)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt S` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt S * ci = (S * ci) * inv(sqrt S)` SUBST1_TAC THENL
   [SUBGOAL_THEN `sqrt S pow 2 = S` MP_TAC THENL [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < sqrt S` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_HSE_S5A_LOADED\n";;

(* The unscaled estimates for one geometry.                                    *)
let NS_PF_HSE_CORE = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 Cs cs
    (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab (x:real^3) L2.
     ns69_setup c g us /\ &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_pf_pulse_strong c g us Cs cs Bf Bl E /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c) /\ x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     &0 < cs /\ &4 * Cs <= cs * ns_bS (ns_lband lab) /\
     &0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\ abs(ns_lc0 c g lab) <= L2
     ==> ns_pf_hs_h c g th lab x =
         ns_pf_hse_K0 g * real_integral (real_interval[--(ns69g_r0 g),ns69g_r0 g]) (ns_pf_hse_w c g th lab x) /\
         &2 * min (&2 * ns69g_r0 g / &5) (sqrt(ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab))) *
         (&1 / &2 * c1 pow 2 * exp(--(&5 * Cs * us pow 2 / &2)))
         <= real_integral (real_interval[--(ns69g_r0 g),ns69g_r0 g]) (ns_pf_hse_w c g th lab x) /\
         real_integral (real_interval[--(ns69g_r0 g),ns69g_r0 g]) (ns_pf_hse_w c g th lab x)
         <= (&1 / &2 * Cp pow 2) * pi /
            sqrt(&9 / &8 * cs * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) /
                 (&2 * ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab))) /\
         norm(ns_pf_cov_col c g th lab x - ns_pf_hs_h c g th lab x % ns_pf_hs_m c g us lab) <=
         ns_pf_hse_K0 g *
         (((&1 + L2) * us / ns69g_r0 g) *
          (&2 * (&1 / &2 * Cp pow 2) * pi /
           (&9 / &8 * cs * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) /
            (&2 * ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab)))) +
          (&2 * Cp + Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us)) / ns_bS (ns_lband lab) *
          real_integral (real_interval[--(ns69g_r0 g),ns69g_r0 g]) (ns_pf_hse_w c g th lab x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `lab:num#(int#int#int)#bool`;
                `x:real^3`] NS_PF_HSE_H_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> SUBST1_TAC th THEN ASSUME_TAC th)) THEN
  SUBGOAL_THEN
   `!t. abs t <= ns69g_r0 g
        ==> &0 <= ns_pf_hse_w c g th lab x t /\
            ns_pf_hse_w c g th lab x t <=
            (&1 / &2 * Cp pow 2) *
            exp(--((&9 / &8 * cs * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) /
                    (&2 * ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab))) * t pow 2)) /\
            (abs t <= &2 * ns69g_r0 g / &5 /\
             t pow 2 <= ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab)
             ==> &1 / &2 * c1 pow 2 * exp(--(&5 * Cs * us pow 2 / &2)) <= ns_pf_hse_w c g th lab x t)`
  (LABEL_TAC "pt") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_HSE_W_PT THEN
    MAP_EVERY EXISTS_TAC [`Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`; `L2:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `am = &9 / &8 * cs * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) /
                   (&2 * ns69g_r0 g * ns_cband (ns69_h c) (ns_lband lab))` THEN
  SUBGOAL_THEN `&0 < am` ASSUME_TAC THENL
   [EXPAND_TAC "am" THEN
    SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT((MATCH_MP_TAC REAL_LT_MUL ORELSE MATCH_MP_TAC REAL_LT_DIV ORELSE
            MATCH_MP_TAC SQRT_POS_LT ORELSE MATCH_MP_TAC REAL_POW_LT) THEN TRY CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = ns_pf_hse_w c g th lab x` THEN ABBREV_TAC `r = ns69g_r0 g` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_HSE_INT_LOWER THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MIN_LE] THEN DISJ1_TAC THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN USE_THEN "pt" (MP_TAC o SPEC `t:real`) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_LE_MIN] THEN STRIP_TAC THEN
      USE_THEN "pt" (MP_TAC o SPEC `t:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `t pow 2 = abs t pow 2` SUBST1_TAC THENL [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
      SUBGOAL_THEN `r * ns_cband (ns69_h c) (ns_lband lab) = sqrt(r * ns_cband (ns69_h c) (ns_lband lab)) pow 2`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]]];
    MATCH_MP_TAC NS_PF_HSE_INT_UPPER THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      USE_THEN "pt" (MP_TAC o SPEC `t:real`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`; `Cs:real`; `cs:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                `lab:num#(int#int#int)#bool`; `x:real^3`; `L2:real`;
                `(&1 + L2) * us / r`;
                `(&2 * Cp + Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us)) / ns_bS (ns_lband lab)`]
    NS_PF_HSE_VEC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_HSE_K0_POS) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `A1 = (&1 + L2) * us / r` THEN
  ABBREV_TAC `A2 = (&2 * Cp + Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us)) / ns_bS (ns_lband lab)` THEN
  SUBGOAL_THEN `(\t. w t * abs t) real_continuous_on real_interval[--r,r]` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\x:real. x`; `real_interval[--r,r]`] REAL_CONTINUOUS_ON_ABS) THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. w t * (A1 * abs t + A2)) = (\t. A1 * (w t * abs t) + A2 * w t)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL; REAL_INTEGRABLE_CONTINUOUS] THEN
  MATCH_MP_TAC(REAL_ARITH `a * x <= a * y ==> a * x + b <= a * y + b`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [EXPAND_TAC "A1" THEN NS_PF_HSE_POS_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_HSE_INT_TERR THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `t:real`) THEN ASM_SIMP_TAC[]]);;

print_string "NS_PF_HSE_S5B_LOADED\n";;

let NS_PF_HSE_K0_WITH_N0 = prove
 (`!(g:ns69geo) n1. ns_pf_hse_K0 (ns69g_with_n0 g n1) = ns_pf_hse_K0 g`,
  REWRITE_TAC[ns_pf_hse_K0; NS_PF_LABELS_WITH_N0]);;

(* The three scaled estimates, as pure real inequalities.                     *)
let NS_PF_HSE_FIN_LOW = prove
 (`!S ci r Tg K0 Iw c1 e h0.
     &1 <= S /\ &0 < ci /\ &0 < r /\ &0 < Tg /\ inv(Tg * S) < ci /\ &0 < K0 /\ &0 <= e /\
     &2 * min (&2 * r / &5) (sqrt(r * ci)) * (&1 / &2 * c1 pow 2 * e) <= Iw /\
     K0 * c1 pow 2 * e * min (&2 * r / &5) (sqrt(r / Tg)) = h0
     ==> &0 <= Iw /\ h0 <= sqrt S * (K0 * Iw)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`S:real`; `ci:real`; `r:real`; `Tg:real`] NS_PF_HSE_SC_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m0 = min (&2 * r / &5) (sqrt(r / Tg))` THEN
  ABBREV_TAC `m1 = min (&2 * r / &5) (sqrt(r * ci))` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= m1` ASSUME_TAC THENL
   [EXPAND_TAC "m1" THEN REWRITE_TAC[REAL_LE_MIN] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * m1 * (&1 / &2 * c1 pow 2 * e)` ASSUME_TAC THENL
   [NS_PF_HSE_POS_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K0 * c1 pow 2 * e /\ &0 <= sqrt S * K0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`K0 * c1 pow 2 * e`; `m0:real`; `sqrt S * m1`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`sqrt S * K0`; `&2 * m1 * (&1 / &2 * c1 pow 2 * e)`; `Iw:real`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "h0" THEN REAL_ARITH_TAC);;

let NS_PF_HSE_FIN_UP = prove
 (`!S ci r k K0 Iw X.
     &0 < S /\ &0 < ci /\ S * ci <= &1 /\ &0 < r /\ &0 < k /\ &0 <= X /\ &0 < K0 /\
     Iw <= X * pi / sqrt(k / (&2 * r * ci))
     ==> sqrt S * (K0 * Iw) <= K0 * X * pi * sqrt(&2 * r / k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`S:real`; `ci:real`; `r:real`; `k:real`; `X:real`] NS_PF_HSE_SC_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt S` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`sqrt S`; `Iw:real`; `X * pi / sqrt(k / (&2 * r * ci))`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`K0:real`; `sqrt S * Iw`; `X * pi * sqrt(&2 * r / k)`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_PF_HSE_FIN_ERR = prove
 (`!S ci r k K0 Iw Cp A1 A2 h0 nrm.
     &1 <= S /\ &0 < ci /\ S * ci <= &1 /\ &0 < r /\ &0 < k /\ &0 < K0 /\ &0 <= Iw /\ &0 <= A1 /\
     &0 < h0 /\ h0 <= sqrt S * (K0 * Iw) /\
     nrm <= K0 * (A1 * (&2 * (&1 / &2 * Cp pow 2) * pi / (k / (&2 * r * ci))) + A2 / S * Iw)
     ==> sqrt S * nrm <= (K0 * A1 * Cp pow 2 * pi * (&2 * r / k) / h0 + abs A2) * (K0 * Iw)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`S:real`; `ci:real`] NS_PF_HSE_SC_CI) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `&1 <= sqrt S /\ sqrt S pow 2 = S` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`&1`; `S:real`] SQRT_MONO_LE) THEN ASM_REWRITE_TAC[SQRT_1];
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC PI_POS THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= K0 * A1 * Cp pow 2 * pi * (&2 * r / k)` ASSUME_TAC THENL
   [NS_PF_HSE_POS_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(K0 * A1 * Cp pow 2 * pi * (&2 * r / k) / h0 + abs A2) * (K0 * Iw) =
                (K0 * A1 * Cp pow 2 * pi * (&2 * r / k)) * inv h0 * (K0 * Iw) + abs A2 * (K0 * Iw)`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nrm <= (K0 * A1 * Cp pow 2 * pi * (&2 * r / k)) * ci + A2 * inv S * (K0 * Iw)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `K0 * (A1 * (&2 * (&1 / &2 * Cp pow 2) * pi / (k / (&2 * r * ci))) + A2 / S * Iw)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < k`; `&0 < r`; `&0 < ci`; `&1 <= S`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `P = K0 * A1 * Cp pow 2 * pi * (&2 * r / k)` THEN
  ABBREV_TAC `y = K0 * Iw` THEN ABBREV_TAC `s = sqrt S` THEN
  SUBGOAL_THEN `&0 < s /\ &0 <= y` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; EXPAND_TAC "y" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `s * inv S = inv s` ASSUME_TAC THENL
   [UNDISCH_TAC `s pow 2 = S` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv s <= inv h0 * y` ASSUME_TAC THENL
   [SUBGOAL_THEN `inv s = inv h0 * inv s * h0` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < h0`; `&0 < s`] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `y = inv s * (s * y)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `A2 * inv s <= abs A2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= inv s /\ inv s <= &1` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `abs A2 * inv s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `s * (P * ci + A2 * inv S * y)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s * (P * ci + A2 * inv S * y) = P * (s * ci) + (A2 * (s * inv S)) * y`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `s * inv S = inv s`] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `P * inv s` THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_HSE_S5C_LOADED\n";;

(* NS_PF_HS_COL_EST: the column estimates (7.28) with uniform constants.       *)
let NS_PF_HS_COL_EST = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 Cs cs.
     ns69_setup c g us /\ &0 < c1 /\ &0 < cs
     ==> ?C h0 N. &0 < h0 /\
          !n1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
              (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
              (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
              (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab (x:real^3).
            N <= n1 /\ ns69_setup c (ns69g_with_n0 g n1) us /\
            ns_pf_cov_hpulse c (ns69g_with_n0 g n1) us Cp c1 th /\
            ns_pf_pulse_strong c (ns69g_with_n0 g n1) us Cs cs Bf Bl E /\
            lab IN ns_labels c (ns69g_with_n0 g n1) /\ x IN ns_cdom (ns69_h c) /\
            ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c /\
            x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)
            ==> h0 <= sqrt(ns_bS (ns_lband lab)) * ns_pf_hs_h c (ns69g_with_n0 g n1) th lab x /\
                sqrt(ns_bS (ns_lband lab)) * ns_pf_hs_h c (ns69g_with_n0 g n1) th lab x <= C /\
                sqrt(ns_bS (ns_lband lab)) *
                norm(ns_pf_cov_col c (ns69g_with_n0 g n1) th lab x -
                     ns_pf_hs_h c (ns69g_with_n0 g n1) th lab x % ns_pf_hs_m c (ns69g_with_n0 g n1) us lab)
                <= C * ns_pf_hs_h c (ns69g_with_n0 g n1) th lab x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPEC `c:ns69ctx` NS_PF_PHASE_LABEL_LAM_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `Nl:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lam")))))) THEN
  MP_TAC(SPEC `&4 * Cs / cs` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_HSE_K0_POS o
    check (fun th -> can (find_term (fun t -> t = `ns69_setup`)) (concl th))) THEN
  ABBREV_TAC `r = ns69g_r0 g` THEN ABBREV_TAC `K0 = ns_pf_hse_K0 g` THEN
  ABBREV_TAC `k1m = &9 / &8 * cs * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2))` THEN
  ABBREV_TAC `h0 = K0 * c1 pow 2 * exp(--(&5 * Cs * us pow 2 / &2)) * min (&2 * r / &5) (sqrt(r / ns_Tg))` THEN
  ABBREV_TAC `A1 = (&1 + L2) * us / r` THEN
  ABBREV_TAC `A2 = &2 * Cp + Cs / cs * (&4 + &30 * us + &12 * L2 + &18 * L2 * us)` THEN
  ABBREV_TAC `Cu = K0 * (&1 / &2 * Cp pow 2) * pi * sqrt(&2 * r / k1m)` THEN
  ABBREV_TAC `Ce = K0 * A1 * Cp pow 2 * pi * (&2 * r / k1m) / h0 + abs A2` THEN
  SUBGOAL_THEN `&0 < h0` ASSUME_TAC THENL
   [EXPAND_TAC "h0" THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LT; REAL_EXP_POS_LT; REAL_LT_MIN] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_DIV THEN
    MP_TAC NS_PF_LABELS_TG THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`abs Cu + abs Ce`; `h0:real`; `MAX 8 (MAX Nl N2)`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_setup c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `ns69g_r0 (ns69g_with_n0 g n1) = r /\ ns_pf_hse_K0 (ns69g_with_n0 g n1) = K0`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_LABELS_WITH_N0; NS_PF_HSE_K0_WITH_N0]; ALL_TAC] THEN
  SUBGOAL_THEN `n1 <= ns_lband lab` ASSUME_TAC THENL
   [MP_TAC(ASSUME `lab IN ns_labels c (ns69g_with_n0 g n1)`) THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM; NS_PF_LABELS_WITH_N0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns69g_x0 (ns69g_with_n0 g n1) lab IN ns_active c` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ns_geo_base c (ns69g_with_n0 g n1)`) THEN REWRITE_TAC[ns_geo_base] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
               CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 (ns69g_with_n0 g n1) lab)) /\
                abs(ns_lc0 c (ns69g_with_n0 g n1) lab) <= L2` STRIP_ASSUME_TAC THENL
   [USE_THEN "lam" (MP_TAC o SPECL [`ns69g_with_n0 g n1`; `lab:num#(int#int#int)#bool`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`(Nl:num) <= n1`; `n1 <= ns_lband lab`] THEN ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS (ns_lband lab) /\ &4 * Cs <= cs * ns_bS (ns_lband lab)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&8 <= &(ns_lband lab) /\ &N2 <= &(ns_lband lab)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN
      MAP_EVERY UNDISCH_TAC [`8 <= n1`; `(N2:num) <= n1`; `n1 <= ns_lband lab`] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&(ns_lband lab) <= ns_bS (ns_lband lab)` ASSUME_TAC THENL
     [REWRITE_TAC[ns_bS; REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * Cs = cs * (&4 * Cs / cs)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < cs` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_COV_CBAND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MAP_EVERY UNDISCH_TAC [`8 <= n1`; `n1 <= ns_lband lab`] THEN ARITH_TAC];
    STRIP_TAC] THEN
  MP_TAC NS_PF_LABELS_TG THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_with_n0 g n1`; `us:real`; `Cp:real`; `c1:real`; `Cs:real`; `cs:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                `lab:num#(int#int#int)#bool`; `x:real^3`; `L2:real`] NS_PF_HSE_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `S = ns_bS (ns_lband lab)` THEN
  ABBREV_TAC `ci = ns_cband (ns69_h c) (ns_lband lab)` THEN
  SUBGOAL_THEN `&9 / &8 * cs * us pow 2 / ((&1 + us pow 2) * sqrt(&1 + us pow 2)) / (&2 * r * ci) =
                k1m / (&2 * r * ci)` ASSUME_TAC THENL
   [EXPAND_TAC "k1m" THEN REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Iw = real_integral (real_interval[--r,r]) (ns_pf_hse_w c (ns69g_with_n0 g n1) th lab x)` THEN
  ABBREV_TAC `nrm = norm(ns_pf_cov_col c (ns69g_with_n0 g n1) th lab x -
                         ns_pf_hs_h c (ns69g_with_n0 g n1) th lab x % ns_pf_hs_m c (ns69g_with_n0 g n1) us lab)` THEN
  UNDISCH_TAC `ns_pf_hs_h c (ns69g_with_n0 g n1) th lab x = K0 * Iw` THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 < k1m` ASSUME_TAC THENL
   [EXPAND_TAC "k1m" THEN
    SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT((MATCH_MP_TAC REAL_LT_MUL ORELSE MATCH_MP_TAC REAL_LT_DIV ORELSE
            MATCH_MP_TAC SQRT_POS_LT ORELSE MATCH_MP_TAC REAL_POW_LT) THEN TRY CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A1` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN NS_PF_HSE_POS_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S * ci <= &1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `S * inv S` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x = &1 ==> x <= &1`) THEN MATCH_MP_TAC REAL_MUL_RINV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Iw /\ h0 <= sqrt S * (K0 * Iw)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_HSE_FIN_LOW THEN
    MAP_EVERY EXISTS_TAC [`ci:real`; `r:real`; `ns_Tg`; `c1:real`; `exp(--(&5 * Cs * us pow 2 / &2))`] THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt S * (K0 * Iw) <= Cu` ASSUME_TAC THENL
   [EXPAND_TAC "Cu" THEN MATCH_MP_TAC NS_PF_HSE_FIN_UP THEN EXISTS_TAC `ci:real` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `Cp:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`S:real`; `ci:real`; `r:real`; `k1m:real`; `K0:real`; `Iw:real`; `Cp:real`;
                `A1:real`; `A2:real`; `h0:real`; `nrm:real`] NS_PF_HSE_FIN_ERR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL [MATCH_MP_TAC(REAL_ARITH `x <= Cu ==> x <= abs Cu + abs Ce`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `Ce * (K0 * Iw)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_HSE_S5_LOADED\n";;

