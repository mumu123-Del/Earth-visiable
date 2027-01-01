(* ========================================================================= *)
(* Unit ns_pf_ucone: the u_star cone choice (7.1) of Section 7,              *)
(* NS_PF_COV_UCONE.                                                          *)
(*                                                                           *)
(* Route.  At a point x of a doubled box of a label, in the open shell, the  *)
(* cone clause of the leading profiles is used AT THE PROFILE POINT OF x     *)
(* ITSELF, where the unit stress direction is T0 / norm T0 exactly.  The     *)
(* frame data of the label, taken at the representative x0, are compared     *)
(* with the leading frame data at x through the base jets (O(eps^2)) and     *)
(* the Lipschitz bounds of the base coefficients along the segment from x0   *)
(* to x (O(mesh)), both from NS_PF_PHASE_W_POINT.  So no uniform continuity  *)
(* of the stress direction is needed (the profile strip is open in eta).     *)
(*                                                                           *)
(* Needs: ns_sec69_base, ns_pf_cov_defs, ns_pf_phase_l71.                    *)
(*                                                                           *)
(* Fragment f0: the frame algebra (no Section 6-9 data).                    *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_cov_defs.ml";;
needs "src/ns_pf_phase_l71.ml";;

prioritize_real();;

type_invention_error := true;;

(* Perturbation of a triple product.                                         *)
let NS_PF_UC_MUL3 = prove
 (`!x y z x0 y0 z0 B e.
     abs(x - x0) <= e /\ abs(y - y0) <= e /\ abs(z - z0) <= e /\
     abs x0 <= B /\ abs y0 <= B /\ abs z0 <= B /\ &0 <= e /\ e <= &1
     ==> abs(x * y * z - x0 * y0 * z0) <= &3 * (B + &1) pow 2 * e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x * y * z - x0 * y0 * z0 =
                (x - x0) * y * z + x0 * (y - y0) * z + x0 * y0 * (z - z0)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs y <= B + &1 /\ abs z <= B + &1 /\ &0 <= B` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs((x - x0) * y * z) <= e * (B + &1) * (B + &1) /\
                abs(x0 * (y - y0) * z) <= B * e * (B + &1) /\
                abs(x0 * y0 * (z - z0)) <= B * B * e` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[REAL_ABS_POS; REAL_LE_MUL] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= e * (&3 * B + &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs((x - x0) * y * z) + abs(x0 * (y - y0) * z) + abs(x0 * y0 * (z - z0))` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* The cone clause of the leading profiles with the denominators cleared.    *)
let NS_PF_UC_CONE_CLEAR = prove
 (`!a b n1 n2 k.
     &0 < a /\ k <= n1 + (--b / a) * n2 /\
     ((a + b pow 2 / a) - &2) * (n2 - (--b / a) * n1) pow 2 <=
     (&2 - k) * (n1 + (--b / a) * n2) pow 2
     ==> k * a <= a * n1 - b * n2 /\
         (a pow 2 + b pow 2 - &2 * a) * (a * n2 + b * n1) pow 2 <=
         (&2 - k) * a * (a * n1 - b * n2) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a * n1 - b * n2 = a * (n1 + (--b / a) * n2) /\
                a * n2 + b * n1 = a * (n2 - (--b / a) * n1) /\
                a pow 2 + b pow 2 - &2 * a = a * ((a + b pow 2 / a) - &2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `P = n1 + (--b / a) * n2` THEN ABBREV_TAC `Q = n2 - (--b / a) * n1` THEN
  ABBREV_TAC `V = (a + b pow 2 / a) - &2` THEN
  SUBGOAL_THEN `(a * V) * (a * Q) pow 2 = a pow 3 * (V * Q pow 2) /\
                (&2 - k) * a * (a * P) pow 2 = a pow 3 * ((&2 - k) * P pow 2)`
  (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]);;

(* The abstract perturbation step: a margin 6 (B + 1)^2 E of the ideal       *)
(* cone inequality survives perturbations of size E of its four factors.     *)
let NS_PF_UC_PHI = prove
 (`!P Q D Nn P0 Q0 D0 N0 B E k.
     abs(P - P0) <= E /\ abs(Q - Q0) <= E /\ abs(D - D0) <= E /\ abs(Nn - N0) <= E /\
     abs P0 <= B /\ abs Q0 <= B /\ abs D0 <= B /\ abs N0 <= B /\ &0 <= E /\ E <= &1 /\
     &0 < k /\ k < &2 /\
     &6 * (B + &1) pow 2 * E <= (&1 - k / &4) * P0 pow 2 * D0 - N0 * Q0 pow 2
     ==> Nn * Q pow 2 <= (&1 - k / &4) * P pow 2 * D`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:real`; `P:real`; `D:real`; `P0:real`; `P0:real`; `D0:real`; `B:real`; `E:real`]
         NS_PF_UC_MUL3) THEN
  MP_TAC(SPECL [`Nn:real`; `Q:real`; `Q:real`; `N0:real`; `Q0:real`; `Q0:real`; `B:real`; `E:real`]
         NS_PF_UC_MUL3) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= &3 * (B + &1) pow 2 * E` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - k / &4) * (P0 * P0 * D0 - P * P * D) <=
                (&1 - k / &4) * (&3 * (B + &1) pow 2 * E)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - k / &4) * (&3 * (B + &1) pow 2 * E) <= &3 * (B + &1) pow 2 * E`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_2] THEN RULE_ASSUM_TAC(REWRITE_RULE[REAL_POW_2]) THEN
  ASM_REAL_ARITH_TAC);;

(* The frame algebra near the leading frame data (1, -a, b), normalized:     *)
(* the stress direction n stays in the strict cone of the perturbed frame    *)
(* (f, y1, y2), with the margin 1 - k/4 instead of 1 - k/2.                  *)
let NS_PF_UC_CORE1 = prove
 (`!m M k. &0 < m /\ m <= M /\ &0 < k /\ k < &2
     ==> ?d. &0 < d /\
             !a b n1 n2 f y1 y2.
               m <= a /\ a <= M /\ abs b <= M /\ m * a <= a pow 2 + b pow 2 - &2 * a /\
               n1 pow 2 + n2 pow 2 = &1 /\ k * a <= a * n1 - b * n2 /\
               (a pow 2 + b pow 2 - &2 * a) * (a * n2 + b * n1) pow 2 <=
               (&2 - k) * a * (a * n1 - b * n2) pow 2 /\
               abs(f - &1) <= d /\ abs(y1 + a) <= d /\ abs(y2 - b) <= d
               ==> n1 * y1 + n2 * y2 < &0 /\ &0 < --(f * y1) /\
                   &0 < y1 pow 2 + y2 pow 2 + &2 * f * y1 /\
                   (y1 pow 2 + y2 pow 2 + &2 * f * y1) * (n2 * y1 - n1 * y2) pow 2 <=
                   (&1 - k / &4) * (n1 * y1 + n2 * y2) pow 2 * --(&2 * f * y1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = &2 * (M + &1) pow 2` THEN
  SUBGOAL_THEN `&0 < m pow 2 /\ &0 < k pow 3 * m pow 3 /\ &0 < (B + &1) pow 2 /\ &0 < M /\
                &2 * M pow 2 + &2 * M <= B /\ &2 * M <= B`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= M * M` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_SQUARE]; ALL_TAC] THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[REAL_POW_2] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_MUL THEN
      SUBGOAL_THEN `&0 <= (M + &1) * (M + &1)` MP_TAC THENL
       [REWRITE_TAC[REAL_LE_SQUARE]; REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `E0 = min (&1) (min ((k * m) / &4) (min (m / &2)
                     (min (m pow 2 / &2) ((k pow 3 * m pow 3) / (&12 * (B + &1) pow 2)))))` THEN
  SUBGOAL_THEN `&0 < E0 /\ E0 <= &1 /\ E0 <= (k * m) / &4 /\ E0 <= m / &2 /\ E0 <= m pow 2 / &2 /\
                E0 <= (k pow 3 * m pow 3) / (&12 * (B + &1) pow 2)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < (k * m) / &4 /\ &0 < m / &2 /\ &0 < m pow 2 / &2 /\
                  &0 < (k pow 3 * m pow 3) / (&12 * (B + &1) pow 2)` MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
      ASM_REAL_ARITH_TAC;
      EXPAND_TAC "E0" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `d = E0 / (&6 * M + &6)` THEN
  SUBGOAL_THEN `&0 < d /\ (&6 * M + &6) * d = E0 /\ &0 <= M * d /\ d <= &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < d /\ (&6 * M + &6) * d = E0` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= M * d` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs n1 <= &1 /\ abs n2 <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ABS_SQUARE_LE_1] THEN
    MP_TAC(SPEC `n1:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `n2:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs y1 <= M + &1 /\ abs(y1 - a) <= &2 * M + &1 /\ abs(y2 + b) <= &2 * M + &1`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* errors of the four quantities *)
  SUBGOAL_THEN
   `abs((n1 * y1 + n2 * y2) - (n1 * --a + n2 * b)) <= E0 /\
    abs((n2 * y1 - n1 * y2) - (n2 * --a - n1 * b)) <= E0 /\
    abs(--(&2 * f * y1) - &2 * a) <= E0 /\
    abs((y1 pow 2 + y2 pow 2 + &2 * f * y1) - (a pow 2 + b pow 2 - &2 * a)) <= E0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(n1 * y1 + n2 * y2) - (n1 * --a + n2 * b) = n1 * (y1 + a) + n2 * (y2 - b) /\
      (n2 * y1 - n1 * y2) - (n2 * --a - n1 * b) = n2 * (y1 + a) - n1 * (y2 - b) /\
      --(&2 * f * y1) - &2 * a = --(&2) * ((f - &1) * y1 + (y1 + a)) /\
      (y1 pow 2 + y2 pow 2 + &2 * f * y1) - (a pow 2 + b pow 2 - &2 * a) =
      (y1 + a) * (y1 - a) + (y2 - b) * (y2 + b) + &2 * ((f - &1) * y1 + (y1 + a))`
    (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`n1:real`; `y1 + a`; `&1`; `d:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`n2:real`; `y2 - b`; `&1`; `d:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`n2:real`; `y1 + a`; `&1`; `d:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`n1:real`; `y2 - b`; `&1`; `d:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`f - &1`; `y1:real`; `d:real`; `M + &1`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`y1 + a`; `y1 - a`; `d:real`; `&2 * M + &1`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`y2 - b`; `y2 + b`; `d:real`; `&2 * M + &1`] NS_PF_PHASE_ABS_MUL_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* bounds of the ideal quantities *)
  SUBGOAL_THEN `a pow 2 <= M pow 2 /\ b pow 2 <= M pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(n1 * --a + n2 * b) <= B /\ abs(n2 * --a - n1 * b) <= B /\ abs(&2 * a) <= B /\
    abs(a pow 2 + b pow 2 - &2 * a) <= B`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n1:real`; `--a`; `&1`; `M:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`n2:real`; `b:real`; `&1`; `M:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`n2:real`; `--a`; `&1`; `M:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`n1:real`; `b:real`; `&1`; `M:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    ASM_REWRITE_TAC[REAL_ABS_NEG] THEN
    SUBGOAL_THEN `abs a <= M` (fun th -> REWRITE_TAC[th]) THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= a pow 2 /\ &0 <= b pow 2` MP_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the margin of the ideal frame *)
  SUBGOAL_THEN `&6 * (B + &1) pow 2 * E0 <=
                (&1 - k / &4) * (n1 * --a + n2 * b) pow 2 * (&2 * a) -
                (a pow 2 + b pow 2 - &2 * a) * (n2 * --a - n1 * b) pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(n1 * --a + n2 * b) pow 2 = (a * n1 - b * n2) pow 2 /\
                  (n2 * --a - n1 * b) pow 2 = (a * n2 + b * n1) pow 2`
    (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `Pc = a * n1 - b * n2` THEN
    SUBGOAL_THEN `k * m <= Pc` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `k * a` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(k * m) pow 2 <= Pc pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `m * (k * m) pow 2 <= a * Pc pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `(k / &2) * (m * (k * m) pow 2) <= (k / &2) * (a * Pc pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&6 * (B + &1) pow 2 * E0 <= (k / &2) * (m * (k * m) pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&6 * (B + &1) pow 2 * (k pow 3 * m pow 3) / (&12 * (B + &1) pow 2)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        UNDISCH_TAC `&0 < (B + &1) pow 2` THEN CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the key inequality from the abstract perturbation step *)
  MP_TAC(SPECL [`n1 * y1 + n2 * y2`; `n2 * y1 - n1 * y2`; `--(&2 * f * y1)`;
                `y1 pow 2 + y2 pow 2 + &2 * f * y1`;
                `n1 * --a + n2 * b`; `n2 * --a - n1 * b`; `&2 * a`;
                `a pow 2 + b pow 2 - &2 * a`; `B:real`; `E0:real`; `k:real`] NS_PF_UC_PHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `k * m <= k * a /\ m * m <= m * a` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_2] THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_POW_2]) THEN
  ASM_REAL_ARITH_TAC);;

(* Homogeneity: the conclusions of the normalized core scale with phi > 0.   *)
let NS_PF_UC_SCALE = prove
 (`!phi n1 n2 f y1 y2 k.
     &0 < phi /\
     n1 * y1 + n2 * y2 < &0 /\ &0 < --(f * y1) /\ &0 < y1 pow 2 + y2 pow 2 + &2 * f * y1 /\
     (y1 pow 2 + y2 pow 2 + &2 * f * y1) * (n2 * y1 - n1 * y2) pow 2 <=
     (&1 - k / &4) * (n1 * y1 + n2 * y2) pow 2 * --(&2 * f * y1)
     ==> n1 * (phi * y1) + n2 * (phi * y2) < &0 /\ &0 < --((phi * f) * (phi * y1)) /\
         &0 < (phi * y1) pow 2 + (phi * y2) pow 2 + &2 * (phi * f) * (phi * y1) /\
         ((phi * y1) pow 2 + (phi * y2) pow 2 + &2 * (phi * f) * (phi * y1)) *
         (n2 * (phi * y1) - n1 * (phi * y2)) pow 2 <=
         (&1 - k / &4) * (n1 * (phi * y1) + n2 * (phi * y2)) pow 2 *
         --(&2 * (phi * f) * (phi * y1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `n1 * (phi * y1) + n2 * (phi * y2) = phi * (n1 * y1 + n2 * y2) /\
    --((phi * f) * (phi * y1)) = phi pow 2 * --(f * y1) /\
    (phi * y1) pow 2 + (phi * y2) pow 2 + &2 * (phi * f) * (phi * y1) =
    phi pow 2 * (y1 pow 2 + y2 pow 2 + &2 * f * y1) /\
    ((phi * y1) pow 2 + (phi * y2) pow 2 + &2 * (phi * f) * (phi * y1)) *
    (n2 * (phi * y1) - n1 * (phi * y2)) pow 2 =
    phi pow 4 * ((y1 pow 2 + y2 pow 2 + &2 * f * y1) * (n2 * y1 - n1 * y2) pow 2) /\
    (&1 - k / &4) * (n1 * (phi * y1) + n2 * (phi * y2)) pow 2 *
    --(&2 * (phi * f) * (phi * y1)) =
    phi pow 4 * ((&1 - k / &4) * (n1 * y1 + n2 * y2) pow 2 * --(&2 * f * y1))`
  (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < phi pow 2 /\ &0 < phi pow 4` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `phi * x < &0 <=> &0 < phi * --x`] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* Relative errors of size d phi become absolute errors d after division.     *)
let NS_PF_UC_DIV3 = prove
 (`!F0 g1 g2 phi a b d.
     &0 < phi /\ abs(F0 - phi) <= d * phi /\ abs(g1 + phi * a) <= d * phi /\
     abs(g2 - phi * b) <= d * phi
     ==> abs(F0 / phi - &1) <= d /\ abs(g1 / phi + a) <= d /\ abs(g2 / phi - b) <= d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `F0 / phi - &1 = (F0 - phi) / phi /\ g1 / phi + a = (g1 + phi * a) / phi /\
                g2 / phi - b = (g2 - phi * b) / phi`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < phi` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < phi ==> abs phi = phi`; REAL_LE_LDIV_EQ]);;

(* The frame algebra near phi (1, -a, b), phi > 0.                           *)
let NS_PF_UC_CORE = prove
 (`!m M k. &0 < m /\ m <= M /\ &0 < k /\ k < &2
     ==> ?d. &0 < d /\
             !a b n1 n2 phi F0 g1 g2.
               m <= a /\ a <= M /\ abs b <= M /\ m * a <= a pow 2 + b pow 2 - &2 * a /\
               n1 pow 2 + n2 pow 2 = &1 /\ k * a <= a * n1 - b * n2 /\
               (a pow 2 + b pow 2 - &2 * a) * (a * n2 + b * n1) pow 2 <=
               (&2 - k) * a * (a * n1 - b * n2) pow 2 /\
               &0 < phi /\ abs(F0 - phi) <= d * phi /\ abs(g1 + phi * a) <= d * phi /\
               abs(g2 - phi * b) <= d * phi
               ==> n1 * g1 + n2 * g2 < &0 /\ &0 < --(F0 * g1) /\
                   &0 < g1 pow 2 + g2 pow 2 + &2 * F0 * g1 /\
                   (g1 pow 2 + g2 pow 2 + &2 * F0 * g1) * (n2 * g1 - n1 * g2) pow 2 <=
                   (&1 - k / &4) * (n1 * g1 + n2 * g2) pow 2 * --(&2 * F0 * g1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "C")) o
              MATCH_MP NS_PF_UC_CORE1) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`phi:real`; `n1:real`; `n2:real`; `F0 / phi`; `g1 / phi`; `g2 / phi`; `k:real`]
         NS_PF_UC_SCALE) THEN
  SUBGOAL_THEN `phi * F0 / phi = F0 /\ phi * g1 / phi = g1 /\ phi * g2 / phi = g2`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REMOVE_THEN "C" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `b:real`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_UC_DIV3 THEN ASM_REWRITE_TAC[]);;

(* The choice u0 = 8 / k + 1 turns the margin 1 - k/4 into e0 = k / 16.      *)
let NS_PF_UC_FINAL_ARITH = prove
 (`!Nn Q P D k us.
     &0 < D /\ &0 < k /\ k < &2 /\ &8 / k + &1 <= us /\
     Nn * Q pow 2 <= (&1 - k / &4) * P pow 2 * D
     ==> Nn * Q pow 2 * (&1 + us pow 2) <= (&1 - k / &16) pow 2 * us pow 2 * P pow 2 * D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &8 / k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `us <= us pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&8 <= k * us pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `k * (&8 / k + &1)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `k * (&8 / k + &1) = &8 + k` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < k` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= k pow 2 * us pow 2 /\ &0 <= P pow 2 * D /\ &0 <= &1 + us pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE];
      MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - k / &4) * (&1 + us pow 2) <= (&1 - k / &16) pow 2 * us pow 2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `((&1 - k / &4) * (&1 + us pow 2)) * (P pow 2 * D)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `((&1 - k / &4) * (&1 + us pow 2)) * (P pow 2 * D) =
                  ((&1 - k / &4) * P pow 2 * D) * (&1 + us pow 2)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC];
    SUBGOAL_THEN `(&1 - k / &16) pow 2 * us pow 2 * P pow 2 * D =
                  ((&1 - k / &16) pow 2 * us pow 2) * (P pow 2 * D)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

(* From the cone of the frame (F0, g) to the inequalities of (7.1) for       *)
(* N = g / |g|, K = N-perp, c0 = lambda0 / (2 F0 N_1), with the margin       *)
(* e0 = k / 16 once us >= 8 / k + 1.                                         *)
let NS_PF_UC_TARGET_ALG = prove
 (`!s n1 n2 F0 g1 g2 G N1 N2 c0 k us.
     &0 < s /\ &0 < k /\ k < &2 /\ &8 / k + &1 <= us /\
     n1 * g1 + n2 * g2 < &0 /\ &0 < --(F0 * g1) /\ &0 < g1 pow 2 + g2 pow 2 + &2 * F0 * g1 /\
     (g1 pow 2 + g2 pow 2 + &2 * F0 * g1) * (n2 * g1 - n1 * g2) pow 2 <=
     (&1 - k / &4) * (n1 * g1 + n2 * g2) pow 2 * --(&2 * F0 * g1) /\
     G = sqrt(g1 pow 2 + g2 pow 2) /\ N1 = g1 / G /\ N2 = g2 / G /\
     c0 = sqrt(--(&2 * F0 * N1) * (&2 * F0 * N1 + G)) / (&2 * F0 * N1)
     ==> (s * n1) * N1 + (s * n2) * N2 < &0 /\
         abs(c0 * ((s * n1) * --N2 + (s * n2) * N1)) * sqrt(&1 + us pow 2) <=
         (&1 - k / &16) * us * abs((s * n1) * N1 + (s * n2) * N2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(g1 = &0) /\ ~(F0 = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `&0 < --(F0 * g1)` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < g1 pow 2 + g2 pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < g1 pow 2` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_POW_2; REAL_LT_SQUARE]; ALL_TAC] THEN
    MP_TAC(SPEC `g2:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < G /\ G pow 2 = g1 pow 2 + g2 pow 2` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `G = sqrt(g1 pow 2 + g2 pow 2)` THEN DISCH_THEN(K ALL_TAC) THEN
  UNDISCH_TAC `c0 = sqrt(--(&2 * F0 * N1) * (&2 * F0 * N1 + G)) / (&2 * F0 * N1)` THEN
  UNDISCH_TAC `N2 = g2 / G` THEN UNDISCH_TAC `N1 = g1 / G` THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `P = n1 * g1 + n2 * g2` THEN ABBREV_TAC `Q = n2 * g1 - n1 * g2` THEN
  ABBREV_TAC `Nn = g1 pow 2 + g2 pow 2 + &2 * F0 * g1` THEN ABBREV_TAC `D = --(&2 * F0 * g1)` THEN
  SUBGOAL_THEN `&0 < D` ASSUME_TAC THENL [EXPAND_TAC "D" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(s * n1) * g1 / G + (s * n2) * g2 / G = (s / G) * P /\
                (s * n1) * --(g2 / G) + (s * n2) * g1 / G = (s / G) * Q`
  (fun th -> REWRITE_TAC[th]) THENL
   [MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--(&2 * F0 * g1 / G) * (&2 * F0 * g1 / G + G) = (D * Nn) / G pow 2 /\
                &2 * F0 * g1 / G = --D / G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "Nn"] THEN
    UNDISCH_TAC `G pow 2 = g1 pow 2 + g2 pow 2` THEN UNDISCH_TAC `&0 < G` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(sqrt(--(&2 * F0 * g1 / G) * (&2 * F0 * g1 / G + G)) / (&2 * F0 * g1 / G)) pow 2 =
                Nn / D`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `sqrt(--(&2 * F0 * g1 / G) * (&2 * F0 * g1 / G + G)) pow 2 = (D * Nn) / G pow 2`
    ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `--(&2 * F0 * g1 / G) * (&2 * F0 * g1 / G + G) = (D * Nn) / G pow 2`] THEN
      MATCH_MP_TAC SQRT_POW_2 THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_DIV] THEN
    REWRITE_TAC[ASSUME `sqrt(--(&2 * F0 * g1 / G) * (&2 * F0 * g1 / G + G)) pow 2 =
                        (D * Nn) / G pow 2`] THEN
    REWRITE_TAC[ASSUME `&2 * F0 * g1 / G = --D / G`] THEN
    UNDISCH_TAC `&0 < D` THEN UNDISCH_TAC `&0 < G` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `c0 = sqrt(--(&2 * F0 * g1 / G) * (&2 * F0 * g1 / G + G)) / (&2 * F0 * g1 / G)` THEN
  ABBREV_TAC `t = s / G` THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `t * P < &0 <=> &0 < t * --P`] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt(&1 + us pow 2) /\ sqrt(&1 + us pow 2) pow 2 = &1 + us pow 2 /\
                &0 <= &1 - k / &16 /\ &0 <= us`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= &1 + us pow 2 /\ &0 < &8 / k` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LE; SQRT_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(c0 * t * Q) * sqrt(&1 + us pow 2) = abs(c0 * t * Q * sqrt(&1 + us pow 2)) /\
                (&1 - k / &16) * us * abs(t * P) = abs((&1 - k / &16) * us * t * P)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN
  MP_TAC(SPECL [`Nn:real`; `Q:real`; `P:real`; `D:real`; `k:real`; `us:real`]
         NS_PF_UC_FINAL_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["Nn"; "Q"; "P"; "D"] THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `(Nn / D) * Q pow 2 * (&1 + us pow 2) <= (&1 - k / &16) pow 2 * us pow 2 * P pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(Nn / D) * Q pow 2 * (&1 + us pow 2) = (Nn * Q pow 2 * (&1 + us pow 2)) / D`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c0 * t * Q * sqrt(&1 + us pow 2)) pow 2 =
                t pow 2 * ((Nn / D) * Q pow 2 * (&1 + us pow 2)) /\
                ((&1 - k / &16) * us * t * P) pow 2 =
                t pow 2 * ((&1 - k / &16) pow 2 * us pow 2 * P pow 2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [ABBREV_TAC `S = sqrt(&1 + us pow 2)` THEN
      SUBGOAL_THEN `(c0 * t * Q * S) pow 2 = c0 pow 2 * t pow 2 * Q pow 2 * S pow 2` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `c0 pow 2 = Nn / D`; ASSUME `S pow 2 = &1 + us pow 2`] THEN
      REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]);;

print_string "NS_PF_UCONE_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1 of ns_pf_ucone: the frame of a label in terms of its shear,  *)
(* the profile data at a shell point (cone clause at the point itself), and *)
(* the local approximation of the label frame data by the leading data.      *)
(* ========================================================================= *)

(* The inequalities of (7.1) at a point, from the cone of the frame data.    *)
let NS_PF_UC_FRAME = prove
 (`!(c:ns69ctx) (g:ns69geo) lab s t1 t2 F0 g1 g2 k us.
     ns_lF0 c g lab = F0 /\
     (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1 = g1 /\
     (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2 = g2 /\
     &0 < s /\ &0 < k /\ k < &2 /\ &8 / k + &1 <= us /\
     t1 * g1 + t2 * g2 < &0 /\ &0 < --(F0 * g1) /\ &0 < g1 pow 2 + g2 pow 2 + &2 * F0 * g1 /\
     (g1 pow 2 + g2 pow 2 + &2 * F0 * g1) * (t2 * g1 - t1 * g2) pow 2 <=
     (&1 - k / &4) * (t1 * g1 + t2 * g2) pow 2 * --(&2 * F0 * g1)
     ==> (s % vector[t1; t2]:real^2) dot ns_lN c g lab < &0 /\
         abs(ns_lc0 c g lab * ((s % vector[t1; t2]:real^2) dot ns_lK c g lab)) *
         sqrt(&1 + us pow 2) <=
         (&1 - k / &16) * us * abs((s % vector[t1; t2]:real^2) dot ns_lN c g lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[DOT_2; VECTOR_MUL_COMPONENT; VECTOR_2; ns_lc0; ns_llam0;
              NS_PF_PHASE_LN_COMPONENTS] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_UC_TARGET_ALG THEN
  MAP_EVERY EXISTS_TAC [`F0:real`; `g1:real`; `g2:real`; `sqrt(g1 pow 2 + g2 pow 2)`] THEN
  ASM_REWRITE_TAC[]);;

(* The facts of the leading profiles used here: the unit stress direction   *)
(* nmap on the open shell (and the nonvanishing of T0 there), and the cone    *)
(* clause of Theorem 4.6 (iii) with its margin kappa, let-expanded.          *)
let NS_PF_UC_LEAD_CONE = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?(nmap:real^2->real^2) kappa.
           &0 < kappa /\ kappa < &2 /\
           (!X eta. ns69_Xa c < X /\ X < ns69_Xb c /\ abs eta < &1
                    ==> nmap(vector[X; eta]) =
                        inv(sqrt(ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) X eta pow 2 +
                                 ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) X eta pow 2)) %
                        vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) X eta;
                               ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) X eta] /\
                        ~(ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) X eta = &0 /\
                          ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) X eta = &0)) /\
           (!X eta. ns69_Xa c <= X /\ X <= ns69_Xb c /\ abs eta < &1
                    ==> kappa <= nmap(vector[X; eta])$1 +
                                 (--(ns_profbs (ns69_Fp c) (ns69_U c) X eta) /
                                  ns_profa (ns69_Fp c) X eta) * nmap(vector[X; eta])$2 /\
                        ((ns_profa (ns69_Fp c) X eta +
                          ns_profbs (ns69_Fp c) (ns69_U c) X eta pow 2 / ns_profa (ns69_Fp c) X eta) -
                         &2) *
                        (nmap(vector[X; eta])$2 -
                         (--(ns_profbs (ns69_Fp c) (ns69_U c) X eta) /
                          ns_profa (ns69_Fp c) X eta) * nmap(vector[X; eta])$1) pow 2 <=
                        (&2 - kappa) *
                        (nmap(vector[X; eta])$1 +
                         (--(ns_profbs (ns69_Fp c) (ns69_U c) X eta) /
                          ns_profa (ns69_Fp c) X eta) * nmap(vector[X; eta])$2) pow 2)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`nmap:real^2->real^2`; `kappa:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        free_in `nmap:real^2->real^2` (concl th) &&
        not (free_in `kappa:real` (concl th)) &&
        can (find_term (fun t -> t = `ns69_Xa c < X`)) (concl th)));
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        not (free_in `nmap:real^2->real^2` (concl th)) &&
        can (find_term (fun t -> t = `ns69_Xa c < X`)) (concl th) &&
        can (find_term (fun t -> is_neg t)) (concl th)))] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
      free_in `kappa:real` (concl th) && free_in `nmap:real^2->real^2` (concl th) &&
      is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC[]]);;

(* q^(-A-1/2) = q^(-1-h) >= 1/16 for 0 < q < 4.                              *)
let NS_PF_UC_RPOW_LOW = prove
 (`!h q. &0 < h /\ h < &1 /\ &0 < q /\ q < &4
         ==> &1 / &16 <= q rpow (--ns_aexp h - &1 / &2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--ns_aexp h - &1 / &2 = --(&1 + h)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_aexp] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `&0 < q rpow (&1 + h) /\ q rpow (&1 + h) <= &16` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 rpow (&1 + h)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 rpow &2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[RPOW_POW] THEN CONV_TAC REAL_RAT_REDUCE_CONV]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&1 / &16 = inv(&16)`] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]);;

(* Profile data at a point of the open shell: T0star is a positive multiple  *)
(* of the unit stress direction nmap, which satisfies the cone clause with  *)
(* the profile functions a, b at the same point; lower bound of the leading *)
(* angular velocity LF.                                                       *)
let NS_PF_UC_PROFILE = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?m M k. &0 < m /\ m <= M /\ &0 < k /\ k < &2 /\
           !x. x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\
               ns_Xc (ns69_h c) x < ns69_Xb c
               ==> ?s t1 t2 a b.
                     &0 < s /\ ns_T0star c x = s % vector[t1; t2] /\ t1 pow 2 + t2 pow 2 = &1 /\
                     ns_profa (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x) = a /\
                     ns_profbs (ns69_Fp c) (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x) = b /\
                     ~(ns_pv (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x) = &0) /\
                     m <= ns_pf_phase_LF c x /\
                     m <= a /\ a <= M /\ abs b <= M /\ m * a <= a pow 2 + b pow 2 - &2 * a /\
                     k * a <= a * t1 - b * t2 /\
                     (a pow 2 + b pow 2 - &2 * a) * (a * t2 + b * t1) pow 2 <=
                     (&2 - k) * a * (a * t1 - b * t2) pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m0:real` (X_CHOOSE_THEN `M0:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "PB")))) o MATCH_MP NS_PF_PHASE_PROFILE_BOUNDS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `nmap:real^2->real^2` (X_CHOOSE_THEN `kappa:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "NM") (LABEL_TAC "CN"))))) o MATCH_MP NS_PF_UC_LEAD_CONE) THEN
  MAP_EVERY EXISTS_TAC [`m0 / &16`; `M0:real`; `kappa:real`] THEN
  REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(ns_ceta (ns69_h c) x) < &1 /\ inv(&4) < ns_qs (ns69_h c) x /\
                ns_qs (ns69_h c) x < &4` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PHASE_CETA_LT1 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_T0star; ns_pf_phase_LF] THEN
  ABBREV_TAC `X0 = ns_Xc (ns69_h c) x` THEN ABBREV_TAC `et = ns_ceta (ns69_h c) x` THEN
  REMOVE_THEN "PB" (MP_TAC o SPECL [`X0:real`; `et:real`]) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  REMOVE_THEN "NM" (MP_TAC o SPECL [`X0:real`; `et:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "NMX") ASSUME_TAC) THEN
  REMOVE_THEN "CN" (MP_TAC o SPECL [`X0:real`; `et:real`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; STRIP_TAC] THEN
  ABBREV_TAC `T1 = ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) X0 et` THEN
  ABBREV_TAC `T2 = ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) X0 et` THEN
  ABBREV_TAC `A1 = ns_profa (ns69_Fp c) X0 et` THEN
  ABBREV_TAC `B1 = ns_profbs (ns69_Fp c) (ns69_U c) X0 et` THEN
  ABBREV_TAC `r = sqrt(T1 pow 2 + T2 pow 2)` THEN
  ABBREV_TAC `s0 = inv(ns_qs (ns69_h c) x) rpow (ns_aexp (ns69_h c) + &1 / &2)` THEN
  SUBGOAL_THEN `&0 < T1 pow 2 + T2 pow 2` ASSUME_TAC THENL
   [ASM_CASES_TAC `T1 = &0` THENL
     [SUBGOAL_THEN `~(T2 = &0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < T2 pow 2` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_POW_2; REAL_LT_SQUARE]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 < T1 pow 2` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_POW_2; REAL_LT_SQUARE]; ALL_TAC] THEN
      MP_TAC(SPEC `T2:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r /\ r pow 2 = T1 pow 2 + T2 pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < s0` ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN MATCH_MP_TAC RPOW_POS_LT THEN MATCH_MP_TAC REAL_LT_INV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(nmap:real^2->real^2)(vector[X0; et])$1 = T1 / r /\
                (nmap:real^2->real^2)(vector[X0; et])$2 = T2 / r`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "NMX" SUBST1_TAC THEN REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < A1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`A1:real`; `B1:real`; `T1 / r`; `T2 / r`; `kappa:real`] NS_PF_UC_CONE_CLEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `kappa <= (nmap:real^2->real^2)(vector[X0; et])$1 +
                          (--B1 / A1) * (nmap:real^2->real^2)(vector[X0; et])$2` THEN
    UNDISCH_TAC `((A1 + B1 pow 2 / A1) - &2) *
                 ((nmap:real^2->real^2)(vector[X0; et])$2 -
                  (--B1 / A1) * (nmap:real^2->real^2)(vector[X0; et])$1) pow 2 <=
                 (&2 - kappa) *
                 ((nmap:real^2->real^2)(vector[X0; et])$1 +
                  (--B1 / A1) * (nmap:real^2->real^2)(vector[X0; et])$2) pow 2` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `m0 / &16 <= ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c) - &1 / &2) *
                            ns_pv (ns69_Fp c) X0 et`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`ns69_h c`; `ns_qs (ns69_h c) x`] NS_PF_UC_RPOW_LOW) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `m0 / &16 = (&1 / &16) * m0` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m0 / &16 * A1 <= A1 pow 2 + B1 pow 2 - &2 * A1` ASSUME_TAC THENL
   [SUBGOAL_THEN `A1 pow 2 + B1 pow 2 - &2 * A1 = A1 * (A1 + B1 pow 2 / A1 - &2)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < A1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s0 % vector[T1; T2] = (s0 * r) % vector[T1 / r; T2 / r]:real^2 /\
                (T1 / r) pow 2 + (T2 / r) pow 2 = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    UNDISCH_TAC `r pow 2 = T1 pow 2 + T2 pow 2` THEN UNDISCH_TAC `&0 < r` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`s0 * r`; `T1 / r`; `T2 / r`; `A1:real`; `B1:real`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN ASM_REAL_ARITH_TAC);;

(* The frame data at the representative x0 are close to the leading          *)
(* data at any point x of the same doubled box, uniformly for large bands:   *)
(* base jets O(eps^2) at x and Lipschitz bounds O(mesh) along the segment.   *)
let NS_PF_UC_LOCAL = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !e. &0 < e
             ==> ?N. !n (a:int#int#int) x0 x.
                   N <= n /\ x0 IN ns_sbox (&2) n a INTER ns_active c /\
                   x IN ns_sbox (&2) n a /\ x IN ns_cdom (ns69_h c)
                   ==> x IN ns_pf_phase_W c /\
                       abs(ns_bF c n x0 - ns_pf_phase_LF c x) <= e /\
                       abs((ns_shear c n x0)$1 - x$1 * ns_d1 1 (ns_pf_phase_LF c) x) <= e /\
                       abs((ns_shear c n x0)$2 - ns_d1 1 (ns_pf_phase_LG c) x) <= e`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_E0) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `N1:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "WP"))) o MATCH_MP NS_PF_PHASE_W_POINT) THEN
  ABBREV_TAC `R = &2 * sqrt(ns69_Xb c) + &1` THEN
  SUBGOAL_THEN `&1 <= R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MP_TAC(SPEC `ns69_Xb c` SQRT_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d0 = e / ((&2 * R + &2) * A + &1)` THEN
  SUBGOAL_THEN `&0 < d0 /\ e = ((&2 * R + &2) * A + &1) * d0` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < (&2 * R + &2) * A + &1` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 <= (&2 * R + &2) * A` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    EXPAND_TAC "d0" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `d0:real`] NS_PF_PHASE_EPS2_SMALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "E2"))] THEN
  MP_TAC(SPECL [`ns69_h c`; `min (ns_pf_phase_e0 c) d0`] NS_PF_PHASE_SCALES_EV) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `N3:num` (LABEL_TAC "SC"))] THEN
  EXISTS_TAC `N1 + N2 + N3:num` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `x0:real^3`; `x:real^3`] THEN STRIP_TAC THEN
  REMOVE_THEN "SC" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `N1 + N2 + N3 <= (n:num)` THEN ARITH_TAC; STRIP_TAC] THEN
  REMOVE_THEN "E2" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `N1 + N2 + N3 <= (n:num)` THEN ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x0:real^3`; `x:real^3`; `n:num`; `a:int#int#int`]
         NS_PF_PHASE_BOX_GEOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "WP" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `N1 + N2 + N3 <= (n:num)` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "PT") (LABEL_TAC "LIP")) THEN
  REMOVE_THEN "PT" (MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (MP_TAC o SPEC `1`) STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  REMOVE_THEN "LIP" (MP_TAC o SPECL [`x0:real^3`; `x:real^3`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `1`)) THEN
  REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((x0:real^3)$1) <= R /\ abs((x:real^3)$1) <= R /\
                abs((x0:real^3)$1 - x$1) <= d0 /\ norm(x - x0:real^3) <= d0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x0:real^3) IN ns_pf_phase_W c` THEN UNDISCH_TAC `(x:real^3) IN ns_pf_phase_W c` THEN
    REWRITE_TAC[ns_pf_phase_W; NS_PF_PHASE_WREG] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    MP_TAC(ISPECL [`x - x0:real^3`; `1`] COMPONENT_LE_NORM) THEN
    REWRITE_TAC[DIMINDEX_3; VECTOR_SUB_COMPONENT] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A * d0 /\ A * norm(x - x0:real^3) <= A * d0 /\
                A * ns_beps (ns69_h c) n pow 2 <= A * d0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= R * A * d0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_shear; VECTOR_2] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `(x0:real^3)$1 * ns_d1 1 (ns_bF c n) x0 - x$1 * ns_d1 1 (ns_pf_phase_LF c) x =
      x0$1 * (ns_d1 1 (ns_bF c n) x0 - ns_d1 1 (ns_bF c n) x) +
      (x0$1 - x$1) * ns_d1 1 (ns_bF c n) x +
      x$1 * (ns_d1 1 (ns_bF c n) x - ns_d1 1 (ns_pf_phase_LF c) x)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`(x0:real^3)$1`; `ns_d1 1 (ns_bF c n) x0 - ns_d1 1 (ns_bF c n) x`;
                  `R:real`; `A * d0`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`(x0:real^3)$1 - (x:real^3)$1`; `ns_d1 1 (ns_bF c n) x`;
                  `d0:real`; `A:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`(x:real^3)$1`; `ns_d1 1 (ns_bF c n) x - ns_d1 1 (ns_pf_phase_LF c) x`;
                  `R:real`; `A * d0`] NS_PF_PHASE_ABS_MUL_LE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_UCONE_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2 of ns_pf_ucone: the u_star cone choice NS_PF_COV_UCONE.      *)
(* With k the cone margin of the leading profiles, u0 = 8 / k + 1 and        *)
(* e0 = k / 16; the threshold band comes from NS_PF_UC_LOCAL with the        *)
(* perturbation size of NS_PF_UC_CORE.                                       *)
(* ========================================================================= *)

let NS_PF_COV_UCONE = prove
 (`!(c:ns69ctx) (g:ns69geo) us0.
    ns69_setup c g us0
    ==> ?u0. !us. u0 <= us ==> ns_eventually_g g (\g'. ns_pf_cov_ucone c g' us)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:real` (X_CHOOSE_THEN `M:real` (X_CHOOSE_THEN `k:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "PR"))))))) o MATCH_MP NS_PF_UC_PROFILE) THEN
  MP_TAC(SPECL [`m:real`; `M:real`; `k:real`] NS_PF_UC_CORE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "CO"))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `d * m` o MATCH_MP NS_PF_UC_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "LO")) THEN
  EXISTS_TAC `&8 / k + &1` THEN X_GEN_TAC `us:real` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_eventually_g] THEN EXISTS_TAC `N + ns69g_n0 g` THEN
  X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pf_cov_ucone] THEN EXISTS_TAC `k / &16` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^3`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69g_n0 g <= n1` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n1:num`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LABELS_WITH_N0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `N <= ns_lband lab` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1 o CONJUNCT2 o
               CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_lN c (ns69g_with_n0 g n1) lab = ns_lN c g lab /\
                ns_lK c (ns69g_with_n0 g n1) lab = ns_lK c g lab /\
                ns_lc0 c (ns69g_with_n0 g n1) lab = ns_lc0 c g lab`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ns_lN; ns_lK; ns_lc0; ns_llam0; ns_lF0; NS_PF_PHASE_WITH_N0]; ALL_TAC] THEN
  REMOVE_THEN "PR" (MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `t1:real` (X_CHOOSE_THEN `t2:real`
    (X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC))))) THEN
  REMOVE_THEN "LO" (MP_TAC o SPECL [`ns_lband lab`; `ns_lbox lab`; `ns69g_x0 g lab`; `x:real^3`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "L1")
    (CONJUNCTS_THEN2 (LABEL_TAC "L2") (LABEL_TAC "L3")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_PHASE_LEAD_SHEAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E1") (LABEL_TAC "E2")) THEN
  SUBGOAL_THEN `&0 < ns_pf_phase_LF c x /\ d * m <= d * ns_pf_phase_LF c x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(ns_bF c (ns_lband lab) (ns69g_x0 g lab) - ns_pf_phase_LF c x) <= d * ns_pf_phase_LF c x /\
    abs((ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1 + ns_pf_phase_LF c x * a)
      <= d * ns_pf_phase_LF c x /\
    abs((ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2 - ns_pf_phase_LF c x * b)
      <= d * ns_pf_phase_LF c x`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "L1" MP_TAC THEN REMOVE_THEN "L2" MP_TAC THEN REMOVE_THEN "L3" MP_TAC THEN
    REMOVE_THEN "E1" SUBST1_TAC THEN REMOVE_THEN "E2" SUBST1_TAC THEN
    MP_TAC(ASSUME `d * m <= d * ns_pf_phase_LF c x`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "CO" (MP_TAC o SPECL
    [`a:real`; `b:real`; `t1:real`; `t2:real`; `ns_pf_phase_LF c x`;
     `ns_bF c (ns_lband lab) (ns69g_x0 g lab)`;
     `(ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1`;
     `(ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC `ns_T0star c x = s % vector[t1; t2]` THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NS_PF_UC_FRAME THEN
  MAP_EVERY EXISTS_TAC
    [`ns_bF c (ns_lband lab) (ns69g_x0 g lab)`;
     `(ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1`;
     `(ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2`] THEN
  ASM_REWRITE_TAC[ns_lF0]);;

print_string "NS_PF_UCONE_F2_LOADED\n";;

