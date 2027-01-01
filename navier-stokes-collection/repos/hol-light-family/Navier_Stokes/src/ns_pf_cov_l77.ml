(* ========================================================================= *)
(* Unit ns_pf_cov_l77: Proposition 7.6 (NS_PROP_7_6) and Lemma 7.7           *)
(* (NS_LEMMA_7_7), and the generic class lemmas, among them                  *)
(* NS_PF_COV_REM_CUT (curl remainder: W_beta cut -> W_(beta - kap) cut),     *)
(* NS_PF_COV_WB_COPR (cop_r costs kap), NS_PF_COV_WB_RINVMUL (the 1/R        *)
(* multiplier), the multiplier class NS_PF_COV_MULT_CLASS with               *)
(* ns_pf_cov_nctx and NS_PF_COV_NCTX_EVENTUALLY.  It uses the strong Lemma   *)
(* 7.1 of ns_pf_phase.  ns_pf_cov.ml (Prop 7.5) starts with a needs of this  *)
(* file.                                                                     *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Units ns_pf_cov_l77 and ns_pf_cov: Propositions 7.5, 7.6 and Lemma 7.7   *)
(* of the paper (covariance matrices and primary data, signed covariance     *)
(* increments, curl potentials and remainders).                              *)
(*                                                                           *)
(* Fragment f0: pointwise jet bounds for real powers of a positive map and  *)
(* for inverses of a nonvanishing map (by induction on the order, with the  *)
(* Leibniz estimate at one point of ns_pf_classes), and their uniform        *)
(* weighted forms for the class bounds ns_wbound.                            *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_classes.ml";;
needs "src/ns_pf_labels.ml";;
needs "src/ns_pf_cov_defs.ml";;
(* The unit ns_pf_phase (strong Lemma 7.1).                                    *)
needs "src/ns_pf_phase.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Derivative of a real power of a positive smooth real^1-valued map.       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_RPOW_PARTIAL = prove
 (`!(U:real^M->bool) (f:real^M->real^1) a i y.
     open U /\ smooth_map_on U f /\ (!z. z IN U ==> &0 < drop(f z)) /\ y IN U
     ==> partial_derivative i (\z. lift(drop(f z) rpow a)) y =
         drop(lift(a * drop(f y) rpow (a - &1))) % partial_derivative i f y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC NS_FL_PARTIAL_DERIVATIVE_REAL_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RPOW THEN ASM_SIMP_TAC[]]);;

(* Bounds of a negative real power at the point.                            *)
let NS_PF_COV_RPOW_NEG_LE = prove
 (`!a lam x. a <= &0 /\ &0 < lam /\ lam <= x ==> x rpow a <= lam rpow a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z. z rpow a = inv(z rpow (--a))` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM RPOW_NEG; REAL_NEG_NEG]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_COV_LIST_LENGTH_SUC = prove
 (`!l m. LENGTH (l:num list) <= SUC m
         ==> LENGTH l <= m \/ ?l' i. l = APPEND l' [i] /\ LENGTH l' = m`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `LENGTH (l:num list) <= m` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `l:num list` NS_JET_LIST_CASES_SNOC) THEN STRIP_TAC THENL
   [UNDISCH_TAC `~(LENGTH (l:num list) <= m)` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`l':num list`; `i:num`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(LENGTH (l:num list) <= m)` THEN UNDISCH_TAC `LENGTH (l:num list) <= SUC m` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC]);;

let NS_PF_COV_ALL_APPEND = prove
 (`!(P:num->bool) l i. ALL P (APPEND l [i]) <=> ALL P l /\ P i`,
  REWRITE_TAC[ALL_APPEND; ALL]);;

(* ------------------------------------------------------------------------- *)
(* Jets of f^a at one point, a <= 0: if lam <= f(x) and every nonempty jet  *)
(* of f at x up to order m is at most A lam, then every jet of f^a at x up  *)
(* to order m is at most K (1 + A)^m lam^a, K depending on m and a only.    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_RPOW_JETS_AT = prove
 (`!m a. a <= &0
         ==> ?K. &0 <= K /\
             !(U:real^M->bool) (f:real^M->real^1) x lam A.
               open U /\ smooth_map_on U f /\ (!y. y IN U ==> &0 < drop(f y)) /\ x IN U /\
               &0 < lam /\ lam <= drop(f x) /\ &0 <= A /\
               (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m
                    ==> norm(iterated_partial l f x) <= A * lam)
               ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m
                       ==> norm(iterated_partial l (\y. lift(drop(f y) rpow a)) x) <=
                           K * (&1 + A) pow m * lam rpow a`,
  INDUCT_TAC THENL
   [X_GEN_TAC `a:real` THEN DISCH_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_POS] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `l:num list = []` SUBST1_TAC THENL
     [UNDISCH_TAC `LENGTH (l:num list) <= 0` THEN REWRITE_TAC[LE; LENGTH_EQ_NIL]; ALL_TAC] THEN
    REWRITE_TAC[iterated_partial; NORM_LIFT; real_pow; REAL_MUL_LID] THEN
    SUBGOAL_THEN `&0 < drop((f:real^M->real^1) x)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `abs(drop((f:real^M->real^1) x) rpow a) = drop(f x) rpow a` SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> abs x = x`) THEN ASM_SIMP_TAC[RPOW_POS_LT];
      MATCH_MP_TAC NS_PF_COV_RPOW_NEG_LE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `a:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `a <= &0`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `K1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k1"))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a - &1`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k2"))) THEN
  SUBGOAL_THEN `&0 <= &2 pow m * abs a * K2` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `K1 + &2 pow m * abs a * K2` THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`U:real^M->bool`; `f:real^M->real^1`; `x:real^M`; `lam:real`; `A:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= SUC m
                    ==> norm(iterated_partial l (f:real^M->real^1) x) <= A * lam`
  (LABEL_TAC "fs") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m
                    ==> norm(iterated_partial l (f:real^M->real^1) x) <= A * lam`
  (LABEL_TAC "fm") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "fs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < lam rpow a` ASSUME_TAC THENL [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 + A) pow m /\ (&1 + A) pow m <= (&1 + A) pow (SUC m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 + A) pow (SUC m)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o MATCH_MP NS_PF_COV_LIST_LENGTH_SUC) THENL
   [DISCH_TAC THEN
    USE_THEN "k1" (MP_TAC o SPECL [`U:real^M->bool`; `f:real^M->real^1`; `x:real^M`;
                                  `lam:real`; `A:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:M)) l` THEN
  ASM_REWRITE_TAC[NS_PF_COV_ALL_APPEND] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC] THEN
  SUBGOAL_THEN
   `iterated_partial l' (partial_derivative i (\y. lift(drop((f:real^M->real^1) y) rpow a))) x =
    iterated_partial l' (\y. drop(lift(a * drop(f y) rpow (a - &1))) % partial_derivative i f y) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_RPOW_PARTIAL THEN
    EXISTS_TAC `U:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `\(u:real^1) (v:real^1). drop u % v`; `&1`; `U:real^M->bool`; `x:real^M`]
         NS_PF_CLASSES_LEIBNIZ_AT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
     [REWRITE_TAC[bilinear; linear; DROP_ADD; DROP_CMUL] THEN REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
      REWRITE_TAC[NORM_MUL; GSYM NORM_LIFT; LIFT_DROP; REAL_MUL_LID; REAL_LE_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`\y. lift(a * drop((f:real^M->real^1) y) rpow (a - &1))`;
                             `partial_derivative i (f:real^M->real^1)`;
                             `abs a * K2 * (&1 + A) pow m * lam rpow (a - &1)`; `A * lam`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_RPOW THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      X_GEN_TAC `k:num list` THEN STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
      MP_TAC(BETA_RULE(ISPECL [`k:num list`; `U:real^M->bool`; `a:real`;
                               `\y. lift(drop((f:real^M->real^1) y) rpow (a - &1))`]
                        NS_PF_CLASSES_ITERATED_PARTIAL_CMUL)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_RPOW THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(x:real^M) IN U`)]) THEN
      REWRITE_TAC[NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      USE_THEN "k2" (MP_TAC o SPECL [`U:real^M->bool`; `f:real^M->real^1`; `x:real^M`;
                                    `lam:real`; `A:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `k:num list`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_ASSOC];
      X_GEN_TAC `k:num list` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN
      USE_THEN "fs" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[NS_PF_COV_ALL_APPEND; LENGTH_APPEND; LENGTH; APPEND_EQ_NIL; NOT_CONS_NIL] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l':num list`) THEN ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `lam rpow (a - &1) * lam = lam rpow a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
    UNDISCH_TAC `&0 < lam` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `A * (&1 + A) pow m <= (&1 + A) pow (SUC m)` ASSUME_TAC THENL
   [REWRITE_TAC[real_pow] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 pow m * &1 * (abs a * K2 * (&1 + A) pow m * lam rpow (a - &1)) * A * lam =
    (&2 pow m * abs a * K2) * ((A * (&1 + A) pow m) * lam rpow a)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [GSYM th]) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 pow m * abs a * K2) * ((&1 + A) pow (SUC m) * lam rpow a)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Weighted (class) form: if f has jets C (S lg)^b w and f >= c0 w (S lg)^-b0 *)
(* with w > 0, then f^a (-1 <= a <= 0) has jets C' (S lg)^b' w^a.            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_RPOW_WEIGHT_ARITH = prove
 (`!a c0 w t b0. --(&1) <= a /\ a <= &0 /\ &0 < c0 /\ &0 < w /\ &1 <= t
       ==> (c0 * w * inv(t pow b0)) rpow a <= c0 rpow a * t pow b0 * w rpow a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t pow b0` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  REWRITE_TAC[RPOW_MUL; RPOW_INV] THEN
  SUBGOAL_THEN `(t pow b0) rpow a = t rpow (&b0 * a)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_RPOW THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(t rpow (&b0 * a)) = t rpow (--(&b0 * a))` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `t rpow (--(&b0 * a)) <= t pow b0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `--(b * a) <= b <=> &0 <= b * (&1 + a)`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c0 rpow a /\ &0 < w rpow a` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `c0 rpow a * (w rpow a * t rpow --(&b0 * a)) = (c0 rpow a * w rpow a) * t rpow --(&b0 * a) /\
                c0 rpow a * t pow b0 * w rpow a = (c0 rpow a * w rpow a) * t pow b0`
  (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

let NS_PF_COV_POLY_ARITH = prove
 (`!C c0 t b b0 m. &0 <= C /\ &0 < c0 /\ &1 <= t
       ==> (&1 + C * t pow (b + b0) / c0) pow m <= (&1 + C / c0) pow m * t pow ((b + b0) * m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  SUBGOAL_THEN `&1 <= t pow (b + b0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C * t pow (b + b0) / c0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&1 <= t pow (b + b0)` THEN REAL_ARITH_TAC);;

let NS_PF_COV_WB_RPOW = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w a (f:A->real^M->real^1) c0 b0.
     --(&1) <= a /\ a <= &0 /\ &0 < c0 /\
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j) /\
          (!y. y IN U j ==> &0 < drop(f j y))) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 < w j x) /\ (!j. &0 < E j) /\
     (!j x. x IN s j ==> c0 * w j x <= (S j * lg j x) pow b0 * drop(f j x)) /\
     ns_wbound s E S lg w (&0) f
     ==> ns_wbound s E S lg (\j x. w j x rpow a) (&0) (\j x. lift(drop(f j x) rpow a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WB_OF_UNIFORM THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `&0`; `f:A->real^M->real^1`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN REWRITE_TAC[RPOW_0; REAL_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`m:num`; `a:real`] NS_PF_COV_RPOW_JETS_AT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`K * (&1 + C / c0) pow m * c0 rpow a`; `((b:num) + b0) * m + b0`] THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_LID] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `j:A`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= S j * lg j (x:real^M) /\ &0 < w (j:A) x` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c0 * w (j:A) (x:real^M) <= (S j * lg j x) pow b0 * drop((f:A->real^M->real^1) j x)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. ALL (\i. 1 <= i /\ i <= dimindex(:M)) k /\ LENGTH k <= m
                    ==> norm(iterated_partial k ((f:A->real^M->real^1) j) x) <=
                        C * (S j * lg j (x:real^M)) pow b * w j x`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `t = S (j:A) * lg j (x:real^M)` THEN
  SUBGOAL_THEN `&0 < t pow b0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C * t pow (b + b0) / c0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c0 * w (j:A) (x:real^M) * inv(t pow b0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  MP_TAC(SPEC `j:A` (ASSUME `!j:A. open (U j) /\ s j SUBSET U j /\
                                   smooth_map_on (U j) ((f:A->real^M->real^1) j) /\
                                   (!y:real^M. y IN U j ==> &0 < drop (f j y))`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:real^M) IN U (j:A)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`U (j:A):real^M->bool`; `(f:A->real^M->real^1) j`; `x:real^M`;
                                `c0 * w (j:A) (x:real^M) * inv(t pow b0)`;
                                `C * t pow (b + b0) / c0`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `c0 * w (j:A) (x:real^M) <= t pow b0 * drop((f:A->real^M->real^1) j x)` THEN
      UNDISCH_TAC `&0 < t pow b0` THEN
      REWRITE_TAC[REAL_ARITH `c * w * i = (c * w) * i`; GSYM real_div] THEN
      SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
      X_GEN_TAC `k:num list` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `k:num list`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
      REWRITE_TAC[REAL_POW_ADD] THEN
      UNDISCH_TAC `&0 < t pow b0` THEN UNDISCH_TAC `&0 < c0` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MP_TAC(SPECL [`C:real`; `c0:real`; `t:real`; `b:num`; `b0:num`; `m:num`] NS_PF_COV_POLY_ARITH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:real`; `c0:real`; `w (j:A) (x:real^M):real`; `t:real`; `b0:num`]
         NS_PF_COV_RPOW_WEIGHT_ARITH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (&1 + C * t pow (b + b0) / c0) pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (c0 * w (j:A) (x:real^M) * inv(t pow b0)) rpow a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `K * ((&1 + C / c0) pow m * t pow ((b + b0) * m)) *
    (c0 rpow a * t pow b0 * w (j:A) (x:real^M) rpow a)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC]);;

(* Inverse of a nonvanishing map: |f| >= c0 w (S lg)^-b0 gives jets of 1/f   *)
(* with weight 1/w (via 1/f = f (f f)^-1).                                    *)
let NS_PF_COV_SQUARE_LOWER = prove
 (`!c0 w t b0 y. &0 < c0 /\ &0 < w /\ c0 * w <= t pow b0 * abs y
                 ==> (c0 * c0) * w * w <= t pow (b0 + b0) * y * y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c0 * w) * (c0 * w) <= (t pow b0 * abs y) * (t pow b0 * abs y)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < c0 * w` MP_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t pow b0 * abs y) * (t pow b0 * abs y) = t pow (b0 + b0) * y * y` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_2; REAL_POW_MUL; REAL_POW2_ABS; REAL_POW_ADD] THEN CONV_TAC REAL_RING;
    REAL_ARITH_TAC]);;

let NS_PF_COV_WB_INV = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w (f:A->real^M->real^1) c0 b0.
     &0 < c0 /\
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j) /\
          (!y. y IN U j ==> ~(drop(f j y) = &0))) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 < w j x) /\ (!j. &0 < E j) /\
     (!j x. x IN s j ==> c0 * w j x <= (S j * lg j x) pow b0 * abs(drop(f j x))) /\
     ns_wbound s E S lg w (&0) f
     ==> ns_wbound s E S lg (\j x. inv(w j x)) (&0) (\j x. lift(inv(drop(f j x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:A. open (U j) /\ s j SUBSET U j /\
          smooth_map_on (U j) (\x:real^M. lift(drop((f:A->real^M->real^1) j x) * drop(f j x))) /\
          smooth_map_on (U j) (\x. lift((drop(f j x) * drop(f j x)) rpow --(&1))) /\
          (!y. y IN U j ==> &0 < drop(f j y) * drop(f j y))`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `j:A` THEN
    MP_TAC(SPEC `j:A` (ASSUME `!j:A. open (U j) /\ s j SUBSET U j /\
                                   smooth_map_on (U j) ((f:A->real^M->real^1) j) /\
                                   (!y:real^M. y IN U j ==> ~(drop (f j y) = &0))`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!y:real^M. y IN U (j:A) ==> &0 < drop((f:A->real^M->real^1) j y) * drop(f j y)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_SQUARE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `smooth_map_on (U (j:A)) (\x:real^M. lift(drop((f:A->real^M->real^1) j x) * drop(f j x)))`
    ASSUME_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_MUL THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`U (j:A):real^M->bool`;
                   `\y:real^M. lift(drop((f:A->real^M->real^1) j y) * drop(f j y))`; `--(&1)`]
           SMOOTH_MAP_ON_LIFT_RPOW) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:A->real^M->bool) E S lg (\j x. w j x * w j x) (&0)
              (\j x. lift(drop((f:A->real^M->real^1) j x) * drop(f j x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `w:A->real^M->real`; `w:A->real^M->real`; `&0`; `&0`;
                   `\(u:real^1) (v:real^1). lift(drop u * drop v)`;
                   `f:A->real^M->real^1`; `f:A->real^M->real^1`] NS_PF_CLASSES_WB_BILINEAR) THEN
    REWRITE_TAC[REAL_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[bilinear; linear; DROP_ADD; DROP_CMUL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:A->real^M->bool) E S lg (\j x. (w j x * w j x) rpow --(&1)) (&0)
              (\j x. lift((drop((f:A->real^M->real^1) j x) * drop(f j x)) rpow --(&1)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `\j x. (w:A->real^M->real) j x * w j x`; `--(&1)`;
                   `\j x. lift(drop((f:A->real^M->real^1) j x) * drop(f j x))`;
                   `c0 * c0`; `(b0:num) + b0`] NS_PF_COV_WB_RPOW) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
      REPEAT STRIP_TAC THENL [ASM_SIMP_TAC[]; MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_SQUARE_LOWER THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:A->real^M->bool) E S lg (\j x. (w j x * w j x) rpow --(&1) * w j x) (&0)
              (\j x. drop(lift((drop((f:A->real^M->real^1) j x) * drop(f j x)) rpow --(&1))) % f j x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `\j x. ((w:A->real^M->real) j x * w j x) rpow --(&1)`;
                   `w:A->real^M->real`; `&0`; `&0`;
                   `\j x. lift((drop((f:A->real^M->real^1) j x) * drop(f j x)) rpow --(&1))`;
                   `f:A->real^M->real^1`] NS_PF_CLASSES_WB_DROPMUL) THEN
    REWRITE_TAC[REAL_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:A` THEN
      MP_TAC(SPEC `j:A` (ASSUME `!j:A. open (U j) /\ s j SUBSET U j /\
                                     smooth_map_on (U j) ((f:A->real^M->real^1) j) /\
                                     (!y:real^M. y IN U j ==> ~(drop (f j y) = &0))`)) THEN
      USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
      REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC RPOW_POS_LT THEN
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN
  EXISTS_TAC `\j x. ((w:A->real^M->real) j x * w j x) rpow --(&1) * w j x` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= S (j:A) * lg j (x:real^M) /\ &0 < w j x` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((w:A->real^M->real) j x * w j x) rpow --(&1) * w j x = inv(w j x)` SUBST1_TAC THENL
     [REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1] THEN UNDISCH_TAC `&0 < w (j:A) (x:real^M)` THEN
      CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_LE_REFL]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  EXISTS_TAC `U:A->real^M->bool` THEN
  EXISTS_TAC `\j x. drop(lift((drop((f:A->real^M->real^1) j x) * drop(f j x)) rpow --(&1))) % f j x` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:A` THEN
  MP_TAC(SPEC `j:A` (ASSUME `!j:A. open (U j) /\ s j SUBSET U j /\
                                 smooth_map_on (U j) ((f:A->real^M->real^1) j) /\
                                 (!y:real^M. y IN U j ==> ~(drop (f j y) = &0))`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(drop((f:A->real^M->real^1) j y) = &0)` MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real^M->real^1) j y = lift(drop(f j y))` SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ] THEN
  SPEC_TAC(`drop((f:A->real^M->real^1) j y)`, `z:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1] THEN UNDISCH_TAC `~(z = &0)` THEN CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment f1: smoothness of the leading stress profile T0 of Theorem 4.6  *)
(* on the strip 0 < X, |eta| < 1 (from the smoothness of Fp, U, Pi in the    *)
(* interface ns_leading_profiles and the parameter integrals of             *)
(* ns_param_avg), and of the chart stress T0star on the chart domain.       *)
(* ========================================================================= *)

(* Real-valued smoothness combinators and a recursive smoothness tactic:    *)
(* copied from the unit ns_pf_phase (its SM lemmas), renamed.               *)
let NS_PF_COV_SM_ADD = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_ADD) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_SM_SUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_SUB) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_SM_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_SM_DIV = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_DIV) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_SM_NEG = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_SM_POW = prove
 (`!s (f:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `n:num`]
         SMOOTH_MAP_ON_LIFT_POW) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_SM_RPOW = prove
 (`!s (f:real^M->real) a.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow a))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `a:real`]
         SMOOTH_MAP_ON_LIFT_RPOW) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_SM_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
         SMOOTH_MAP_ON_LIFT_SQRT) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_SM_CONST = prove
 (`!s c. smooth_map_on (s:real^M->bool) (\x. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_PF_COV_SMOOTH_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NS_PF_COV_SM_CONST])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_ADD THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_SUB THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_MUL THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_DIV THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_NEG THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_POW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_RPOW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_SQRT THEN REPEAT CONJ_TAC THEN tac)) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* Profile values and partials as functions of w = (X, eta).                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_VECTOR2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_PF_COV_PV_SMOOTH = prove
 (`!V (g:real^2->real^1). open V /\ smooth_map_on V g
     ==> smooth_map_on V (\w. lift(ns_pv g (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_pX g (w$1) (w$2))) /\
         smooth_map_on V (\w. lift(ns_peta g (w$1) (w$2)))`,
  REWRITE_TAC[ns_pv; ns_pX; ns_peta; NS_PF_COV_VECTOR2_ETA; LIFT_DROP; ETA_AX] THEN
  SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

let NS_PF_COV_COORD_SMOOTH = prove
 (`!V. open V ==> smooth_map_on V (\w:real^2. lift(w$1)) /\ smooth_map_on V (\w:real^2. lift(w$2))`,
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

(* Facts of the interface used here.                                          *)
let NS_PF_COV_LP_FACTS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> &0 < h /\ h < &1 / &100 /\
         (?d0. &0 < d0 /\
               smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Fp /\
               smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} U /\
               smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Pi) /\
         (!X eta. &0 <= X /\ abs eta < &1 ==> &0 < ns_pv Fp X eta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_COV_OPEN_STRIP = prove
 (`!d. open {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{w:real^2 | --d < w$1 /\ abs(w$2) < &1} =
                {w | w$1 > --d} INTER {w | w$2 < &1} INTER {w | w$2 > --(&1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; real_gt] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]);;

let NS_PF_COV_OPEN_POS_STRIP = prove
 (`open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`,
  MP_TAC(SPEC `&0` NS_PF_COV_OPEN_STRIP) THEN REWRITE_TAC[REAL_NEG_0]);;

(* ------------------------------------------------------------------------- *)
(* Radial parameter integrals int_0^1 s^k g(s X, eta) ds of a map smooth on  *)
(* an open set containing the radial segments over the strip.               *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_RADIAL_INTEGRAL_SMOOTH = prove
 (`!(V:real^2->bool) (P:real^2->bool) (g:real^2->real^1) k.
     open V /\ open P /\ smooth_map_on P g /\
     (!w s. w IN V /\ s IN real_interval[&0,&1] ==> vector[s * w$1; w$2]:real^2 IN P)
     ==> smooth_map_on V (\w. lift(real_integral (real_interval[&0,&1])
                                    (\s. s pow k * drop(g(vector[s * w$1; w$2])))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `rad = \z:real^(2,1)finite_sum. vector[drop(sndcart z) * fstcart z$1; fstcart z$2]:real^2` THEN
  SUBGOAL_THEN `smooth_map_on (:real^(2,1)finite_sum) (rad:real^(2,1)finite_sum->real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "rad" THEN REWRITE_TAC[NSPA_RADIAL_MAP_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `open {z:real^(2,1)finite_sum | (rad:real^(2,1)finite_sum->real^2) z IN P}` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:real^(2,1)finite_sum` THEN
    MP_TAC(ISPECL [`(:real^(2,1)finite_sum)`; `rad:real^(2,1)finite_sum->real^2`]
           SMOOTH_MAP_ON_CONTINUOUS_ON) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `{z:real^(2,1)finite_sum | (rad:real^(2,1)finite_sum->real^2) z IN P}`;
                 `&0`; `&1`;
                 `\z:real^(2,1)finite_sum. lift(drop(sndcart z) pow k * drop((g:real^2->real^1)(rad z)))`]
         NS_PARAM_REAL_INTEGRAL_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_COV_SM_POW THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(\z:real^(2,1)finite_sum. lift(drop(sndcart z))) = sndcart o (\z. z)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_SNDCART_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID];
        REWRITE_TAC[LIFT_DROP] THEN
        SUBGOAL_THEN `(\z. (g:real^2->real^1)((rad:real^(2,1)finite_sum->real^2) z)) = g o rad`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `P:real^2->bool` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
          MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(2,1)finite_sum)` THEN
          ASM_REWRITE_TAC[SUBSET_UNIV]]];
      REPEAT STRIP_TAC THEN EXPAND_TAC "rad" THEN
      REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN EXPAND_TAC "rad" THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP]);;

(* ------------------------------------------------------------------------- *)
(* The sources Sq, Sn of (4.9) and the stress profile T0 of (4.11).          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_STRIP_STAR = prove
 (`!d w s. &0 < d /\ w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\ s IN real_interval[&0,&1]
           ==> vector[s * w$1; w$2]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`,
  REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL; VECTOR_2] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `&0 <= (w:real^2)$1` THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < d /\ &0 <= x ==> --d < x`) THEN ASM_SIMP_TAC[REAL_LE_MUL];
    SUBGOAL_THEN `(w:real^2)$1 <= s * w$1` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (&1 - s) * --a ==> a <= s * a`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let NS_PF_COV_POS_OPEN = prove
 (`!d (Fp:real^2->real^1).
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} Fp
     ==> open {w:real^2 | (--d < w$1 /\ abs(w$2) < &1) /\ &0 < drop(Fp w)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{w:real^2 | (--d < w$1 /\ abs(w$2) < &1) /\ &0 < drop((Fp:real^2->real^1) w)} =
                {w | w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\ Fp w IN {x:real^1 | &0 < drop x}}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  REWRITE_TAC[NS_PF_COV_OPEN_STRIP; OPEN_DROP_POSITIVE] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[]);;

let NS_PF_COV_SQ_SMOOTH = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) d.
     &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} Fp /\
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} U
     ==> smooth_map_on {w:real^2 | (--d < w$1 /\ abs(w$2) < &1) /\ &0 < drop(Fp w)}
           (\w. lift(ns_pv Fp (w$1) (w$2) * ns_profSq h Fp U (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (\w:real^2. lift(ns_avg U (w$1) (w$2))) /\
    smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (\w:real^2. lift(ns_avg_eta U (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC NS_AVG_SMOOTH; MATCH_MP_TAC NS_AVG_ETA_SMOOTH] THEN
    ASM_REWRITE_TAC[NS_PF_COV_OPEN_STRIP] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_COV_STRIP_STAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `P = {w:real^2 | (--d < w$1 /\ abs(w$2) < &1) /\ &0 < drop((Fp:real^2->real^1) w)}` THEN
  SUBGOAL_THEN `open (P:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC NS_PF_COV_POS_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:real^2->bool) SUBSET {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on P (Fp:real^2->real^1) /\ smooth_map_on P (U:real^2->real^1) /\
    smooth_map_on P (\w:real^2. lift(ns_avg U (w$1) (w$2))) /\
    smooth_map_on P (\w:real^2. lift(ns_avg_eta U (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:real^2->bool`; `Fp:real^2->real^1`] NS_PF_COV_PV_SMOOTH) THEN
  MP_TAC(ISPECL [`P:real^2->bool`; `U:real^2->real^1`] NS_PF_COV_PV_SMOOTH) THEN
  MP_TAC(ISPEC `P:real^2->bool` NS_PF_COV_COORD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:real^2. x IN P ==> ~(ns_pv (Fp:real^2->real^1) (x$1) (x$2) = &0)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM; ns_pv; NS_PF_COV_VECTOR2_ETA] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_profSq; ns_profW; ns_profl; ns_profHc; ns_dd] THEN
  W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC (map snd asl)));;

let NS_PF_COV_SN_SMOOTH = prove
 (`!h (U:real^2->real^1) (Pi:real^2->real^1) d.
     &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} U /\
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} Pi
     ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
           (\w. lift(ns_profSn h U Pi (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (\w:real^2. lift(ns_avg U (w$1) (w$2))) /\
    smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (\w:real^2. lift(ns_avg_eta U (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC NS_AVG_SMOOTH; MATCH_MP_TAC NS_AVG_ETA_SMOOTH] THEN
    ASM_REWRITE_TAC[NS_PF_COV_OPEN_STRIP] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_COV_STRIP_STAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `V0 = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (V0:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V0" THEN REWRITE_TAC[NS_PF_COV_OPEN_STRIP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V0:real^2->bool`; `U:real^2->real^1`] NS_PF_COV_PV_SMOOTH) THEN
  MP_TAC(ISPECL [`V0:real^2->bool`; `Pi:real^2->real^1`] NS_PF_COV_PV_SMOOTH) THEN
  MP_TAC(ISPEC `V0:real^2->bool` NS_PF_COV_COORD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_profSn; ns_profW; ns_profHc; ns_dd] THEN
  W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC (map snd asl)));;

let NS_PF_COV_SMOOTH_VECTOR2 = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. vector[f x; g x]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[f x; g x]:real^2`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]);;

(* The leading stress profile T0 = (T0_rtheta, T0_rz) is smooth on the strip  *)
(* 0 < X, |eta| < 1.                                                          *)
let NS_PF_COV_T0_SMOOTH = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}
           (\w. vector[ns_profT0th h Fp U (w$1) (w$2); ns_profT0z h Fp U Pi (w$1) (w$2)]:real^2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_COV_LP_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) (LABEL_TAC "pos")))) THEN
  ABBREV_TAC `V1 = {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (V1:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN REWRITE_TAC[NS_PF_COV_OPEN_POS_STRIP]; ALL_TAC] THEN
  SUBGOAL_THEN `(V1:real^2->bool) SUBSET {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_ARITH
      `&0 < d /\ &0 < x ==> --d < x`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on V1 (\w:real^2. lift(real_integral (real_interval[&0,&1])
                       (\s. s * ns_pv Fp (s * w$1) (w$2) * ns_profSq h Fp U (s * w$1) (w$2))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V1:real^2->bool`;
                   `{w:real^2 | (--d < w$1 /\ abs(w$2) < &1) /\ &0 < drop((Fp:real^2->real^1) w)}`;
                   `\w:real^2. lift(ns_pv (Fp:real^2->real^1) (w$1) (w$2) * ns_profSq h Fp U (w$1) (w$2))`;
                   `1`] NS_PF_COV_RADIAL_INTEGRAL_SMOOTH) THEN
    REWRITE_TAC[LIFT_DROP; VECTOR_2; REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_POS_OPEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_COV_SQ_SMOOTH THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "V1" THEN REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL; VECTOR_2] THEN
      REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 < d /\ &0 <= x ==> --d < x`) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM ns_pv] THEN USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on V1 (\w:real^2. lift(real_integral (real_interval[&0,&1])
                       (\s. ns_profSn h U Pi (s * w$1) (w$2))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V1:real^2->bool`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                   `\w:real^2. lift(ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) (w$1) (w$2))`;
                   `0`] NS_PF_COV_RADIAL_INTEGRAL_SMOOTH) THEN
    REWRITE_TAC[LIFT_DROP; VECTOR_2; real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NS_PF_COV_OPEN_STRIP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_SN_SMOOTH THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_STRIP_STAR THEN ASM_SIMP_TAC[] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V1 (Fp:real^2->real^1) /\ smooth_map_on V1 (U:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V1:real^2->bool`; `Fp:real^2->real^1`] NS_PF_COV_PV_SMOOTH) THEN
  MP_TAC(ISPECL [`V1:real^2->bool`; `U:real^2->real^1`] NS_PF_COV_PV_SMOOTH) THEN
  MP_TAC(ISPEC `V1:real^2->bool` NS_PF_COV_COORD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:real^2. x IN V1 ==> &0 < ns_pv (Fp:real^2->real^1) (x$1) (x$2)` ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "pos" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^2. x IN V1 ==> &0 < &1 - &2 * h * x$2 pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:real^2)$2 pow 2 < &1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`(x:real^2)$2`; `&1`] REAL_LT_SQUARE_ABS) THEN
      REWRITE_TAC[REAL_ABS_NUM; REAL_POW_ONE] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (x:real^2)$2 pow 2` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `h * (x:real^2)$2 pow 2 <= h * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^2. x IN V1 ==> &0 < &2 * x$1` ASSUME_TAC THENL
   [EXPAND_TAC "V1" THEN REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^2. x IN V1 ==> &0 < sqrt(&2 * x$1)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:real^2. x IN V1 ==> ~(ns_pv (Fp:real^2->real^1) (x$1) (x$2) = &0)) /\
    (!x:real^2. x IN V1 ==> ~(&1 - &2 * h * x$2 pow 2 = &0)) /\
    (!x:real^2. x IN V1 ==> ~(sqrt(&2 * x$1) * ns_pv (Fp:real^2->real^1) (x$1) (x$2) = &0)) /\
    (!x:real^2. x IN V1 ==> ~((&1 - &2 * h * x$2 pow 2) * sqrt(&2 * x$1) * ns_pv (Fp:real^2->real^1) (x$1) (x$2) = &0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_profT0th; ns_profT0z; ns_profps1; ns_profps2; ns_profQs; ns_profNs;
              ns_profa; ns_profbs; ns_profE; ns_Lh] THEN
  CONJ_TAC THEN W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC (map snd asl)));;

(* ------------------------------------------------------------------------- *)
(* The chart stress T0star on the chart domain.                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_CETA_LT1 = prove
 (`!h x:real^3. &0 < h /\ h < &1 / &2 /\ x IN ns_cdom h ==> abs(ns_ceta h x) < &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM; ns_ceta; ns_qs; ns_dexp] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_LOWER) THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = ns_q h ((x:real^3)$2) (x$3)` THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q rpow (&1 / &2 - h)` ASSUME_TAC THENL [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `((x:real^3)$2 / q rpow (&1 / &2 - h)) pow 2 = x$2 pow 2 * q rpow (&2 * h - &1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV] THEN
    SUBGOAL_THEN `(q rpow (&1 / &2 - h)) pow 2 = inv(q rpow (&2 * h - &1))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RPOW_NEG; GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[real_div; REAL_INV_INV]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(x:real^3)$2 / q rpow (&1 / &2 - h)`; `&1`] REAL_LT_SQUARE_ABS) THEN
  REWRITE_TAC[REAL_ABS_NUM; REAL_POW_ONE] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_COV_SM_INV = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_SM_SCALE = prove
 (`!s (f:real^M->real) (g:real^M->real^N).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s g
     ==> smooth_map_on s (\x. f x % g x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `g:real^M->real^N`]
         SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_PF_COV_T0STAR_CDOM_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c ==> smooth_map_on (ns_cdom (ns69_h c)) (\x. ns_T0star c x)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns69_lam c`; `ns69_Xa c`; `ns69_Xb c`; `ns69_Xan c`; `ns69_Xv c`;
                `ns69_cinf c`; `ns69_cpatch c`; `ns69_p1 c`; `ns69_p2 c`; `ns69_m1 c`; `ns69_m2 c`;
                `ns69_Fp c`; `ns69_U c`; `ns69_Pi c`] NS_PF_COV_T0_SMOOTH) THEN
  ANTS_TAC THENL [UNDISCH_TAC `ns69_fixed c` THEN SIMP_TAC[ns69_fixed]; ALL_TAC] THEN
  ABBREV_TAC `h = ns69_h c` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:real^3. x IN ns_cdom h ==> &0 < ns_qs h x` ASSUME_TAC THENL
   [REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_cdom h SUBSET {x:real^3 | &0 < x$3}` ASSUME_TAC THENL
   [REWRITE_TAC[ns_cdom; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_cdom h) (\x:real^3. lift(ns_qs h x))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_QS_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (ns_cdom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM]; ALL_TAC] THEN
  REWRITE_TAC[ns_T0star] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_COV_SM_SCALE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_SM_RPOW THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_SM_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      ASM_SIMP_TAC[REAL_LT_INV_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^3. vector[ns_profT0th h (ns69_Fp c) (ns69_U c) (ns_Xc h x) (ns_ceta h x);
                       ns_profT0z h (ns69_Fp c) (ns69_U c) (ns69_Pi c) (ns_Xc h x) (ns_ceta h x)]:real^2) =
    (\w:real^2. vector[ns_profT0th h (ns69_Fp c) (ns69_U c) (w$1) (w$2);
                       ns_profT0z h (ns69_Fp c) (ns69_U c) (ns69_Pi c) (w$1) (w$2)]:real^2) o
    (\x:real^3. vector[ns_Xc h x; ns_ceta h x]:real^2)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
  ASM_REWRITE_TAC[NS_PF_COV_OPEN_POS_STRIP] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2] THEN
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN
      REWRITE_TAC[ns_Xc; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC NS_PF_COV_CETA_LT1 THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_PF_COV_SMOOTH_VECTOR2 THEN ASM_SIMP_TAC[NS_PF_CLASSES_XC_SMOOTH] THEN
    REWRITE_TAC[ns_ceta] THEN MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE];
      MATCH_MP_TAC NS_PF_COV_SM_RPOW THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MATCH_MP_TAC RPOW_POS_LT THEN ASM_SIMP_TAC[]]]);;

let NS_PF_COV_T0STAR_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. ns_T0star c (fstcart p))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)) = (\x. ns_T0star c x) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom (ns69_h c)` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; NS_PF_CLASSES_OPEN_CDOM; NS_PF_COV_T0STAR_CDOM_SMOOTH] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(fstcart:real^(3,2)finite_sum->real^3) = fstcart o (\p. p)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_FSTCART_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; SMOOTH_MAP_ON_ID]);;

(* ========================================================================= *)
(* Fragment f2: Proposition 7.6 (class part).  The signed increments          *)
(* (7.31) of a torus-independent stress Sigma in M_alpha have the box-family *)
(* class bounds with weight sqrt(zeta) and exponent alpha - 1, from the jets *)
(* of H, of the Cramer weights y = H^-1 T0star and the lower bounds (7.25),  *)
(* (7.29) packed in ns_covmat_ok: (7.33) of the paper.                       *)
(* ========================================================================= *)

(* Generic: components, constants, exponent and weight rewriting.            *)
let NS_PF_COV_ITERATED_PARTIAL_COMPONENT = prove
 (`!l s (g:real^M->real^N) k x.
     open s /\ smooth_map_on s g /\ x IN s
     ==> iterated_partial l (\y. lift(g y$k)) x = lift(iterated_partial l g x$k)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative h (iterated_partial t (\y. lift((g:real^M->real^N) y$k))) x =
                partial_derivative h (\y. lift(iterated_partial t g y$k)) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_COMPONENT THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]);;

let NS_PF_COV_WB_COMPONENT = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) k.
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\
     ns_wbound s E S lg w alpha f
     ==> ns_wbound s E S lg w alpha (\j x. lift(f j x$k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN STRIP_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `U (j:A):real^M->bool`; `(f:A->real^M->real^N) j`; `k:num`; `x:real^M`]
         NS_PF_COV_ITERATED_PARTIAL_COMPONENT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
  TRANS_TAC REAL_LE_TRANS `norm(iterated_partial l ((f:A->real^M->real^N) j) x)` THEN
  REWRITE_TAC[COMPONENT_LE_NORM] THEN ASM_SIMP_TAC[]);;

let NS_PF_COV_WB_CONST = prove
 (`!(s:A->real^M->bool) E S lg (v:real^N).
     (!j x. x IN s j ==> &1 <= S j * lg j x) /\ (!j. &0 < E j)
     ==> ns_wbound s E S lg (\j x. &1) (&0) (\j x. v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wbound; NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`norm(v:real^N)`; `0`] THEN
  REWRITE_TAC[RPOW_0; real_pow; REAL_MUL_RID] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; NORM_0; NORM_POS_LE]);;

let NS_PF_COV_WB_EXP_EQ = prove
 (`!(s:A->real^M->bool) E S lg w a b (f:A->real^M->real^N).
     ns_wbound s E S lg w a f /\ a = b ==> ns_wbound s E S lg w b f`,
  MESON_TAC[]);;

let NS_PF_COV_WB_WEIGHT_EQ = prove
 (`!(s:A->real^M->bool) E S lg w w' a (f:A->real^M->real^N).
     (!j x. x IN s j ==> w j x = w' j x) /\ ns_wbound s E S lg w a f
     ==> ns_wbound s E S lg w' a f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN STRIP_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w':A->real^M->real) g x = w g x` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

(* The increment as a combination of the class pieces.                      *)
let NS_PF_COV_INCR_FORM = prove
 (`!(H:real^2^2) (Tv:real^2) (Sv:real^2).
     ~(ns_det2 H = &0) /\ &0 < ns_cramer H Tv$1 /\ &0 < ns_cramer H Tv$2
     ==> ns_incr H Tv Sv =
         drop(lift((&1 / &2 * ns_cramer H Tv$1 rpow --(&1 / &2)) *
                   (inv(ns_det2 H) * (Sv$1 * H$2$2 - H$1$2 * Sv$2)))) % basis 1 +
         drop(lift((&1 / &2 * ns_cramer H Tv$2 rpow --(&1 / &2)) *
                   (inv(ns_det2 H) * (H$1$1 * Sv$2 - Sv$1 * H$2$1)))) % basis 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. &0 < y ==> y rpow --(&1 / &2) = inv(sqrt y)` (fun th -> ASM_SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_NEG] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RPOW_SQRT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_cramer (H:real^2^2) Tv$1) /\ &0 < sqrt(ns_cramer H Tv$2)`
  MP_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[ns_incr; ns_ampl; VECTOR_2] THEN
  SPEC_TAC(`sqrt(ns_cramer (H:real^2^2) Tv$1)`, `s1:real`) THEN
  SPEC_TAC(`sqrt(ns_cramer (H:real^2^2) Tv$2)`, `s2:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LIFT_DROP; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; ns_cramer] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_ADD_LID; REAL_MUL_RID] THEN
  CONJ_TAC THEN REWRITE_TAC[real_div; REAL_INV_MUL] THEN CONV_TAC REAL_RING);;

(* Two real^1 components with the same class give the real^2 vector.        *)
let NS_PF_COV_WB_VECTOR2 = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w a (f1:A->real^M->real^1) f2.
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f1 j) /\ smooth_map_on (U j) (f2 j)) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     ns_wbound s E S lg w a f1 /\ ns_wbound s E S lg w a f2
     ==> ns_wbound s E S lg w a (\j x. drop(f1 j x) % basis 1 + drop(f2 j x) % basis 2:real^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k (f:A->real^M->real^1).
       (!j. smooth_map_on (U j) (f j)) /\ ns_wbound s E S lg w a f
       ==> ns_wbound s E S lg w a (\j x. drop(f j x) % basis k:real^2) /\
           (!j. smooth_map_on (U j) (\x. drop(f j x) % basis k:real^2))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                     `lg:A->real^M->real`; `w:A->real^M->real`; `\j:A x:real^M. &1`; `a:real`; `&0`;
                     `f:A->real^M->real^1`; `\j:A x:real^M. basis k:real^2`] NS_PF_CLASSES_WB_DROPMUL) THEN
      REWRITE_TAC[REAL_MUL_RID; REAL_ADD_RID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[REAL_POS; SMOOTH_MAP_ON_CONST] THEN
      MATCH_MP_TAC NS_PF_COV_WB_CONST THEN ASM_SIMP_TAC[];
      GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `U:A->real^M->bool` THEN
  ASM_SIMP_TAC[ETA_AX]);;

(* The recursive smoothness tactic with inverses.                            *)
let NS_PF_COV_SMOOTH_TAC2 ths =
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NS_PF_COV_SM_CONST])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_ADD THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_SUB THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_MUL THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_DIV THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_NEG THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_INV THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_POW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_RPOW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_COV_SM_SQRT THEN REPEAT CONJ_TAC THEN tac)) g in
  tac;;

(* One component of the increment: (1/2) y^(-1/2) d^(-1) N.                 *)
let NS_PF_COV_INCR_COMP = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w beta
    (y:A->real^M->real) (d:A->real^M->real) (N:A->real^M->real) c1 c2.
     &0 < c1 /\ &0 < c2 /\
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (\x. lift(y j x)) /\
          smooth_map_on (U j) (\x. lift(d j x)) /\ smooth_map_on (U j) (\x. lift(N j x)) /\
          (!x. x IN U j ==> &0 < y j x /\ ~(d j x = &0))) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 < w j x) /\ (!j. &0 < E j) /\
     (!j x. x IN s j ==> c1 * w j x <= y j x /\ c2 <= (S j * lg j x) pow 1 * abs(d j x)) /\
     ns_wbound s E S lg w (&0) (\j x. lift(y j x)) /\
     ns_wbound s E S lg (\j x. &1) (&0) (\j x. lift(d j x)) /\
     ns_wbound s E S lg w beta (\j x. lift(N j x))
     ==> ns_wbound s E S lg (\j x. w j x rpow --(&1 / &2) * w j x) beta
           (\j x. lift((&1 / &2 * y j x rpow --(&1 / &2)) * (inv(d j x) * N j x))) /\
         (!j. smooth_map_on (U j) (\x. lift((&1 / &2 * y j x rpow --(&1 / &2)) * (inv(d j x) * N j x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "dom")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "low")
   (CONJUNCTS_THEN2 (LABEL_TAC "wy") (CONJUNCTS_THEN2 (LABEL_TAC "wd") (LABEL_TAC "wN"))))))))) THEN
  SUBGOAL_THEN
   `!j:A. open ((U:A->real^M->bool) j) /\ (s:A->real^M->bool) j SUBSET U j /\
          smooth_map_on (U j) (\x:real^M. lift((y:A->real^M->real) j x rpow --(&1 / &2))) /\
          smooth_map_on (U j) (\x:real^M. lift(&1 / &2 * y j x rpow --(&1 / &2))) /\
          smooth_map_on (U j) (\x:real^M. lift(inv((d:A->real^M->real) j x))) /\
          smooth_map_on (U j) (\x:real^M. lift(inv(d j x) * (N:A->real^M->real) j x)) /\
          smooth_map_on (U j) (\x. lift((&1 / &2 * y j x rpow --(&1 / &2)) * (inv(d j x) * N j x))) /\
          smooth_map_on (U j) (\x. lift(y j x)) /\ smooth_map_on (U j) (\x. lift(d j x)) /\
          smooth_map_on (U j) (\x. lift(N j x)) /\
          (!x. x IN U j ==> &0 < y j x /\ ~(d j x = &0))`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `j:A` THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN STRIP_TAC THEN
    SUBGOAL_THEN `(!x:real^M. x IN U (j:A) ==> &0 < (y:A->real^M->real) j x) /\
                  (!x:real^M. x IN U (j:A) ==> ~((d:A->real^M->real) j x = &0))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC2 (map snd asl));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:A->real^M->bool) E S lg (\j x. w j x rpow --(&1 / &2)) (&0)
      (\j x. lift(&1 / &2 * (y:A->real^M->real) j x rpow --(&1 / &2)))`
  (LABEL_TAC "wyr") THENL
   [REWRITE_TAC[LIFT_CMUL] THEN
    MATCH_MP_TAC NS_PF_COV_WB_EXP_EQ THEN EXISTS_TAC `&0 + &0` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_WB_CMUL THEN EXISTS_TAC `U:A->real^M->bool` THEN
    EXISTS_TAC `&1 / &2` THEN REWRITE_TAC[RPOW_0] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "dom" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^M) IN (s:A->real^M->bool) j`))) THEN
      SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE];
      USE_THEN "E" ACCEPT_TAC;
      REAL_ARITH_TAC;
      MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                     `lg:A->real^M->real`; `w:A->real^M->real`; `--(&1 / &2)`;
                     `\j x. lift((y:A->real^M->real) j x)`; `c1:real`; `0`] NS_PF_COV_WB_RPOW) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID] THEN REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC;
        REAL_ARITH_TAC;
        ASM_REWRITE_TAC[];
        X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
        USE_THEN "dom" ACCEPT_TAC;
        USE_THEN "E" ACCEPT_TAC;
        USE_THEN "low" (fun th -> SIMP_TAC[th]);
        USE_THEN "wy" ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:A->real^M->bool) E S lg (\j x. &1) (&0)
      (\j x. lift(inv((d:A->real^M->real) j x)))`
  (LABEL_TAC "wid") THENL
   [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `\j:A x:real^M. &1`;
                   `\j x. lift((d:A->real^M->real) j x)`; `c2:real`; `1`] NS_PF_COV_WB_INV) THEN
    REWRITE_TAC[LIFT_DROP; REAL_INV_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_LT_01] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
      USE_THEN "dom" (fun th -> MESON_TAC[th]);
      USE_THEN "E" ACCEPT_TAC;
      USE_THEN "low" (fun th -> SIMP_TAC[th]);
      USE_THEN "wd" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:A->real^M->bool) E S lg w beta
      (\j x. lift(inv((d:A->real^M->real) j x) * (N:A->real^M->real) j x))`
  (LABEL_TAC "wq") THENL
   [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `\j:A x:real^M. &1`; `w:A->real^M->real`; `&0`; `beta:real`;
                   `\j x. lift(inv((d:A->real^M->real) j x))`; `\j x. lift((N:A->real^M->real) j x)`]
                  NS_PF_CLASSES_WB_DROPMUL) THEN
    REWRITE_TAC[LIFT_DROP; LIFT_CMUL; REAL_MUL_LID; REAL_ADD_LID; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "dom" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^M) IN (s:A->real^M->bool) j`))) THEN
      REAL_ARITH_TAC;
      USE_THEN "E" ACCEPT_TAC;
      USE_THEN "wid" ACCEPT_TAC;
      USE_THEN "wN" ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC; X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                 `lg:A->real^M->real`; `\j:A x:real^M. w j x rpow --(&1 / &2)`; `w:A->real^M->real`;
                 `&0`; `beta:real`;
                 `\j x. lift(&1 / &2 * (y:A->real^M->real) j x rpow --(&1 / &2))`;
                 `\j x. lift(inv((d:A->real^M->real) j x) * (N:A->real^M->real) j x)`]
                NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[LIFT_DROP; DROP_CMUL; LIFT_CMUL; REAL_ADD_LID; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[LIFT_CMUL];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "dom" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^M) IN (s:A->real^M->bool) j`))) THEN
    SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE];
    USE_THEN "E" ACCEPT_TAC;
    USE_THEN "wyr" (MP_TAC o REWRITE_RULE[LIFT_CMUL]) THEN REWRITE_TAC[];
    USE_THEN "wq" (MP_TAC o REWRITE_RULE[LIFT_CMUL]) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Generic increment class: jets of H (weight 1) and of y = H^-1 T (weight   *)
(* w), lower bounds y_k >= c1 w and |det H| >= c2 / (S lg), a source Sv of   *)
(* weight w and exponent beta: the increment has weight sqrt(w), exponent    *)
(* beta.  (7.33) of the paper.                                               *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_INCR_CLASS = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w beta
    (H:A->real^M->real^2^2) (Tf:A->real^M->real^2) (Sv:A->real^M->real^2) c1 c2.
     &0 < c1 /\ &0 < c2 /\
     (!j. open (U j) /\ s j SUBSET U j /\
          (!a b. smooth_map_on (U j) (\x. lift(H j x$a$b))) /\
          smooth_map_on (U j) (Tf j) /\ smooth_map_on (U j) (Sv j) /\
          (!x. x IN U j ==> ~(ns_det2 (H j x) = &0) /\ &0 < ns_cramer (H j x) (Tf j x)$1 /\
                            &0 < ns_cramer (H j x) (Tf j x)$2)) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 < w j x) /\ (!j. &0 < E j) /\
     (!j x. x IN s j ==> c1 * w j x <= ns_cramer (H j x) (Tf j x)$1 /\
                         c1 * w j x <= ns_cramer (H j x) (Tf j x)$2 /\
                         c2 <= (S j * lg j x) pow 1 * abs(ns_det2 (H j x))) /\
     ns_wbound s E S lg (\j x. &1) (&0)
       (\j x. vector[H j x$1$1; H j x$1$2; H j x$2$1; H j x$2$2]:real^4) /\
     ns_wbound s E S lg w (&0) (\j x. ns_cramer (H j x) (Tf j x)) /\
     ns_wbound s E S lg w beta Sv
     ==> ns_wbound s E S lg (\j x. sqrt(w j x)) beta (\j x. ns_incr (H j x) (Tf j x) (Sv j x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "dom")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "low")
   (CONJUNCTS_THEN2 (LABEL_TAC "wH") (CONJUNCTS_THEN2 (LABEL_TAC "wy") (LABEL_TAC "wS"))))))))) THEN
  (* smoothness of the pieces on U j *)
  SUBGOAL_THEN
   `!j:A. open ((U:A->real^M->bool) j) /\ (s:A->real^M->bool) j SUBSET U j /\
          smooth_map_on (U j) (\x:real^M. vector[(H:A->real^M->real^2^2) j x$1$1; H j x$1$2;
                                                 H j x$2$1; H j x$2$2]:real^4) /\
          smooth_map_on (U j) (\x. ns_cramer (H j x) ((Tf:A->real^M->real^2) j x)) /\
          smooth_map_on (U j) (\x. lift(ns_cramer (H j x) (Tf j x)$1)) /\
          smooth_map_on (U j) (\x. lift(ns_cramer (H j x) (Tf j x)$2)) /\
          smooth_map_on (U j) (\x. lift(ns_det2 (H j x))) /\
          smooth_map_on (U j) ((Sv:A->real^M->real^2) j)`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `j:A` THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "hij") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nz")))))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!k. smooth_map_on (U (j:A)) (\x:real^M. lift((Tf:A->real^M->real^2) j x$k))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on (U (j:A)) (\x:real^M. lift(ns_det2 ((H:A->real^M->real^2^2) j x)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ns_det2] THEN
      MATCH_MP_TAC NS_PF_COV_SM_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:real^M. x IN U (j:A) ==> ~(ns_det2 ((H:A->real^M->real^2^2) j x) = &0)`
    ASSUME_TAC THENL [USE_THEN "nz" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_map_on (U (j:A)) (\x:real^M. lift(ns_cramer ((H:A->real^M->real^2^2) j x) (Tf j x)$1)) /\
      smooth_map_on (U (j:A)) (\x:real^M. lift(ns_cramer ((H:A->real^M->real^2^2) j x) (Tf j x)$2))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ns_cramer; VECTOR_2] THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_COV_SM_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`U (j:A):real^M->bool`;
                     `\x:real^M. vector[(H:A->real^M->real^2^2) j x$1$1; H j x$1$2; H j x$2$1; H j x$2$2]:real^4`]
                    SMOOTH_MAP_ON_COMPONENTWISE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[DIMINDEX_4; ARITH_RULE `1 <= k /\ k <= 4 <=> k = 1 \/ k = 2 \/ k = 3 \/ k = 4`] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_4];
      MP_TAC(ISPECL [`U (j:A):real^M->bool`; `\x:real^M. ns_cramer ((H:A->real^M->real^2^2) j x) (Tf j x)`]
                    SMOOTH_MAP_ON_COMPONENTWISE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the Cramer weights y_k and their inverse square roots *)
  SUBGOAL_THEN
   `!k. ns_wbound (s:A->real^M->bool) E S lg w (&0)
          (\j x. lift(ns_cramer ((H:A->real^M->real^2^2) j x) ((Tf:A->real^M->real^2) j x)$k))`
  (LABEL_TAC "yk") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `w:A->real^M->real`; `&0`;
                   `\j x. ns_cramer ((H:A->real^M->real^2^2) j x) ((Tf:A->real^M->real^2) j x)`; `k:num`]
                  NS_PF_COV_WB_COMPONENT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the determinant and its inverse *)
  SUBGOAL_THEN
   `ns_wbound (s:A->real^M->bool) E S lg (\j x. &1) (&0)
      (\j x. lift(ns_det2 ((H:A->real^M->real^2^2) j x)))`
  (LABEL_TAC "wdet") THENL
   [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `\j:A x:real^M. &1`; `\j:A x:real^M. &1`; `&0`; `&0`;
                   `\(u:real^4) (v:real^4). lift(u$1 * v$4 - u$2 * v$3)`;
                   `\j x. vector[(H:A->real^M->real^2^2) j x$1$1; H j x$1$2; H j x$2$1; H j x$2$2]:real^4`;
                   `\j x. vector[(H:A->real^M->real^2^2) j x$1$1; H j x$1$2; H j x$2$1; H j x$2$2]:real^4`]
                  NS_PF_CLASSES_WB_BILINEAR) THEN
    REWRITE_TAC[VECTOR_4; GSYM ns_det2; REAL_ADD_RID; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bilinear; linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC;
      X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
      USE_THEN "dom" (fun th -> MESON_TAC[th]);
      USE_THEN "E" ACCEPT_TAC;
      USE_THEN "wH" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the numerators of the Cramer weights of Sv and the quotients *)
  SUBGOAL_THEN
   `ns_wbound (s:A->real^M->bool) E S lg w beta
      (\j x. lift((Sv:A->real^M->real^2) j x$1 * (H:A->real^M->real^2^2) j x$2$2 - H j x$1$2 * Sv j x$2)) /\
    ns_wbound (s:A->real^M->bool) E S lg w beta
      (\j x. lift((H:A->real^M->real^2^2) j x$1$1 * (Sv:A->real^M->real^2) j x$2 - Sv j x$1 * H j x$2$1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                     `lg:A->real^M->real`; `\j:A x:real^M. &1`; `w:A->real^M->real`; `&0`; `beta:real`;
                     `\(u:real^4) (v:real^2). lift(v$1 * u$4 - u$2 * v$2)`;
                     `\j x. vector[(H:A->real^M->real^2^2) j x$1$1; H j x$1$2; H j x$2$1; H j x$2$2]:real^4`;
                     `Sv:A->real^M->real^2`] NS_PF_CLASSES_WB_BILINEAR);
      MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                     `lg:A->real^M->real`; `\j:A x:real^M. &1`; `w:A->real^M->real`; `&0`; `beta:real`;
                     `\(u:real^4) (v:real^2). lift(u$1 * v$2 - v$1 * u$3)`;
                     `\j x. vector[(H:A->real^M->real^2^2) j x$1$1; H j x$1$2; H j x$2$1; H j x$2$2]:real^4`;
                     `Sv:A->real^M->real^2`] NS_PF_CLASSES_WB_BILINEAR)] THEN
    REWRITE_TAC[VECTOR_4; REAL_MUL_LID; REAL_ADD_LID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REAL_POS] THEN
    (REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bilinear; linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC;
      X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "dom" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^M) IN (s:A->real^M->bool) j`))) THEN
      REAL_ARITH_TAC;
      USE_THEN "E" ACCEPT_TAC;
      USE_THEN "wH" ACCEPT_TAC;
      USE_THEN "wS" ACCEPT_TAC]);
    ALL_TAC] THEN
  (* the two components by NS_PF_COV_INCR_COMP *)
  SUBGOAL_THEN
   `!k. k = 1 \/ k = 2
        ==> !x:real^M j:A. x IN U j ==> &0 < ns_cramer ((H:A->real^M->real^2^2) j x) ((Tf:A->real^M->real^2) j x)$k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                 `lg:A->real^M->real`; `w:A->real^M->real`; `beta:real`;
                 `\j x. ns_cramer ((H:A->real^M->real^2^2) j x) ((Tf:A->real^M->real^2) j x)$1`;
                 `\j x. ns_det2 ((H:A->real^M->real^2^2) j x)`;
                 `\j x. (Sv:A->real^M->real^2) j x$1 * (H:A->real^M->real^2^2) j x$2$2 - H j x$1$2 * Sv j x$2`;
                 `c1:real`; `c2:real`] NS_PF_COV_INCR_COMP) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                 `lg:A->real^M->real`; `w:A->real^M->real`; `beta:real`;
                 `\j x. ns_cramer ((H:A->real^M->real^2^2) j x) ((Tf:A->real^M->real^2) j x)$2`;
                 `\j x. ns_det2 ((H:A->real^M->real^2^2) j x)`;
                 `\j x. (H:A->real^M->real^2^2) j x$1$1 * (Sv:A->real^M->real^2) j x$2 - Sv j x$1 * H j x$2$1`;
                 `c1:real`; `c2:real`] NS_PF_COV_INCR_COMP) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j:A. open ((U:A->real^M->bool) j) /\ (s:A->real^M->bool) j SUBSET U j /\
          smooth_map_on (U j) (\x:real^M. lift((Sv:A->real^M->real^2) j x$1 * (H:A->real^M->real^2^2) j x$2$2 -
                                              H j x$1$2 * Sv j x$2)) /\
          smooth_map_on (U j) (\x:real^M. lift(H j x$1$1 * Sv j x$2 - Sv j x$1 * H j x$2$1))`
  (LABEL_TAC "smn") THENL
   [X_GEN_TAC `j:A` THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!k. smooth_map_on (U (j:A)) (\x:real^M. lift((Sv:A->real^M->real^2) j x$k))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    CONJ_TAC THEN W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC2 (map snd asl));
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN
      USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN USE_THEN "smn" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
      USE_THEN "dom" ACCEPT_TAC;
      USE_THEN "E" ACCEPT_TAC;
      USE_THEN "low" (fun th -> SIMP_TAC[th]);
      USE_THEN "yk" (fun th -> REWRITE_TAC[th]);
      USE_THEN "wdet" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN
      USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN USE_THEN "smn" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
      USE_THEN "dom" ACCEPT_TAC;
      USE_THEN "E" ACCEPT_TAC;
      USE_THEN "low" (fun th -> SIMP_TAC[th]);
      USE_THEN "yk" (fun th -> REWRITE_TAC[th]);
      USE_THEN "wdet" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  (* assemble the vector, fix the weight, identify the increment *)
  MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
  EXISTS_TAC `\j:A x:real^M. w j x rpow --(&1 / &2) * w j x` THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < w (j:A) (x:real^M)` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SPEC_TAC(`w (j:A) (x:real^M):real`, `z:real`) THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `z rpow --(&1 / &2) = inv(sqrt z)` SUBST1_TAC THENL
     [REWRITE_TAC[RPOW_NEG] THEN AP_TERM_TAC THEN MATCH_MP_TAC RPOW_SQRT THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt z /\ sqrt z pow 2 = z` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    UNDISCH_TAC `&0 < sqrt z` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN EXISTS_TAC `U:A->real^M->bool` THEN
  EXISTS_TAC
   `\j x. drop(lift((&1 / &2 * ns_cramer ((H:A->real^M->real^2^2) j x) ((Tf:A->real^M->real^2) j x)$1
                    rpow --(&1 / &2)) *
                   (inv(ns_det2 (H j x)) * ((Sv:A->real^M->real^2) j x$1 * H j x$2$2 - H j x$1$2 * Sv j x$2)))) %
           basis 1 +
          drop(lift((&1 / &2 * ns_cramer (H j x) (Tf j x)$2 rpow --(&1 / &2)) *
                   (inv(ns_det2 (H j x)) * (H j x$1$1 * Sv j x$2 - Sv j x$1 * H j x$2$1)))) %
           basis 2:real^2` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_PF_COV_INCR_FORM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_VECTOR2 THEN EXISTS_TAC `U:A->real^M->bool` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "dom" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^M) IN (s:A->real^M->bool) j`))) THEN
    SIMP_TAC[RPOW_POS_LT; REAL_LE_MUL; REAL_LT_IMP_LE];
    USE_THEN "E" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Proposition 7.6 (class part).                                             *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_OPEN_CSHELL = prove
 (`!c:ns69ctx. ns69_fixed c ==> open (ns_cshell c)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_cshell c =
    {p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\
         (\p. lift(ns_Xc (ns69_h c) (fstcart p))) p IN {x:real^1 | ns69_Xa c < drop x /\ drop x < ns69_Xb c}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; EXTENSION; IN_ELIM_THM; LIFT_DROP] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_XC_CONTINUOUS; NS_PF_CLASSES_OPEN_LDOM] THEN
  SUBGOAL_THEN `{x:real^1 | ns69_Xa c < drop x /\ drop x < ns69_Xb c} =
                interval(lift(ns69_Xa c), lift(ns69_Xb c))` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[OPEN_INTERVAL]);;

(* The open set where H is invertible and the Cramer weights are positive. *)
let NS_PF_COV_UOPEN = prove
 (`!(V:real^M->bool) (H:real^M->real^2^2) (Tv:real^M->real^2).
     open V /\ (!a b. smooth_map_on V (\x. lift(H x$a$b))) /\ smooth_map_on V Tv
     ==> open {x | x IN V /\ ~(ns_det2 (H x) = &0) /\ &0 < ns_cramer (H x) (Tv x)$1 /\
                   &0 < ns_cramer (H x) (Tv x)$2}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. smooth_map_on V (\x:real^M. lift((Tv:real^M->real^2) x$k))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\x:real^M. lift(ns_det2 ((H:real^M->real^2^2) x)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_det2] THEN W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC2 (map snd asl)); ALL_TAC] THEN
  ABBREV_TAC `W = {x:real^M | x IN V /\ lift(ns_det2 ((H:real^M->real^2^2) x)) IN
                                        ((:real^1) DELETE vec 0)}` THEN
  SUBGOAL_THEN `open (W:real^M->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; OPEN_DELETE; OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(W:real^M->bool) SUBSET V /\
                (!x. x IN W ==> ~(ns_det2 ((H:real^M->real^2^2) x) = &0))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DELETE; IN_UNIV] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_VEC; LIFT_DROP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. smooth_map_on W (\x:real^M. lift((H:real^M->real^2^2) x$a$b))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. smooth_map_on W (\x:real^M. lift((Tv:real^M->real^2) x$k))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W (\x:real^M. lift(ns_det2 ((H:real^M->real^2^2) x)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k = 1 \/ k = 2
        ==> (\x:real^M. lift(ns_cramer ((H:real^M->real^2^2) x) ((Tv:real^M->real^2) x)$k)) continuous_on W`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    REWRITE_TAC[ns_cramer; VECTOR_2] THEN
    W(fun (asl,w) -> NS_PF_COV_SMOOTH_TAC2 (map snd asl));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN V /\ ~(ns_det2 ((H:real^M->real^2^2) x) = &0) /\ &0 < ns_cramer (H x) ((Tv:real^M->real^2) x)$1 /\
         &0 < ns_cramer (H x) (Tv x)$2} =
    {x | x IN {x | x IN W /\ (\x:real^M. lift(ns_cramer (H x) (Tv x)$1)) x IN {y:real^1 | &0 < drop y}} /\
         (\x:real^M. lift(ns_cramer (H x) (Tv x)$2)) x IN {y:real^1 | &0 < drop y}}`
  SUBST1_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE; IN_UNIV; LIFT_DROP] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_VEC; LIFT_DROP] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN REWRITE_TAC[OPEN_DROP_POSITIVE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^M->bool` THEN
    ASM_SIMP_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_SIMP_TAC[OPEN_DROP_POSITIVE]]);;

let NS_PF_COV_SV_CLASS = prove
 (`!(c:ns69ctx) n0 alpha (Sg:num->real^(3,2)finite_sum->real^2) (s:num#(int#int#int)->real^(3,2)finite_sum->bool).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha Sg /\
     (!na p. p IN s na ==> n0 <= FST na /\ p IN ns_cshell c)
     ==> ns_wbound s (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
                   (\na. ns_shellw c) (alpha - &1)
                   (\na p. inv(ns_beps (ns69_h c) (FST na)) % Sg (FST na) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_mcls c n0 alpha (Sg:num->real^(3,2)finite_sum->real^2)` THEN
  REWRITE_TAC[ns_mcls] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXP_EQ THEN EXISTS_TAC `alpha + --(&1)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_CMUL THEN
  EXISTS_TAC `\na:num#(int#int#int). if n0 <= FST na then ns_ldom (ns69_h c) else {}` THEN
  EXISTS_TAC `&1` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `na:num#(int#int#int)` THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; REAL_ARITH `h < &1 / &100 ==> h < &1 / &2`] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[NS_PF_CLASSES_SHELL]; ASM_SIMP_TAC[ETA_AX]];
      REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; SUBSET; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`na:num#(int#int#int)`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `n0 <= FST(na:num#(int#int#int)) /\ p IN ns_cshell c` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN (s:num#(int#int#int)->real^(3,2)finite_sum->bool) na` THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC NS_PF_CLASSES_GROWTH THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    X_GEN_TAC `na:num#(int#int#int)` THEN DISCH_TAC THEN REWRITE_TAC[REAL_MUL_LID] THEN
    MP_TAC(SPECL [`ns69_h c`; `FST(na:num#(int#int#int))`] NS_PF_CLASSES_BEPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_REFL];
    MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `ns_beps (ns69_h c)`; `ns_bS`;
                   `\n:num. ns_shelld c`; `\n:num. ns_shellw c`; `alpha:real`;
                   `Sg:num->real^(3,2)finite_sum->real^2`; `s:num#(int#int#int)->real^(3,2)finite_sum->bool`;
                   `FST:num#(int#int#int)->num`] NS_PF_CLASSES_WB_REINDEX) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`na:num#(int#int#int)`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `n0 <= FST(na:num#(int#int#int)) /\ x IN ns_cshell c` MP_TAC THENL
     [UNDISCH_TAC `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)->real^(3,2)finite_sum->bool) na` THEN
      ASM_MESON_TAC[];
      SIMP_TAC[]]]);;

let NS_PROP_7_6 = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Sg:num->real^(3,2)finite_sum->real^2)
   (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2).
    ns69_setup c g us /\ ns_covmat_ok c g Hm /\ ns_mcls c (ns69g_n0 g) alpha Sg /\
    (!n p a. Sg n (ns_tshift a p) = Sg n p)
    ==> ns_wbound (\na:num#(int#int#int). {p | ns69g_n0 g <= FST na /\ p IN ns_cshell c /\
                                               ~(ns_lcut c g (FST na,SND na,T) (fstcart p) = &0)})
                  (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
                  (\na p. sqrt(ns_shellw c p)) (alpha - &1)
                  (\na p. ns_incr (Hm (FST na) (SND na) p) (ns_T0star c (fstcart p))
                                  (inv(ns_beps (ns69_h c) (FST na)) % Sg (FST na) p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN `ns69_fixed c /\ 4 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base]; ALL_TAC] THEN
  REWRITE_TAC[ns_covmat_ok] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2 (LABEL_TAC "Hsm") (CONJUNCTS_THEN2 (LABEL_TAC "wy")
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC) (LABEL_TAC "wH"))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\na:num#(int#int#int). {p:real^(3,2)finite_sum | ns69g_n0 g <= FST na /\ p IN ns_cshell c /\
                              ~(ns_lcut c g (FST na,SND na,T) (fstcart p) = &0)}`;
    `\na:num#(int#int#int). {p:real^(3,2)finite_sum | ns69g_n0 g <= FST na /\ p IN ns_cshell c /\
                              ~(ns_det2 ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (FST na) (SND na) p) = &0) /\
                              &0 < ns_cramer (Hm (FST na) (SND na) p) (ns_T0star c (fstcart p))$1 /\
                              &0 < ns_cramer (Hm (FST na) (SND na) p) (ns_T0star c (fstcart p))$2}`;
    `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`; `\na:num#(int#int#int). ns_bS (FST na)`;
    `\na:num#(int#int#int). ns_shelld c`; `\na:num#(int#int#int). ns_shellw c`; `alpha - &1`;
    `\na:num#(int#int#int) p. (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (FST na) (SND na) p`;
    `\na:num#(int#int#int) (p:real^(3,2)finite_sum). ns_T0star c (fstcart p)`;
    `\na:num#(int#int#int) p. inv(ns_beps (ns69_h c) (FST na)) % (Sg:num->real^(3,2)finite_sum->real^2) (FST na) p`;
    `c1:real`; `c2:real`] NS_PF_COV_INCR_CLASS) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `!n p. ns69g_n0 g <= n /\ p IN ns_cshell c ==> &1 <= ns_bS n * ns_shelld c p /\
                                                        &0 < ns_shellw c p /\ &1 <= ns_shelld c p /\
                                                        &1 <= sqrt(ns_bS n)`
  (LABEL_TAC "dom") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_GROWTH THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
      REWRITE_TAC[REAL_POW_ONE; REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
      REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; EXP_EQ_0] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    (* open sets, smoothness, positivity *)
    X_GEN_TAC `na:num#(int#int#int)` THEN
    ASM_CASES_TAC `ns69g_n0 g <= FST(na:num#(int#int#int))` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      REWRITE_TAC[EMPTY_GSPEC; OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; SUBSET_REFL;
                  NOT_IN_EMPTY; EMPTY_SUBSET]] THEN
    SUBGOAL_THEN `ns_cshell c SUBSET ns_ldom (ns69_h c)` ASSUME_TAC THENL
     [REWRITE_TAC[NS_PF_CLASSES_CSHELL_LDOM]; ALL_TAC] THEN
    SUBGOAL_THEN `!a b. smooth_map_on (ns_cshell c)
                   (\p. lift((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (FST na) (SND na) p$a$b))`
    ASSUME_TAC THENL [USE_THEN "Hsm" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on (ns_cshell c) (\p:real^(3,2)finite_sum. ns_T0star c (fstcart p))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_cshell c`;
                     `\p. (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (FST na) (SND na) p`;
                     `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`] NS_PF_COV_UOPEN) THEN
      ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`FST(na:num#(int#int#int))`; `SND(na:num#(int#int#int))`;
                                    `p:real^(3,2)finite_sum`] o
                    check (fun th -> can (find_term (fun t -> t = `ns_strict_cone`)) (concl th))) THEN
      ASM_REWRITE_TAC[ns_strict_cone] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`FST(na:num#(int#int#int))`; `SND(na:num#(int#int#int))`;
                                    `p:real^(3,2)finite_sum`] o
                    check (fun th -> can (find_term (fun t -> t = `ns_det2`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < c2 / ns_bS (FST(na:num#(int#int#int)))` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[ns_bS; REAL_LT_POW_2; REAL_OF_NUM_EQ] THEN
        ASM_ARITH_TAC;
        REAL_ARITH_TAC];
      GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `ns_cshell c` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
      UNDISCH_TAC `ns_mcls c (ns69g_n0 g) alpha (Sg:num->real^(3,2)finite_sum->real^2)` THEN
      REWRITE_TAC[ns_mcls] THEN ASM_SIMP_TAC[ETA_AX];
      SIMP_TAC[]];
    (* the domain *)
    MAP_EVERY X_GEN_TAC [`na:num#(int#int#int)`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "dom" (MP_TAC o SPECL [`FST(na:num#(int#int#int))`; `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    (* E *)
    ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    (* lower bounds *)
    MAP_EVERY X_GEN_TAC [`na:num#(int#int#int)`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "dom" (MP_TAC o SPECL [`FST(na:num#(int#int#int))`; `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`FST(na:num#(int#int#int))`; `SND(na:num#(int#int#int))`;
                                  `p:real^(3,2)finite_sum`] o
                  check (fun th -> can (find_term (fun t -> t = `ns_strict_cone`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`FST(na:num#(int#int#int))`; `SND(na:num#(int#int#int))`;
                                  `p:real^(3,2)finite_sum`] o
                  check (fun th -> can (find_term (fun t -> t = `ns_det2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `c1 * sqrt(ns_bS (FST(na:num#(int#int#int)))) * ns_shellw c p` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[REAL_LT_IMP_LE]] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      TRANS_TAC REAL_LE_TRANS `c1 * sqrt(ns_bS (FST(na:num#(int#int#int)))) * ns_shellw c p` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[REAL_LT_IMP_LE]] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      SUBGOAL_THEN `&0 < ns_bS (FST(na:num#(int#int#int)))` ASSUME_TAC THENL
       [REWRITE_TAC[ns_bS; REAL_LT_POW_2; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_1] THEN
      TRANS_TAC REAL_LE_TRANS `ns_bS (FST(na:num#(int#int#int))) *
                               abs(ns_det2 ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2)
                                              (FST na) (SND na) p))` THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `c2 / ns_bS (FST(na:num#(int#int#int))) <=
                     abs(ns_det2 ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (FST na) (SND na) p))` THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
        REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_REWRITE_TAC[REAL_ABS_POS]]];
    (* wH *)
    USE_THEN "wH" (MP_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN REWRITE_TAC[];
    (* wy *)
    USE_THEN "wy" (MP_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN REWRITE_TAC[ETA_AX];
    (* wS *)
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`; `Sg:num->real^(3,2)finite_sum->real^2`;
                   `\na:num#(int#int#int). {p:real^(3,2)finite_sum | ns69g_n0 g <= FST na /\ p IN ns_cshell c /\
                              ~(ns_lcut c g (FST na,SND na,T) (fstcart p) = &0)}`] NS_PF_COV_SV_CLASS) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_ARITH_TAC) THEN SIMP_TAC[];
      REWRITE_TAC[ETA_AX]]]);;

(* ========================================================================= *)
(* Fragment f3: rectangle coordinates.  Copied from the unit ns_pf_phase,    *)
(* renamed (NS_PF_COV_ for NS_PF_PHASE_): the basis (vr, vt), linearity of   *)
(* the powers of Jg, uniqueness of the rectangle coordinates under the slot  *)
(* system and their local affine form; then both coordinates and the pulse   *)
(* coordinate are smooth on the open enlarged rectangle, and are invariant   *)
(* under integer translations.                                               *)
(* ========================================================================= *)

let ns_pf_cov_ca = new_definition
 `ns_pf_cov_ca (w:real^2) = (w$1 - ns_bg * w$2) / (&1 + ns_bg pow 2)`;;

let ns_pf_cov_cb = new_definition
 `ns_pf_cov_cb (w:real^2) = (ns_bg * w$1 + w$2) / (&1 + ns_bg pow 2)`;;

(* Copied from ns_pf_labels.ml, renamed.                                      *)
let NS_PF_COV_BG = prove
 (`&0 < ns_bg /\ ns_bg < &1`,
  REWRITE_TAC[ns_bg] THEN
  MP_TAC(SPECL [`&1`; `&2`] SQRT_MONO_LT) THEN
  MP_TAC(SPECL [`&2`; `&4`] SQRT_MONO_LT) THEN
  REWRITE_TAC[SQRT_1] THEN
  SUBGOAL_THEN `sqrt(&4) = &2` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_PF_COV_JG_COMPONENTS = prove
 (`!y:real^2. (ns_Jg y)$1 = &3 * y$1 + y$2 /\ (ns_Jg y)$2 = y$1 + &5 * y$2`,
  REWRITE_TAC[ns_Jg; VECTOR_2]);;

let NS_PF_COV_JPOW_ADD = prove
 (`!i (x:real^2) y. ns_Jpow i (x + y) = ns_Jpow i x + ns_Jpow i y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_COV_JG_COMPONENTS;
              VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_COV_JPOW_CMUL = prove
 (`!i c (x:real^2). ns_Jpow i (c % x) = c % ns_Jpow i x`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_COV_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_COV_JPOW_LINEAR = prove
 (`!i. linear(ns_Jpow i)`,
  REWRITE_TAC[linear; NS_PF_COV_JPOW_ADD; NS_PF_COV_JPOW_CMUL]);;

let NS_PF_COV_JG_VT = prove
 (`ns_Jg ns_vt = ns_Tg % ns_vt`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_COV_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT; ns_vt; ns_bg; ns_Tg; VECTOR_2] THEN
  MP_TAC(SPEC `&2` SQRT_POW_2) THEN REWRITE_TAC[REAL_POS] THEN
  CONV_TAC REAL_RING);;

let NS_PF_COV_JG_CMUL = prove
 (`!c (x:real^2). ns_Jg (c % x) = c % ns_Jg x`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_COV_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_COV_JPOW_VT = prove
 (`!i. ns_Jpow i ns_vt = ns_Tg pow i % ns_vt`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow; real_pow; VECTOR_MUL_LID] THEN
  REWRITE_TAC[NS_PF_COV_JG_CMUL; NS_PF_COV_JG_VT; VECTOR_MUL_ASSOC; REAL_MUL_SYM]);;

(* Copied from ns_pf_labels.ml, renamed.                                      *)
let NS_PF_COV_JPOW_BOUND = prove
 (`!i (y:real^2) M. abs(y$1) <= M /\ abs(y$2) <= M
     ==> abs((ns_Jpow i y)$1) <= &6 pow i * M /\ abs((ns_Jpow i y)$2) <= &6 pow i * M`,
  INDUCT_TAC THENL
   [SIMP_TAC[ns_Jpow; real_pow; REAL_MUL_LID]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:real^2`; `M:real`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_Jpow; real_pow; NS_PF_COV_JG_COMPONENTS] THEN REAL_ARITH_TAC);;

let NS_PF_COV_CACB = prove
 (`!w:real^2. w = ns_pf_cov_ca w % ns_vr + ns_pf_cov_cb w % ns_vt`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                           VECTOR_MUL_COMPONENT; ns_vr; ns_vt; VECTOR_2;
                           ns_pf_cov_ca; ns_pf_cov_cb] THEN
  SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_COV_CACB_LINEAR = prove
 (`(!x y:real^2. ns_pf_cov_ca(x + y) = ns_pf_cov_ca x + ns_pf_cov_ca y) /\
   (!x y:real^2. ns_pf_cov_cb(x + y) = ns_pf_cov_cb x + ns_pf_cov_cb y) /\
   (!c x:real^2. ns_pf_cov_ca(c % x) = c * ns_pf_cov_ca x) /\
   (!c x:real^2. ns_pf_cov_cb(c % x) = c * ns_pf_cov_cb x) /\
   ns_pf_cov_ca ns_vt = &0 /\ ns_pf_cov_cb ns_vt = &1`,
  REWRITE_TAC[ns_pf_cov_ca; ns_pf_cov_cb; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              ns_vt; VECTOR_2] THEN
  SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_COV_CACB_BOUND = prove
 (`!w:real^2. abs(ns_pf_cov_ca w) <= abs(w$1) + abs(w$2) /\
              abs(ns_pf_cov_cb w) <= abs(w$1) + abs(w$2)`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_cov_ca; ns_pf_cov_cb] THEN
  MP_TAC NS_PF_COV_BG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &1 + ns_bg pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs(&1 + ns_bg pow 2) = &1 + ns_bg pow 2` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + ns_bg pow 2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `abs(ns_bg * (w:real^2)$2) <= abs(w$2) /\ abs(ns_bg * (w:real^2)$1) <= abs(w$1)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
    CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (abs((w:real^2)$1) + abs(w$2)) * ns_bg pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_PF_COV_ZVEC_SUB = prove
 (`!k k':real^2. ns_zvec k /\ ns_zvec k' ==> ns_zvec(k - k')`,
  SIMP_TAC[ns_zvec; VECTOR_SUB_COMPONENT; INTEGER_CLOSED]);;

let NS_PF_COV_RPAIR_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) xi et k.
     ns_slot_system c g /\ abs xi < &2 * ns69g_r0 g /\ abs et < &2 * ns69g_r0 g /\ ns_zvec k /\
     ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
     ns69g_cen g lab + xi % ns_vr + et % ns_vt + k
     ==> ns_rpair c g lab H = (xi, et)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_rpair] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`xi':real`; `et':real`] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `k':real^2` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN
  DISCH_THEN(MP_TAC o SPECL [`xi' - xi`; `et' - et`; `k - k':real^2`] o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    TRY(MATCH_MP_TAC NS_PF_COV_ZVEC_SUB THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi % ns_vr + et % ns_vt + k` THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi' % ns_vr + et' % ns_vt + k'` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC VECTOR_ARITH;
    REAL_ARITH_TAC]);;

let NS_PF_COV_ORECT_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2).
     H0 IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> ?e. &0 < e /\
         !y. norm(y - H0) < e
             ==> y IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                 (ns_slot_system c g
                  ==> ns_vcoord c g lab y =
                      ns_vcoord c g lab H0 +
                      ns_pf_cov_cb
                        (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                                 (y - H0)) /
                      ns_cband (ns69_h c) (ns_lband lab))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  DISCH_THEN(X_CHOOSE_THEN `xi0:real` (X_CHOOSE_THEN `et0:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `m = &2 * ns69g_r0 g - max (abs xi0) (abs et0)` THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * &6 pow d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `m / (&2 * &6 pow d)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  ABBREV_TAC `w = ns_Jpow d (y - H0:real^2)` THEN
  SUBGOAL_THEN `abs(ns_pf_cov_ca w) < m /\ abs(ns_pf_cov_cb w) < m` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((w:real^2)$1) <= &6 pow d * norm(y - H0:real^2) /\
                  abs((w:real^2)$2) <= &6 pow d * norm(y - H0:real^2)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC NS_PF_COV_JPOW_BOUND THEN
      REWRITE_TAC[COMPONENT_LE_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * &6 pow d * norm(y - H0:real^2) < m` ASSUME_TAC THENL
     [UNDISCH_TAC `norm(y - H0:real^2) < m / (&2 * &6 pow d)` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `w:real^2` NS_PF_COV_CACB_BOUND) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jpow d y = ns69g_cen g lab + (xi0 + ns_pf_cov_ca w) % ns_vr +
                              (et0 + ns_pf_cov_cb w) % ns_vt + k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `y:real^2 = H0 + (y - H0)` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NS_PF_COV_JPOW_ADD] THEN ASM_REWRITE_TAC[VECTOR_ARITH `H0 + y - H0:real^2 = y`] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [NS_PF_COV_CACB] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(xi0 + ns_pf_cov_ca w) < &2 * ns69g_r0 g /\
                abs(et0 + ns_pf_cov_cb w) < &2 * ns69g_r0 g`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`xi0 + ns_pf_cov_ca w`; `et0 + ns_pf_cov_cb w`; `k:real^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[ns_vcoord] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `y:real^2`;
                `xi0 + ns_pf_cov_ca w`; `et0 + ns_pf_cov_cb w`; `k:real^2`]
         NS_PF_COV_RPAIR_EQ) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H0:real^2`;
                `xi0:real`; `et0:real`; `k:real^2`] NS_PF_COV_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_COV_ORECT_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. open(ns_orect c g (&2 * ns69g_r0 g) lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN X_GEN_TAC `H0:real^2` THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_COV_ORECT_LOCAL) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2`) THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; SIMP_TAC[]]);;

let NS_PF_COV_OPEN_SNDCART = prove
 (`!u:real^2->bool. open u ==> open {p:real^(3,2)finite_sum | sndcart p IN u}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{p:real^(3,2)finite_sum | sndcart p IN u} = (:real^3) PCROSS u` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; PCROSS; IN_UNIV] THEN
    MESON_TAC[PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
    ASM_SIMP_TAC[OPEN_PCROSS; OPEN_UNIV]]);;

let NS_PF_COV_SMOOTH_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN]);;

(* ------------------------------------------------------------------------- *)
(* The local affine form of both rectangle coordinates, smoothness of       *)
(* xi = FST rpair, eta = SND rpair and of the pulse coordinate on the open  *)
(* enlarged rectangle, and invariance under integer translations.          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COV_RPAIR_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2).
     ns_slot_system c g /\ H0 IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> ?e. &0 < e /\
         !y. norm(y - H0) < e
             ==> y IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                 ns_rpair c g lab y =
                 (FST(ns_rpair c g lab H0) +
                  ns_pf_cov_ca (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) -
                                         ns_clev (ns69_h c) (ns_lband lab)) (y - H0)),
                  SND(ns_rpair c g lab H0) +
                  ns_pf_cov_cb (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) -
                                         ns_clev (ns69_h c) (ns_lband lab)) (y - H0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `xi0:real` (X_CHOOSE_THEN `et0:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `m = &2 * ns69g_r0 g - max (abs xi0) (abs et0)` THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * &6 pow d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `m / (&2 * &6 pow d)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  ABBREV_TAC `w = ns_Jpow d (y - H0:real^2)` THEN
  SUBGOAL_THEN `abs(ns_pf_cov_ca w) < m /\ abs(ns_pf_cov_cb w) < m` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((w:real^2)$1) <= &6 pow d * norm(y - H0:real^2) /\
                  abs((w:real^2)$2) <= &6 pow d * norm(y - H0:real^2)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC NS_PF_COV_JPOW_BOUND THEN
      REWRITE_TAC[COMPONENT_LE_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * &6 pow d * norm(y - H0:real^2) < m` ASSUME_TAC THENL
     [UNDISCH_TAC `norm(y - H0:real^2) < m / (&2 * &6 pow d)` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `w:real^2` NS_PF_COV_CACB_BOUND) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jpow d y = ns69g_cen g lab + (xi0 + ns_pf_cov_ca w) % ns_vr +
                              (et0 + ns_pf_cov_cb w) % ns_vt + k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `y:real^2 = H0 + (y - H0)` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NS_PF_COV_JPOW_ADD] THEN ASM_REWRITE_TAC[VECTOR_ARITH `H0 + y - H0:real^2 = y`] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [NS_PF_COV_CACB] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(xi0 + ns_pf_cov_ca w) < &2 * ns69g_r0 g /\
                abs(et0 + ns_pf_cov_cb w) < &2 * ns69g_r0 g`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`xi0 + ns_pf_cov_ca w`; `et0 + ns_pf_cov_cb w`; `k:real^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `y:real^2`;
                `xi0 + ns_pf_cov_ca w`; `et0 + ns_pf_cov_cb w`; `k:real^2`]
         NS_PF_COV_RPAIR_EQ) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H0:real^2`;
                `xi0:real`; `et0:real`; `k:real^2`] NS_PF_COV_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

let NS_PF_COV_LOCAL_AFFINE_SMOOTH = prove
 (`!(O:real^2->bool) (Fh:real^2->real).
     open O /\
     (!H0. H0 IN O
           ==> ?e (L:real^2->real). &0 < e /\ linear (lift o L) /\
                 !y. norm(y - H0) < e ==> y IN O /\ Fh y = Fh H0 + L(y - H0))
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN O} (\p. lift(Fh(sndcart p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN
  ASM_SIMP_TAC[NS_PF_COV_OPEN_SNDCART] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(p:real^(3,2)finite_sum)`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` (X_CHOOSE_THEN `L:real^2->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN ball(sndcart(p:real^(3,2)finite_sum),e)}` THEN
  SIMP_TAC[NS_PF_COV_OPEN_SNDCART; OPEN_BALL] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL] THEN
  SUBGOAL_THEN `!q:real^(3,2)finite_sum. sndcart q IN ball(sndcart(p:real^(3,2)finite_sum),e) ==> norm(sndcart q - sndcart p) < e`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN REWRITE_TAC[GSYM dist]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\q:real^(3,2)finite_sum. lift((Fh:real^2->real)(sndcart(p:real^(3,2)finite_sum)) -
                                            L(sndcart p)) + (lift o L) (sndcart q)` THEN
  SIMP_TAC[NS_PF_COV_OPEN_SNDCART; OPEN_BALL] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)` o
                  check (fun th -> is_forall(concl th) &&
                                   can (find_term (fun t -> t = `L:real^2->real`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `(L:real^2->real)(sndcart(q:real^(3,2)finite_sum) - sndcart(p:real^(3,2)finite_sum)) = L(sndcart q) - L(sndcart p)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`lift o (L:real^2->real)`; `sndcart(q:real^(3,2)finite_sum)`; `sndcart(p:real^(3,2)finite_sum)`]
                    LINEAR_SUB) THEN
      ASM_REWRITE_TAC[o_THM; GSYM LIFT_SUB; LIFT_EQ];
      REWRITE_TAC[o_THM; GSYM LIFT_ADD; LIFT_EQ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  SIMP_TAC[NS_PF_COV_OPEN_SNDCART; OPEN_BALL; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_COV_SMOOTH_LINEAR THEN
  SIMP_TAC[NS_PF_COV_OPEN_SNDCART; OPEN_BALL] THEN
  REWRITE_TAC[ETA_AX; GSYM o_DEF] THEN MATCH_MP_TAC LINEAR_COMPOSE THEN
  ASM_REWRITE_TAC[LINEAR_SNDCART]);;

let NS_PF_COV_RPAIR_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\p. lift(FST(ns_rpair c g lab (sndcart p)))) /\
         smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\p. lift(SND(ns_rpair c g lab (sndcart p))))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`ns_orect c g (&2 * ns69g_r0 g) lab`;
                   `\H:real^2. FST(ns_rpair c g lab H)`] NS_PF_COV_LOCAL_AFFINE_SMOOTH);
    MP_TAC(ISPECL [`ns_orect c g (&2 * ns69g_r0 g) lab`;
                   `\H:real^2. SND(ns_rpair c g lab H)`] NS_PF_COV_LOCAL_AFFINE_SMOOTH)] THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[NS_PF_COV_ORECT_OPEN] THEN
  X_GEN_TAC `H0:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H0:real^2`]
         NS_PF_COV_RPAIR_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:real` THENL
   [EXISTS_TAC `\w:real^2. ns_pf_cov_ca (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) -
                                                  ns_clev (ns69_h c) (ns_lband lab)) w)`;
    EXISTS_TAC `\w:real^2. ns_pf_cov_cb (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) -
                                                  ns_clev (ns69_h c) (ns_lband lab)) w)`] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[linear; o_THM; NS_PF_COV_JPOW_ADD; NS_PF_COV_JPOW_CMUL; NS_PF_COV_CACB_LINEAR;
              LIFT_ADD; LIFT_CMUL]);;

let NS_PF_COV_VCOORD_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\p. lift(ns_vcoord c g lab (sndcart p)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_vcoord; real_div] THEN
  MATCH_MP_TAC NS_PF_COV_SM_MUL THEN
  SIMP_TAC[NS_PF_COV_OPEN_SNDCART; NS_PF_COV_ORECT_OPEN; NS_PF_COV_SM_CONST] THEN
  MATCH_MP_TAC NS_PF_COV_SM_ADD THEN
  SIMP_TAC[NS_PF_COV_OPEN_SNDCART; NS_PF_COV_ORECT_OPEN; NS_PF_COV_SM_CONST] THEN
  ASM_SIMP_TAC[NS_PF_COV_RPAIR_SMOOTH]);;

(* Integer translations of the torus variable.                              *)
let NS_PF_COV_RPAIR_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) a.
     ns_zvec a ==> ns_rpair c g lab (H + a) = ns_rpair c g lab H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rpair] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `pr:real#real` THEN
  REWRITE_TAC[NS_PF_COV_JPOW_ADD] THEN
  ABBREV_TAC `b = ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) (a:real^2)` THEN
  SUBGOAL_THEN `ns_zvec (b:real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN MATCH_MP_TAC NS_PF_CLASSES_ZVEC_JPOW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `k - b:real^2` THEN ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H + b =
                 ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + k` THEN VECTOR_ARITH_TAC;
    EXISTS_TAC `k + b:real^2` THEN ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + k` THEN VECTOR_ARITH_TAC]);;

let NS_PF_COV_ORECT_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) w lab (H:real^2) a.
     ns_zvec a ==> (H + a IN ns_orect c g w lab <=> H IN ns_orect c g w lab)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM; NS_PF_COV_JPOW_ADD] THEN
  ABBREV_TAC `b = ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) (a:real^2)` THEN
  SUBGOAL_THEN `ns_zvec (b:real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN MATCH_MP_TAC NS_PF_CLASSES_ZVEC_JPOW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`; `k - b:real^2`] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H + b =
                 ns69g_cen g lab + xi % ns_vr + et % ns_vt + k` THEN VECTOR_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`; `k + b:real^2`] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi % ns_vr + et % ns_vt + k` THEN VECTOR_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f4: support of cut wave amplitudes.  Accessors for the clauses  *)
(* of ns_wcls_cut (robust to added conjuncts), the slow support inside the  *)
(* doubled box, the cut domain inside the doubled-box label domain,         *)
(* periodicity of the cut domain, and vanishing of a cut amplitude on a     *)
(* neighbourhood of every chart point off the cut domain.                    *)
(* ========================================================================= *)

let NS_PF_COV_CUT_ACCESS = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns_wcls_cut c g P alpha a
     ==> ns_wcls c g P alpha a /\
         (!lab. lab IN ns_labels c g
                ==> smooth_map_on (ns_ldom (ns69_h c)) (a lab) /\ ns_zper (a lab) /\
                    (!p. ~(p IN ns_Omcut c g lab) /\
                         (!k. ns_zvec k ==> ~(ns_tshift k p IN ns_Omcut c g lab))
                         ==> a lab p = vec 0))`,
  REWRITE_TAC[ns_wcls_cut] THEN MESON_TAC[]);;

let NS_PF_COV_WCLS_ACCESS = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns_wcls c g P alpha a
     ==> (!lab. lab IN ns_labels c g
                ==> smooth_map_on (ns_Edom c g lab) (a lab) /\
                    (!p. p IN ns_Ecl c g lab /\ ~(p IN ns_Om c g lab) ==> a lab p = vec 0)) /\
         ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) alpha a`,
  REWRITE_TAC[ns_wcls] THEN MESON_TAC[]);;

let NS_PF_COV_CLOSED_SBOX = prove
 (`!K n (a:int#int#int). closed (ns_sbox K n a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_sbox] THEN
  SUBGOAL_THEN
   `{x:real^3 | !j. 1 <= j /\ j <= 3 ==> abs(x$j - ns_gridpt n a$j) <= K * ns_mesh n} =
    INTERS {{x:real^3 | abs(x$j - ns_gridpt n a$j) <= K * ns_mesh n} | j IN 1..3}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_NUMSEG] THEN MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_INTERS THEN REWRITE_TAC[FORALL_IN_GSPEC; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:real^3 | abs(x$j - ns_gridpt n a$j) <= K * ns_mesh n} =
    {x | x$j <= ns_gridpt n a$j + K * ns_mesh n} INTER {x | x$j >= ns_gridpt n a$j - K * ns_mesh n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_ge] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_INTER THEN
  REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]);;

let NS_PF_COV_KSTAR_SBOX = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slow_partition (ns69g_sm g)
     ==> ns_Kstar c g lab SUBSET ns_sbox (&2) (ns_lband lab) (ns_lbox lab)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Kstar] THEN MATCH_MP_TAC CLOSURE_MINIMAL THEN
  REWRITE_TAC[NS_PF_COV_CLOSED_SBOX; SUBSET; IN_ELIM_THM; ns_lcut; REAL_ENTIRE; DE_MORGAN_THM] THEN
  UNDISCH_TAC `ns_slow_partition (ns69g_sm g)` THEN REWRITE_TAC[ns_slow_partition] THEN
  MESON_TAC[]);;

let NS_PF_COV_OMCUT_DOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     ns_slot_system c g /\ ns_slow_partition (ns69g_sm g) /\ p IN ns_Omcut c g lab
     ==> p IN ns_ldom (ns69_h c) /\ p IN ns_Ecl c g lab /\
         sndcart p IN ns_rect c g (ns69g_r0 g) lab /\ fstcart p IN ns_Kstar c g lab /\
         fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
         &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
         ns69_Xa c <= ns_Xc (ns69_h c) (fstcart p) /\ ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[NS_PF_COV_KSTAR_SBOX; SUBSET]; MATCH_MP_TAC NS_PF_CLASSES_VCOORD THEN ASM_REWRITE_TAC[]]);;

(* Periodicity of the label domains in the torus slot.                      *)
let NS_PF_COV_RECT_SHIFT_IFF = prove
 (`!(c:ns69ctx) (g:ns69geo) w lab (H:real^2) a.
     ns_zvec a ==> (H + a IN ns_rect c g w lab <=> H IN ns_rect c g w lab)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `H:real^2 = (H + a) - a` SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[NS_PF_CLASSES_RECT_SHIFT];
    ASM_MESON_TAC[NS_PF_CLASSES_RECT_SHIFT]]);;

let NS_PF_COV_VCOORD_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) a.
     ns_zvec a ==> ns_vcoord c g lab (H + a) = ns_vcoord c g lab H`,
  SIMP_TAC[ns_vcoord; NS_PF_COV_RPAIR_SHIFT]);;

let NS_PF_COV_OMCUT_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (p:real^(3,2)finite_sum) a.
     ns_zvec a ==> (ns_tshift a p IN ns_Omcut c g lab <=> p IN ns_Omcut c g lab)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; ns_ldom; IN_ELIM_THM; ns_tshift;
              FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_SIMP_TAC[NS_PF_COV_RECT_SHIFT_IFF; NS_PF_COV_RPAIR_SHIFT; NS_PF_COV_VCOORD_SHIFT]);;

(* A cut amplitude vanishes on a neighbourhood of every chart point off the  *)
(* cut domain (the cut domain is relatively closed in the chart domain).    *)
let NS_PF_COV_CUT_ZERO_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p.
     ns69_fixed c /\ ns_slot_system c g /\ ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\
     p IN ns_ldom (ns69_h c) /\ ~(p IN ns_Omcut c g lab)
     ==> ?V. open V /\ p IN V /\ (!q. q IN V ==> a lab q = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. ~(q IN ns_Omcut c g lab) ==> (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab q = vec 0`
  (LABEL_TAC "zoff") THENL
   [X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_SIMP_TAC[NS_PF_COV_OMCUT_SHIFT];
    ALL_TAC] THEN
  ASM_CASES_TAC `sndcart(p:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab /\
                 fstcart p IN ns_Kstar c g lab` THENL
   [ALL_TAC;
    EXISTS_TAC `{q:real^(3,2)finite_sum | ~(sndcart q IN ns_rect c g (ns69g_r0 g) lab /\
                                           fstcart q IN ns_Kstar c g lab)}` THEN
    ASM_REWRITE_TAC[NS_PF_CLASSES_OPEN_OFFSUPP; IN_ELIM_THM] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN USE_THEN "zoff" MATCH_MP_TAC THEN
    REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `W = {q:real^(3,2)finite_sum | q IN ns_ldom (ns69_h c) /\
                                            sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
  SUBGOAL_THEN `open (W:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    SUBGOAL_THEN `{q:real^(3,2)finite_sum | q IN ns_ldom (ns69_h c) /\
                                            sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab} =
                  ns_ldom (ns69_h c) INTER {q | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; NS_PF_COV_OPEN_SNDCART; NS_PF_COV_ORECT_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[NS_PF_CLASSES_RECT_ORECT; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\q:real^(3,2)finite_sum. lift(ns_Xc (ns69_h c) (fstcart q))) continuous_on W /\
    (\q:real^(3,2)finite_sum. lift(FST(ns_rpair c g lab (sndcart q)))) continuous_on W /\
    (\q:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)) continuous_on W`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_XC_CONTINUOUS] THEN EXPAND_TAC "W" THEN SET_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
      CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "W" THEN SET_TAC[]] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[NS_PF_COV_RPAIR_SMOOTH];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
      CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "W" THEN SET_TAC[]] THEN
      SUBGOAL_THEN `(\q:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)) =
                    (\q. inv(ns_Ls c g lab) % lift(ns_vcoord c g lab (sndcart q)))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; LIFT_EQ; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[NS_PF_COV_VCOORD_SMOOTH]];
    ALL_TAC] THEN
  EXISTS_TAC
   `{q:real^(3,2)finite_sum | q IN W /\
       lift(ns_Xc (ns69_h c) (fstcart q)) IN ((:real^1) DIFF interval[lift(ns69_Xa c),lift(ns69_Xb c)])} UNION
    {q:real^(3,2)finite_sum | q IN W /\
       lift(FST(ns_rpair c g lab (sndcart q))) IN
         ((:real^1) DIFF closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))} UNION
    {q:real^(3,2)finite_sum | q IN W /\
       lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab) IN
         ((:real^1) DIFF closure (IMAGE lift {s:real | ~(ns69g_psi g s = &0)}))}` THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC OPEN_UNION THEN CONJ_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_REWRITE_TAC[GSYM closed; CLOSED_INTERVAL; CLOSED_CLOSURE];
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_INTERVAL_1; LIFT_DROP] THEN
    UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_Omcut c g lab)` THEN
    REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT;
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_INTERVAL_1; LIFT_DROP] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN USE_THEN "zoff" MATCH_MP_TAC THEN
    REWRITE_TAC[ns_Omcut; ns_Om; IN_ELIM_THM] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC TAUT]);;

(* ========================================================================= *)
(* Fragment f5: generic class tools for Lemma 7.7 -- restriction and zero   *)
(* extension of weighted bounds, subtraction, complex constants; the curl   *)
(* potential (7.38) as a combination of the multipliers n_a / |n|^2.        *)
(* ========================================================================= *)

let NS_PF_COV_WB_SUBSET = prove
 (`!(s:A->real^M->bool) s' E S lg w a (f:A->real^M->real^N).
     (!j x. x IN s' j ==> x IN s j) /\ ns_wbound s E S lg w a f ==> ns_wbound s' E S lg w a f`,
  REWRITE_TAC[ns_wbound] THEN MESON_TAC[]);;

let NS_PF_COV_WB_EXTEND_ZERO = prove
 (`!(s:A->real^M->bool) s1 E S lg w a (f:A->real^M->real^N).
     ns_wbound s1 E S lg w a f /\
     (!j x. x IN s j /\ ~(x IN s1 j) ==> !l. iterated_partial l (f j) x = vec 0) /\
     (!j x. x IN s j ==> &0 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j)
     ==> ns_wbound s E S lg w a f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN STRIP_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
  MAP_EVERY EXISTS_TAC [`abs C`; `b:num`] THEN MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= E (j:A) rpow a * (S j * lg j (x:real^M)) pow b * w j x` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_POW_LE];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:real^M) IN s1 (j:A)` THENL
   [TRANS_TAC REAL_LE_TRANS `C * E (j:A) rpow a * (S j * lg j (x:real^M)) pow b * w j x` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let NS_PF_COV_WB_SUB = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) g.
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j) /\ smooth_map_on (U j) (g j)) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     ns_wbound s E S lg w alpha f /\ ns_wbound s E S lg w alpha g
     ==> ns_wbound s E S lg w alpha (\j x. f j x - g j x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VECTOR_ARITH `x - y:real^N = x + --(&1) % y`] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `U:A->real^M->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:A`) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXP_EQ THEN EXISTS_TAC `alpha + &0` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_CMUL THEN EXISTS_TAC `U:A->real^M->bool` THEN EXISTS_TAC `&1` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_0] THEN REAL_ARITH_TAC);;

(* Multiplication by a constant complex number of modulus one or less.      *)
let NS_PF_COV_WB_CCONST = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha (z:complex) (f:A->real^M->complex).
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     ns_wbound s E S lg w alpha f
     ==> ns_wbound s E S lg w alpha (\j x. z * f j x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                 `lg:A->real^M->real`; `\j:A x:real^M. &1`; `w:A->real^M->real`; `&0`; `alpha:real`;
                 `\j:A x:real^M. z:complex`; `f:A->real^M->complex`] NS_PF_CLASSES_WB_CMULT) THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_ADD_LID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REAL_POS; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_COV_WB_CONST THEN ASM_SIMP_TAC[]);;

(* The curl potential (7.38) as a combination of n_a / |n|^2 and t_b.       *)
let NS_PF_COV_CURLPOT_FORM = prove
 (`!kk (n:real^3) (t:num->complex).
     ns_curlpot kk n t 1 =
       inv(kk) % (ii * ((n$2 / (n dot n)) % t 3 - (n$3 / (n dot n)) % t 2)) /\
     ns_curlpot kk n t 2 =
       inv(kk) % (ii * ((n$3 / (n dot n)) % t 1 - (n$1 / (n dot n)) % t 3)) /\
     ns_curlpot kk n t 3 =
       inv(kk) % (ii * ((n$1 / (n dot n)) % t 2 - (n$2 / (n dot n)) % t 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_curlpot; ns_ccross; ARITH_EQ] THEN
  REWRITE_TAC[COMPLEX_CMUL; complex_div; CX_DIV; CX_INV; CX_MUL; COMPLEX_INV_MUL] THEN
  SPEC_TAC(`inv(Cx kk)`, `u:complex`) THEN SPEC_TAC(`inv(Cx((n:real^3) dot n))`, `v:complex`) THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Fragment f6: Lemma 7.7, the curl potential C = i n x t / (k m |n|^2), at *)
(* a fixed geometry where the phase normal is smooth, bounded below and has *)
(* polynomial jets on the doubled-box label domain (the content of the      *)
(* strong Lemma 7.1, collected in ns_pf_cov_nctx).                           *)
(* ========================================================================= *)

let ns_pf_cov_nctx = new_definition
 `ns_pf_cov_nctx (c:ns69ctx) (g:ns69geo) us c0 <=>
    &0 < c0 /\
    (!lab. lab IN ns_labels c g ==> smooth_map_on (ns_Edom c g lab) (ns_lnorm c g us lab)) /\
    (!lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
             fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
             &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
             ==> c0 <= ns_lnorm c g us lab p dot ns_lnorm c g us lab p) /\
    (!l. ALL (\i. 1 <= i /\ i <= 5) l
         ==> ?C' b. !lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                            fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                            &0 <= ns_vcoord c g lab (sndcart p) /\
                            ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                            ==> norm(iterated_partial l (ns_lnorm c g us lab) p) <=
                                C' * ns_bS (ns_lband lab) pow b)`;;

(* The wave-class domain and its doubled-box part.                           *)
let NS_PF_COV_WDOM_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab p.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c
     ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\ &1 <= ns_shelld c p /\
         &0 < ns_shellw c p /\ ns_shellw c p <= &1 /\
         &0 < ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
         &0 <= sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
         p IN ns_Edom c g lab /\ p IN ns_ldom (ns69_h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_lenv c g us lab (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))`
  ASSUME_TAC THENL [REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_GROWTH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base; ns_labels; IN_ELIM_THM] THEN
    ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE];
    MATCH_MP_TAC(SET_RULE `!s t x:real^(3,2)finite_sum. s SUBSET t /\ x IN s ==> x IN t`) THEN
    EXISTS_TAC `ns_Ecl c g lab` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CLASSES_ECL_EDOM THEN ASM_MESON_TAC[ns_slot_system]]);;

(* The open set where 1/|n|^2 is smooth, and the multipliers n_a / |n|^2.   *)
let NS_PF_COV_UN_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 lab.
     ns69_fixed c /\ ns_pf_cov_nctx c g us c0
     ==> open {p | lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                   c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
  ASM_REWRITE_TAC[EMPTY_GSPEC; OPEN_EMPTY] THEN
  SUBGOAL_THEN
   `{p | p IN ns_Edom c g lab /\ c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p} =
    {p | p IN ns_Edom c g lab /\
         (\p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)) p IN {x:real^1 | c0 / &2 < drop x}}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MP_TAC(ISPECL [`ns_Edom c g lab`; `\(x:real^3) (y:real^3). lift(x dot y)`;
                   `ns_lnorm c g us lab`; `ns_lnorm c g us lab`] SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
    REWRITE_TAC[BILINEAR_DOT] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN ASM_MESON_TAC[ns_pf_cov_nctx];
    SUBGOAL_THEN `{x:real^1 | c0 / &2 < drop x} = {x | x$1 > c0 / &2}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; drop; real_gt]; ALL_TAC] THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_PF_COV_MULT_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 a.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_pf_cov_nctx c g us c0
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c) (\lab p. &1) (&0)
                   (\lab p. lift(ns_lnorm c g us lab p$a /
                                 (ns_lnorm c g us lab p dot ns_lnorm c g us lab p))) /\
         (!lab. smooth_map_on {p | lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                                   c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p}
                  (\p. lift(ns_lnorm c g us lab p$a /
                            (ns_lnorm c g us lab p dot ns_lnorm c g us lab p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN REWRITE_TAC[ns_pf_cov_nctx] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nsm")
    (CONJUNCTS_THEN2 (LABEL_TAC "nlow") (LABEL_TAC "njet")))) THEN
  ABBREV_TAC `s = \lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                             fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                             &0 <= ns_vcoord c g lab (sndcart p) /\
                             ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  ABBREV_TAC `U = \lab. {p | lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                             c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p}` THEN
  SUBGOAL_THEN
   `!lab p. p IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
            ==> lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab`
  (LABEL_TAC "sdef") THENL [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab p. p IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
            ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\ &1 <= ns_shelld c p /\
                c0 <= ns_lnorm c g us lab p dot ns_lnorm c g us lab p /\
                p IN (U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`
  (LABEL_TAC "sfacts") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "sdef" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(p:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                  `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `c0 <= ns_lnorm c g us lab p dot ns_lnorm c g us lab p` ASSUME_TAC THENL
     [USE_THEN "nlow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "U" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. open ((U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) /\
          s lab SUBSET U lab /\
          smooth_map_on (U lab) (ns_lnorm c g us lab) /\
          smooth_map_on (U lab) (\p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)) /\
          (!p. p IN U lab ==> c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`
  (LABEL_TAC "U") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    SUBGOAL_THEN `open ((U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab)` ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN MATCH_MP_TAC NS_PF_COV_UN_OPEN THEN ASM_REWRITE_TAC[ns_pf_cov_nctx] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "sfacts" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(p:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THENL
     [ALL_TAC;
      EXPAND_TAC "U" THEN ASM_REWRITE_TAC[EMPTY_GSPEC; NS_PF_CLASSES_SMOOTH_EMPTY; NOT_IN_EMPTY]] THEN
    SUBGOAL_THEN `smooth_map_on ((U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab)
                                (ns_lnorm c g us lab)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "U" THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`(U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`;
                     `\(x:real^3) (y:real^3). lift(x dot y)`;
                     `ns_lnorm c g us lab`; `ns_lnorm c g us lab`] SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
      ASM_REWRITE_TAC[BILINEAR_DOT];
      EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  (* the jets of n on s *)
  SUBGOAL_THEN
   `ns_wbound (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
      (\lab. ns_shelld c) (\lab p. &1) (&0) (\lab. ns_lnorm c g us lab)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "njet" (fun th -> MP_TAC(MATCH_MP th (ASSUME `ALL (\i. 1 <= i /\ i <= 5) l`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `C':real` (X_CHOOSE_TAC `b:num`)) THEN
    MAP_EVERY EXISTS_TAC [`abs C'`; `b:num`] THEN
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "sdef" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(p:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    USE_THEN "sfacts" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(p:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `C' * ns_bS (ns_lband lab) pow b` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RPOW_0; REAL_MUL_LID; REAL_MUL_RID] THEN
    TRANS_TAC REAL_LE_TRANS `abs C' * ns_bS (ns_lband lab) pow b` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab x:real^(3,2)finite_sum. x IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
                ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c x /\ &0 <= &1` (LABEL_TAC "dom1") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "sfacts" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    SIMP_TAC[REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. &0 < ns_beps (ns69_h c) (ns_lband lab)` (LABEL_TAC "E") THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]; ALL_TAC] THEN
  (* component a, the square norm, its inverse, the product *)
  SUBGOAL_THEN
   `ns_wbound (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
      (\lab. ns_shelld c) (\lab p. &1) (&0) (\lab p. lift(ns_lnorm c g us lab p$a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`; `&0`;
                   `\lab:num#(int#int#int)#bool. ns_lnorm c g us lab`; `a:num`] NS_PF_COV_WB_COMPONENT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "U" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
      (\lab. ns_shelld c) (\lab p. &1) (&0)
      (\lab p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`; `&0`; `&0`;
                   `\(x:real^3) (y:real^3). lift(x dot y)`;
                   `\lab:num#(int#int#int)#bool. ns_lnorm c g us lab`;
                   `\lab:num#(int#int#int)#bool. ns_lnorm c g us lab`] NS_PF_CLASSES_WB_BILINEAR) THEN
    REWRITE_TAC[BILINEAR_DOT; REAL_MUL_LID; REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "U" (fun th -> MESON_TAC[th]); USE_THEN "dom1" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
      (\lab. ns_shelld c) (\lab p. &1) (&0)
      (\lab p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`;
                   `\lab p. lift(ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`;
                   `c0:real`; `0`] NS_PF_COV_WB_INV) THEN
    REWRITE_TAC[LIFT_DROP; REAL_INV_1; real_pow; REAL_MUL_LID; REAL_MUL_RID; REAL_LT_01] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      USE_THEN "U" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pos"))))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "pos" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(y:real^(3,2)finite_sum) IN (U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      UNDISCH_TAC `&0 < c0` THEN REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "sfacts" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) j`))) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "sfacts" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) j`))) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\lab p. lift(ns_lnorm c g us lab p$a / (ns_lnorm c g us lab p dot ns_lnorm c g us lab p))) =
    (\lab p. drop(lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))) %
             lift(ns_lnorm c g us lab p$a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ; real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`; `&0`; `&0`;
                   `\lab p. lift(inv(ns_lnorm c g us lab p dot ns_lnorm c g us lab p))`;
                   `\lab p. lift(ns_lnorm c g us lab p$a)`] NS_PF_CLASSES_WB_DROPMUL) THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      USE_THEN "U" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pos"))))) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_COV_SM_INV THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        USE_THEN "pos" (fun th -> MP_TAC(MATCH_MP th
          (ASSUME `(y:real^(3,2)finite_sum) IN (U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
        UNDISCH_TAC `&0 < c0` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]];
      USE_THEN "dom1" (fun th -> SIMP_TAC[th; REAL_POS]);
      USE_THEN "E" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[] THEN
    USE_THEN "U" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN EXPAND_TAC "U" THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pos"))))) THEN
    MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
      X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "pos" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:real^(3,2)finite_sum) IN
         {p | lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
              c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p}`))) THEN
      UNDISCH_TAC `&0 < c0` THEN REAL_ARITH_TAC]]);;

(* The carrier frequency: k >= eps^(-1/2), hence |1/(k m)| <= eps^(1/2).    *)
let NS_PF_COV_KFREQ_GE = prove
 (`!h n. &0 < h ==> ns_beps h n rpow --(&1 / &2) <= ns_kfreq h n /\ &0 < ns_kfreq h n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_kfreq] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_beps h n rpow --(&1 / &2)` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `--(ns_beps h n rpow --(&1 / &2))` FLOOR) THEN REAL_ARITH_TAC);;

let NS_PF_COV_INV_KK = prove
 (`!h n (m:int). &0 < h /\ ~(m = &0)
       ==> abs(inv(ns_kfreq h n * real_of_int m)) <= &1 * ns_beps h n rpow (&1 / &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[REAL_MUL_LID] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_COV_KFREQ_GE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= abs(real_of_int m)` ASSUME_TAC THENL
   [MP_TAC(INT_ARITH `~(m = &0) ==> &1 <= abs(m:int)`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_le; int_abs_th; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_beps h n rpow --(&1 / &2) = inv(ns_beps h n rpow (&1 / &2))` ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_beps h n rpow (&1 / &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_INV; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `inv(ns_beps h n rpow (&1 / &2)) <= abs(ns_kfreq h n) * abs(real_of_int m)` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `ns_kfreq h n` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv(ns_beps h n rpow (&1 / &2))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`inv(ns_beps h n rpow (&1 / &2))`; `abs(ns_kfreq h n) * abs(real_of_int m)`]
         REAL_LE_INV2) THEN
  ASM_REWRITE_TAC[REAL_INV_INV]);;

(* ========================================================================= *)
(* Fragment f8: chart-local descent (ns_cdesc).  The torus                  *)
(* shift Jipow(clev n - clev l) k of a neighbouring band n (|n - l| <= 2)   *)
(* moves Jpow(ilev l - clev l) H by the integer vector Jpow(ilev l - clev n) k *)
(* (bands l >= 8, where i(n) is monotone), so the rectangle coordinates and *)
(* the phase normal are deck invariant; descent passes to partial           *)
(* derivatives since the descent region is open.                            *)
(* ========================================================================= *)

(* The ratio Q^(-1-h) / S is nondecreasing from band 4 on.                    *)
let NS_PF_COV_XN_MONO1 = prove
 (`!h k. &0 <= h /\ h <= &1 /\ 4 <= k
         ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
             ns_bQ (k + 1) rpow (--(&1 + h)) / ns_bS (k + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_LABELS_BQ_RPOW; ns_bS; REAL_POW_ADD; GSYM REAL_OF_NUM_ADD; REAL_POW_1] THEN
  MP_TAC(SPEC `h:real` NS_PF_LABELS_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&2 rpow (&1 + h)`, `ga:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 <= &k` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SPEC_TAC(`&k`, `x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ga pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_LABELS_DIV_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x + &1) pow 2 <= ga * x pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * x pow 2 <= ga * x pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * x <= x * x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ga pow k * (x + &1) pow 2 <= ga pow k * ga * x pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; REAL_ARITH_TAC]);;

let NS_PF_COV_XN_MONO = prove
 (`!h k d. &0 <= h /\ h <= &1 /\ 4 <= k
           ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
               ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; REAL_LE_REFL] THEN
  DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN MATCH_MP_TAC NS_PF_COV_XN_MONO1 THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* i(n) is nondecreasing from band 4 on (adapted from NS_PF_PHASE_CLEV_LE of  *)
(* unit ns_pf_phase).                                                        *)
let NS_PF_COV_ILEV_MONO = prove
 (`!h m1 m2. &0 <= h /\ h <= &1 /\ 4 <= m1 /\ m1 <= m2 ==> ns_ilev h m1 <= ns_ilev h m2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `m1:num`] NS_PF_LABELS_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m2:num`] NS_PF_LABELS_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m1:num`; `m2 - m1:num`] NS_PF_COV_XN_MONO) THEN
  SUBGOAL_THEN `m1 + (m2 - m1) = m2 /\ 4 <= m2` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LT_SUC_LE] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_ilev h m1) < ns_Tg pow (SUC(ns_ilev h m2))` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LT; REAL_NOT_LT] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN
  ASM_REWRITE_TAC[] THEN MP_TAC NS_PF_LABELS_TG THEN REAL_ARITH_TAC);;

let NS_PF_COV_JPOW_JIPOW_SUB = prove
 (`!e e' (k:real^2). e <= e' ==> ns_Jpow e' (ns_Jipow e k) = ns_Jpow (e' - e) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_Jpow e' (ns_Jipow e (k:real^2)) = ns_Jpow ((e' - e) + e) (ns_Jipow e k)`
  SUBST1_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_LABELS_JPOW_COMPOSE] THEN REWRITE_TAC[NS_PF_CLASSES_JPOW_JIPOW]);;

(* The deck shift of a neighbouring band is integral at the label's level.   *)
let NS_PF_COV_DECK_ZVEC = prove
 (`!h l n (k:real^2).
     &0 <= h /\ h <= &1 /\ 8 <= l /\ l <= n + 2 /\ n <= l + 2 /\ ns_zvec k
     ==> ns_zvec (ns_Jpow (ns_ilev h l - ns_clev h l) (ns_Jipow (ns_clev h n - ns_clev h l) k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_clev h n - ns_clev h l <= ns_ilev h l - ns_clev h l` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_clev h n <= ns_ilev h l` MP_TAC THENL
     [REWRITE_TAC[ns_clev] THEN MATCH_MP_TAC NS_PF_COV_ILEV_MONO THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_COV_JPOW_JIPOW_SUB] THEN MATCH_MP_TAC NS_PF_LABELS_JPOW_ZVEC THEN
  ASM_REWRITE_TAC[]);;

(* Rectangle coordinates are invariant under shifts that are integral at the  *)
(* label's level (generalizes NS_PF_COV_RPAIR_SHIFT).                        *)
let NS_PF_COV_RPAIR_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) d.
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> ns_rpair c g lab (H + d) = ns_rpair c g lab H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rpair] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `pr:real#real` THEN
  REWRITE_TAC[NS_PF_COV_JPOW_ADD] THEN
  ABBREV_TAC `b = ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) (d:real^2)` THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `k - b:real^2` THEN ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H + b =
                 ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + k` THEN VECTOR_ARITH_TAC;
    EXISTS_TAC `k + b:real^2` THEN ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + k` THEN VECTOR_ARITH_TAC]);;

let NS_PF_COV_LNORM_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) n k.
     ns69_fixed c /\ 8 <= ns_lband lab /\ ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\ ns_zvec k
     ==> ns_lnorm c g us lab
           (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) =
         ns_lnorm c g us lab p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_lnorm; ns_vcoord; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`;
                 `ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k`]
         NS_PF_COV_RPAIR_DECK) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_DECK_ZVEC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[]]);;

(* The descent region of a neighbouring chart is open.                       *)
let NS_PF_COV_CHART_UNCHART = prove
 (`!h n l (x:real^3).
     ns_chart h n (ns_unchart h l x) =
     vector[(sqrt(ns_bQ l) / sqrt(ns_bQ n)) * x$1;
            (ns_bQ l rpow ns_dexp h / ns_bQ n rpow ns_dexp h) * x$2;
            (ns_bQ l / ns_bQ n) * x$3]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_chart; ns_unchart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; real_div] THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

let NS_PF_COV_CDESC_OPEN = prove
 (`!(c:ns69ctx) n l.
     ns69_fixed c
     ==> open {q:real^(3,2)finite_sum |
                 ns_chart (ns69_h c) n (ns_unchart (ns69_h c) l (fstcart q)) IN ns_cdom (ns69_h c)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_COV_CHART_UNCHART] THEN
  ABBREV_TAC `a1 = sqrt(ns_bQ l) / sqrt(ns_bQ n)` THEN
  ABBREV_TAC `a2 = ns_bQ l rpow ns_dexp (ns69_h c) / ns_bQ n rpow ns_dexp (ns69_h c)` THEN
  ABBREV_TAC `a3 = ns_bQ l / ns_bQ n` THEN
  MP_TAC(ISPECL [`\q:real^(3,2)finite_sum. vector[a1 * fstcart q$1; a2 * fstcart q$2;
                                                  a3 * fstcart q$3]:real^3`;
                 `ns_cdom (ns69_h c)`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
    REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_CLASSES_OPEN_CDOM THEN ASM_REAL_ARITH_TAC]);;

(* Partial derivatives are invariant under a shift that leaves the function  *)
(* invariant on an open set.                                                 *)
let NS_PF_COV_PARTIAL_SHIFT_INV = prove
 (`!(f:real^(3,2)finite_sum->real^N) d A p i.
     open A /\ p IN A /\ (!q. q IN A ==> f (ns_tshift d q) = f q)
     ==> partial_derivative i f (ns_tshift d p) = partial_derivative i f p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD; NS_PF_CLASSES_TRANSLATE_PARTIAL] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `A:real^(3,2)finite_sum->bool` THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[NS_PF_CLASSES_TSHIFT_ADD]) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_COV_CDESC_PARTIAL = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N) i.
     ns69_fixed c /\ ns_cdesc c lab f ==> ns_cdesc c lab (partial_derivative i f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cdesc] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COV_PARTIAL_SHIFT_INV THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum |
                 ns_chart (ns69_h c) n (ns_unchart (ns69_h c) (ns_lband lab) (fstcart q)) IN
                 ns_cdom (ns69_h c)}` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; NS_PF_COV_CDESC_OPEN]);;

let NS_PF_COV_CDESC_TDIR = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N) v.
     ns69_fixed c /\ ns_cdesc c lab f ==> ns_cdesc c lab (ns_tdir v f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cdesc c lab (partial_derivative 4 (f:real^(3,2)finite_sum->real^N)) /\
                ns_cdesc c lab (partial_derivative 5 f)` MP_TAC THENL
   [ASM_SIMP_TAC[NS_PF_COV_CDESC_PARTIAL]; ALL_TAC] THEN
  REWRITE_TAC[ns_cdesc; ns_tdir] THEN SIMP_TAC[]);;

(* A function of (fstcart p, phase normal) and of descending amplitudes      *)
(* descends; in particular functions of fstcart p alone descend.             *)
let NS_PF_COV_CDESC_FST = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N).
     (!p q. fstcart p = fstcart q ==> f p = f q) ==> ns_cdesc c lab f`,
  REWRITE_TAC[ns_cdesc; ns_tshift] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART]);;

(* ========================================================================= *)
(* Fragment f7: Lemma 7.7, the curl potential C_i = i (n x t)_i / (k m |n|^2) *)
(* of a cut wave amplitude t at a fixed geometry with the normal context:   *)
(* vanishing off the cut domain, smoothness on the chart domain, the         *)
(* weighted bounds of exponent alpha + 1/2 and periodicity.                  *)
(* ========================================================================= *)

let NS_PF_COV_POT_ZERO = prove
 (`!kk (n:real^3) (t:num->complex) i.
     t 1 = vec 0 /\ t 2 = vec 0 /\ t 3 = vec 0 ==> ns_curlpot kk n t i = vec 0`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_curlpot; ns_ccross; COMPLEX_VEC_0] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL; COND_ID; complex_div; COMPLEX_MUL_LZERO]);;

(* Off the (periodic) cut domain the potential vanishes.                    *)
let NS_PF_COV_POT_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    lab p kk n i.
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P alpha (\lab. t lab k)) /\ lab IN ns_labels c g /\
     ~(p IN ns_Omcut c g lab)
     ==> ns_curlpot kk n (\k. t lab k p) i = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_POT_ZERO THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k p = vec 0`
   (fun th -> SIMP_TAC[th; ARITH]) THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[NS_PF_COV_OMCUT_SHIFT]);;

(* Near a chart point off the cut domain all three amplitudes vanish.       *)
let NS_PF_COV_POT_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    lab p.
     ns69_fixed c /\ ns_slot_system c g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P alpha (\lab. t lab k)) /\ lab IN ns_labels c g /\
     p IN ns_ldom (ns69_h c) /\ ~(p IN ns_Omcut c g lab)
     ==> ?V. open V /\ p IN V /\ (!q kk n i. q IN V ==> ns_curlpot kk n (\k. t lab k q) i = vec 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ?V. open V /\ p IN V /\
                (!q. q IN V ==> (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k q =
                                vec 0)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `\lab:num#(int#int#int)#bool. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COV_CUT_ZERO_NEAR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `V3:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `V2:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `V1:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `V1 INTER V2 INTER V3:real^(3,2)finite_sum->bool` THEN
  ASM_SIMP_TAC[OPEN_INTER; IN_INTER] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COV_POT_ZERO THEN ASM_SIMP_TAC[]);;

(* Smoothness of the combination k^-1 i (m_a t_b - m_b t_a).                 *)
let NS_PF_COV_POT_SMOOTH_FORM = prove
 (`!U (ma:real^(3,2)finite_sum->real) mb (ta:real^(3,2)finite_sum->complex) tb kk.
     open U /\ smooth_map_on U (\p. lift(ma p)) /\ smooth_map_on U (\p. lift(mb p)) /\
     smooth_map_on U ta /\ smooth_map_on U tb
     ==> smooth_map_on U (\p. inv(kk) % (ii * (ma p % tb p - mb p % ta p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`U:real^(3,2)finite_sum->bool`; `( * ):complex->complex->complex`;
                 `\p:real^(3,2)finite_sum. ii`;
                 `\p:real^(3,2)finite_sum. ma p % (tb:real^(3,2)finite_sum->complex) p - mb p % ta p`]
         SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
  REWRITE_TAC[BILINEAR_COMPLEX_MUL; SMOOTH_MAP_ON_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`U:real^(3,2)finite_sum->bool`; `\p:real^(3,2)finite_sum. lift(ma p)`;
                   `tb:real^(3,2)finite_sum->complex`] SMOOTH_MAP_ON_MUL_DROP_OPEN);
    MP_TAC(ISPECL [`U:real^(3,2)finite_sum->bool`; `\p:real^(3,2)finite_sum. lift(mb p)`;
                   `ta:real^(3,2)finite_sum->complex`] SMOOTH_MAP_ON_MUL_DROP_OPEN)] THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* The potential is smooth on the whole chart domain: near the cut domain   *)
(* the normal is smooth with |n|^2 > c0 / 2, elsewhere the potential is 0.  *)
let NS_PF_COV_POT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 P alpha
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) kk lab i.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_pf_cov_nctx c g us c0 /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P alpha (\lab. t lab k)) /\ lab IN ns_labels c g /\
     1 <= i /\ i <= 3
     ==> smooth_map_on (ns_ldom (ns69_h c))
           (\p. ns_curlpot kk (ns_lnorm c g us lab p) (\k. t lab k p) i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cut") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_slow_partition (ns69g_sm g) /\ &0 < ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN UNDISCH_TAC `ns_slot_system c g` THEN
    REWRITE_TAC[ns_geo_base; ns_slot_system] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Ub = {p | p IN ns_Edom c g lab /\
                        c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p}` THEN
  SUBGOAL_THEN `open(Ub:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `lab:num#(int#int#int)#bool`]
           NS_PF_COV_UN_OPEN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Ub:real^(3,2)finite_sum->bool) SUBSET ns_Edom c g lab` ASSUME_TAC THENL
   [EXPAND_TAC "Ub" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. smooth_map_on Ub
          (\p. lift(ns_lnorm c g us lab p$a / (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `a:num`] NS_PF_COV_MULT_CLASS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> smooth_map_on Ub ((t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cut" (fun th -> MP_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:real^(3,2)finite_sum) IN ns_Omcut c g lab` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] NS_PF_COV_POT_NEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`V INTER ns_ldom(ns69_h c)`; `\q:real^(3,2)finite_sum. vec 0:complex`] THEN
    ASM_SIMP_TAC[OPEN_INTER; IN_INTER; INTER_SUBSET; SMOOTH_MAP_ON_CONST]] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
         NS_PF_COV_OMCUT_DOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`Ub:real^(3,2)finite_sum->bool`;
    `\p. ns_curlpot kk (ns_lnorm c g us lab p)
           (\k. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k p) i`] THEN
  SUBGOAL_THEN `(x:real^(3,2)finite_sum) IN Ub` ASSUME_TAC THENL
   [EXPAND_TAC "Ub" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN REWRITE_TAC[ns_pf_cov_nctx] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1 o CONJUNCT2)) THEN
      DISCH_THEN(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Ub:real^(3,2)finite_sum->bool) SUBSET ns_ldom(ns69_h c)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[NS_PF_COV_CURLPOT_FORM] THEN MATCH_MP_TAC NS_PF_COV_POT_SMOOTH_FORM THEN
  ASM_SIMP_TAC[ARITH; ETA_AX]);;

(* Weighted bounds of the combination k^-1 i (m_a t_b - m_b t_a) from the    *)
(* bounds of the multipliers (weight 1, exponent 0) and of the amplitudes,  *)
(* with |1/k| <= E^(1/2).                                                    *)
let NS_PF_COV_SM_RMUL = prove
 (`!U (m:real^M->real) (f:real^M->real^N).
     open U /\ smooth_map_on U (\x. lift(m x)) /\ smooth_map_on U f
     ==> smooth_map_on U (\x. m x % f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`U:real^M->bool`; `\x:real^M. lift(m x)`; `f:real^M->real^N`]
         SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_COV_WB_POTFORM = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha
    (ma:A->real^M->real) mb (ta:A->real^M->complex) tb (kk:A->real).
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (\x. lift(ma j x)) /\
          smooth_map_on (U j) (\x. lift(mb j x)) /\ smooth_map_on (U j) (ta j) /\
          smooth_map_on (U j) (tb j)) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     (!j. abs(inv(kk j)) <= &1 * E j rpow (&1 / &2)) /\
     ns_wbound s E S lg (\j x. &1) (&0) (\j x. lift(ma j x)) /\
     ns_wbound s E S lg (\j x. &1) (&0) (\j x. lift(mb j x)) /\
     ns_wbound s E S lg w alpha ta /\ ns_wbound s E S lg w alpha tb
     ==> ns_wbound s E S lg w (alpha + &1 / &2)
           (\j x. inv(kk j) % (ii * (ma j x % tb j x - mb j x % ta j x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2 (LABEL_TAC "sw")
    (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "kk") STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!j. open (U j) /\ s j SUBSET U j /\
        smooth_map_on (U j) (\x. ma j x % (tb:A->real^M->complex) j x) /\
        smooth_map_on (U j) (\x. mb j x % (ta:A->real^M->complex) j x) /\
        smooth_map_on (U j) (\x. ma j x % tb j x - mb j x % ta j x) /\
        smooth_map_on (U j) (\x. ii * (ma j x % tb j x - mb j x % ta j x))`
  (LABEL_TAC "sm2") THENL
   [X_GEN_TAC `j:A` THEN USE_THEN "sm" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `smooth_map_on (U j) (\x. ma j x % (tb:A->real^M->complex) j x) /\
                  smooth_map_on (U j) (\x. mb j x % (ta:A->real^M->complex) j x)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_RMUL THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `smooth_map_on (U j) (\x. ma j x % tb j x - mb j x % (ta:A->real^M->complex) j x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(U:A->real^M->bool) j`; `( * ):complex->complex->complex`;
                   `\x:real^M. ii`;
                   `\x:real^M. ma j x % (tb:A->real^M->complex) j x - mb j x % ta j x`]
           SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; SMOOTH_MAP_ON_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j x. x IN (s:A->real^M->bool) j ==> &1 <= S j * lg j x /\ &0 <= &1 /\ &0 <= w j x`
  ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound s E S lg w alpha (\j x. ma j x % (tb:A->real^M->complex) j x) /\
    ns_wbound s E S lg w alpha (\j x. mb j x % (ta:A->real^M->complex) j x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                     `lg:A->real^M->real`; `\j:A x:real^M. &1`; `w:A->real^M->real`; `&0`; `alpha:real`;
                     `\j:A x:real^M. lift(ma j x)`; `tb:A->real^M->complex`] NS_PF_CLASSES_WB_DROPMUL);
      MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                     `lg:A->real^M->real`; `\j:A x:real^M. &1`; `w:A->real^M->real`; `&0`; `alpha:real`;
                     `\j:A x:real^M. lift(mb j x)`; `ta:A->real^M->complex`] NS_PF_CLASSES_WB_DROPMUL)] THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_ADD_LID; LIFT_DROP; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:A` THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound s E S lg w alpha
                  (\j x. ma j x % tb j x - mb j x % (ta:A->real^M->complex) j x)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `w:A->real^M->real`; `alpha:real`;
                   `\j:A x:real^M. ma j x % (tb:A->real^M->complex) j x`;
                   `\j:A x:real^M. mb j x % (ta:A->real^M->complex) j x`] NS_PF_COV_WB_SUB) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound s E S lg w alpha
                  (\j x. ii * (ma j x % tb j x - mb j x % (ta:A->real^M->complex) j x))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `w:A->real^M->real`; `alpha:real`; `ii`;
                   `\j:A x:real^M. ma j x % tb j x - mb j x % (ta:A->real^M->complex) j x`]
           NS_PF_COV_WB_CCONST) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                 `lg:A->real^M->real`; `w:A->real^M->real`; `alpha:real`; `&1 / &2`;
                 `\j:A. inv(kk j)`; `&1`;
                 `\j:A x:real^M. ii * (ma j x % tb j x - mb j x % (ta:A->real^M->complex) j x)`]
         NS_PF_CLASSES_WB_CMUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX]);;

(* The phase normal is invariant under integer shifts of the torus variable. *)
let NS_PF_COV_LNORM_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) a.
     ns_zvec a ==> ns_lnorm c g us lab (ns_tshift a p) = ns_lnorm c g us lab p`,
  SIMP_TAC[ns_lnorm; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_COV_VCOORD_SHIFT]);;

let NS_PF_COV_POT_ZPER = prove
 (`!(c:ns69ctx) (g:ns69geo) us (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) kk lab i.
     (!k. 1 <= k /\ k <= 3 ==> ns_zper (t lab k))
     ==> ns_zper (\p. ns_curlpot kk (ns_lnorm c g us lab p) (\k. t lab k p) i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_zper] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NS_PF_COV_LNORM_SHIFT] THEN REWRITE_TAC[ns_curlpot; ns_ccross] THEN
  ASM_SIMP_TAC[ARITH]);;

let NS_PF_COV_POT_CDESC = prove
 (`!(c:ns69ctx) (g:ns69geo) us (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) kk lab i.
     ns69_fixed c /\ 8 <= ns_lband lab /\ (!k. 1 <= k /\ k <= 3 ==> ns_cdesc c lab (t lab k))
     ==> ns_cdesc c lab (\p. ns_curlpot kk (ns_lnorm c g us lab p) (\k. t lab k p) i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd"))) THEN
  REWRITE_TAC[ns_cdesc] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `z:real^2`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_COV_LNORM_DECK] THEN
  SUBGOAL_THEN
   `!k'. 1 <= k' /\ k' <= 3
         ==> (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k'
               (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) z) p) =
             t lab k' p`
  ASSUME_TAC THENL
   [X_GEN_TAC `k':num` THEN DISCH_TAC THEN
    USE_THEN "cd" (fun th -> MP_TAC(REWRITE_RULE[ns_cdesc] (MATCH_MP th (ASSUME `1 <= k' /\ k' <= 3`)))) THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`; `z:real^2`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_curlpot; ns_ccross] THEN ASM_SIMP_TAC[ARITH]);;

(* Constructor for the cut class: zero off the cut domain suffices for both   *)
(* support clauses (the cut domain lies in Omega and is periodic).           *)
let NS_PF_COV_CUT_INTRO = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     (!lab. lab IN ns_labels c g
            ==> smooth_map_on (ns_ldom (ns69_h c)) (a lab) /\ ns_zper (a lab) /\
                ns_cdesc c lab (a lab) /\ (!p. ~(p IN ns_Omcut c g lab) ==> a lab p = vec 0)) /\
     ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                           &0 <= ns_vcoord c g lab (sndcart p) /\
                           ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
               (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
               (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) alpha a
     ==> ns_wcls_cut c g P alpha a`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lab") ASSUME_TAC) THEN
  REWRITE_TAC[ns_wcls_cut; ns_wcls] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  USE_THEN "lab" (fun th -> MP_TAC(MATCH_MP th (ASSUME `lab IN ns_labels c g`))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_REWRITE_TAC[NS_PF_CLASSES_EDOM_LDOM];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `~(p IN ns_Om c g lab)` THEN REWRITE_TAC[ns_Omcut; IN_ELIM_THM] THEN
      MESON_TAC[]];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* Bounds of the combination on the doubled-box part of the wave domain.    *)
let NS_PF_COV_POTAB_WB_DQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (m:int) a b.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_pf_cov_nctx c g us c0 /\ ~(m = &0) /\
     ns_wcls c g (ns_lenv c g us) alpha (\lab. t lab a) /\
     ns_wcls c g (ns_lenv c g us) alpha (\lab. t lab b)
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   (alpha + &1 / &2)
                   (\lab p. inv(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) %
                            (ii * ((ns_lnorm c g us lab p$a /
                                    (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)) % t lab b p -
                                   (ns_lnorm c g us lab p$b /
                                    (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)) % t lab a p)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wa") (LABEL_TAC "wb"))))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ &0 < c0` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN
    REWRITE_TAC[ns_slot_system; ns_pf_cov_nctx] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `s = \lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                             fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                             &0 <= ns_vcoord c g lab (sndcart p) /\
                             ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  ABBREV_TAC `U = \lab. {p | lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                             c0 / &2 < ns_lnorm c g us lab p dot ns_lnorm c g us lab p}` THEN
  SUBGOAL_THEN
   `!lab p. p IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
            ==> lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab`
  (LABEL_TAC "sdef") THENL [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. open ((U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) /\
          s lab SUBSET U lab /\
          smooth_map_on (U lab)
            (\x. lift(ns_lnorm c g us lab x$a / (ns_lnorm c g us lab x dot ns_lnorm c g us lab x))) /\
          smooth_map_on (U lab)
            (\x. lift(ns_lnorm c g us lab x$b / (ns_lnorm c g us lab x dot ns_lnorm c g us lab x))) /\
          smooth_map_on (U lab) ((t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab a) /\ smooth_map_on (U lab) (t lab b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "U" THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[EMPTY_GSPEC; OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; SUBSET; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `lab:num#(int#int#int)#bool`]
             NS_PF_COV_UN_OPEN) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "sdef" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(p:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN REWRITE_TAC[ns_pf_cov_nctx] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
        DISCH_THEN(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `a:num`] NS_PF_COV_MULT_CLASS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `b:num`] NS_PF_COV_MULT_CLASS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      USE_THEN "wa" (MP_TAC o CONJUNCT1 o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN
      DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[ETA_AX] THEN
      SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      USE_THEN "wb" (MP_TAC o CONJUNCT1 o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN
      DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[ETA_AX] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab x. x IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
            ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c x /\
                &0 <= sqrt(ns_shellw c x) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart x))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "sdef" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^(3,2)finite_sum) IN (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ~((s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) j = {})
        ==> abs(inv(ns_kfreq (ns69_h c) (ns_lband j) * real_of_int m)) <=
            &1 * ns_beps (ns69_h c) (ns_lband j) rpow (&1 / &2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_INV_KK THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha
      (\lab. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab a) /\
    ns_wbound s
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) alpha
      (\lab. t lab b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                           &0 <= ns_vcoord c g lab (sndcart p) /\
                           ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    (CONJ_TAC THENL [REPEAT GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "sdef" (fun d -> MP_TAC(MATCH_MP d th))) THEN
                     SIMP_TAC[]; ALL_TAC]) THENL
     [USE_THEN "wa" (MP_TAC o CONJUNCT2 o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN REWRITE_TAC[];
      USE_THEN "wb" (MP_TAC o CONJUNCT2 o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `a:num`] NS_PF_COV_MULT_CLASS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `b:num`] NS_PF_COV_MULT_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `alpha:real`;
                 `\lab p. ns_lnorm c g us lab p$a / (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`;
                 `\lab p. ns_lnorm c g us lab p$b / (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`;
                 `\lab:num#(int#int#int)#bool. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab a`;
                 `\lab:num#(int#int#int)#bool. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab b`;
                 `\lab. ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m`] NS_PF_COV_WB_POTFORM) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `j:num#(int#int#int)#bool` THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]; MATCH_MP_TAC NS_PF_COV_INV_KK THEN ASM_REWRITE_TAC[]]);;

(* The bounds of exponent alpha + 1/2 on the whole wave domain: off the     *)
(* doubled box the potential vanishes near the point.                        *)
let NS_PF_COV_POT_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (m:int) i.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_pf_cov_nctx c g us c0 /\ ~(m = &0) /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. t lab k)) /\
     1 <= i /\ i <= 3
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   (alpha + &1 / &2)
                   (\lab p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                       (ns_lnorm c g us lab p) (\k. t lab k p) i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cut") STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_slow_partition (ns69g_sm g)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_wcls c g (ns_lenv c g us) alpha
              (\lab. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k)`
  (LABEL_TAC "wc") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "cut" (fun th -> MP_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP NS_PF_COV_CUT_ACCESS);
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXTEND_ZERO THEN
  EXISTS_TAC `\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                        fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                        &0 <= ns_vcoord c g lab (sndcart p) /\
                        ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    REWRITE_TAC[NS_PF_COV_CURLPOT_FORM] THEN MATCH_MP_TAC NS_PF_COV_POTAB_WB_DQ THEN
    EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    USE_THEN "wc" MATCH_MP_TAC THEN ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN
    SUBGOAL_THEN `~((x:real^(3,2)finite_sum) IN ns_Omcut c g j) /\ x IN ns_ldom (ns69_h c)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
               NS_PF_COV_OMCUT_DOM) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[];
        UNDISCH_TAC `(x:real^(3,2)finite_sum) IN ns_Ecl c g j` THEN
        REWRITE_TAC[ns_Ecl; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                   `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                   `j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] NS_PF_COV_POT_NEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS `iterated_partial l (\q:real^(3,2)finite_sum. vec 0:complex) x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID]];
    MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                   `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]]);;

let NS_PF_COV_CUT_CDESC = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g ==> ns_cdesc c lab (a lab)`,
  SIMP_TAC[ns_wcls_cut]);;

(* Lemma 7.7, potential part, at a fixed geometry with the normal context.  *)
let NS_PF_COV_POT_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (m:int) i.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ 8 <= ns69g_n0 g /\
     ns_pf_cov_nctx c g us c0 /\ ~(m = &0) /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. t lab k)) /\
     1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
           (\lab p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                               (ns_lnorm c g us lab p) (\k. t lab k p) i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cut") STRIP_ASSUME_TAC))))))) THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC NS_PF_COV_POT_WB THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cut" ACCEPT_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_zper ((t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k) /\
            ns_cdesc c lab (t lab k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "cut" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
      DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab:num#(int#int#int)#bool. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k`;
                     `lab:num#(int#int#int)#bool`] NS_PF_COV_CUT_CDESC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_POT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`c0:real`; `ns_lenv c g us`; `alpha:real`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cut" ACCEPT_TAC;
    MATCH_MP_TAC NS_PF_COV_POT_ZPER THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_COV_POT_CDESC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_COV_POT_OFF THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "cut" ACCEPT_TAC]);;

(* ========================================================================= *)
(* Fragment f9: Lemma 7.7, the curl remainder r of the potential: chart     *)
(* derivative operators D_z = eps d_Z, D_r = d_R + M d_r R^(d_r-1) N_r and  *)
(* the factor 1/R on the wave domain (exponent loss kappa), and the cut     *)
(* class of r.                                                               *)
(* ========================================================================= *)

let NS_PF_COV_WB_RSCALE = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha r (f:A->real^M->real^N).
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     ns_wbound s E S lg w alpha f
     ==> ns_wbound s E S lg w alpha (\j x. r % f j x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                 `lg:A->real^M->real`; `w:A->real^M->real`; `alpha:real`; `&0`;
                 `\j:A. r:real`; `abs r`; `f:A->real^M->real^N`] NS_PF_CLASSES_WB_CMUL) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; RPOW_0; REAL_MUL_RID; REAL_LE_REFL]);;

let NS_PF_COV_WB_TDIR = prove
 (`!(s:A->real^(3,2)finite_sum->bool) (U:A->real^(3,2)finite_sum->bool) E S lg w alpha v
    (f:A->real^(3,2)finite_sum->real^N).
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     ns_wbound s E S lg w alpha f
     ==> ns_wbound s E S lg w alpha (\j x. ns_tdir v (f j) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[ns_tdir] THEN
  SUBGOAL_THEN
   `!r i j. open ((U:A->real^(3,2)finite_sum->bool) j) /\ s j SUBSET U j /\
            smooth_map_on (U j) (partial_derivative i ((f:A->real^(3,2)finite_sum->real^N) j)) /\
            smooth_map_on (U j) (\x. r % partial_derivative i (f j) x)`
  (LABEL_TAC "smp") THENL
   [REPEAT GEN_TAC THEN USE_THEN "sm" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j)
                    (partial_derivative i ((f:A->real^(3,2)finite_sum->real^N) j))` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r i. 1 <= i /\ i <= 5
          ==> ns_wbound s E S lg w alpha
                (\j x. r % partial_derivative i ((f:A->real^(3,2)finite_sum->real^N) j) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_WB_RSCALE THEN
    EXISTS_TAC `U:A->real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "smp" (MP_TAC o SPECL [`r:real`; `i:num`; `j:A`]) THEN SIMP_TAC[ETA_AX];
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_CLASSES_WB_PARTIAL THEN
      ASM_REWRITE_TAC[NS_PF_CLASSES_DIM5]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `U:A->real^(3,2)finite_sum->bool` THEN
  ASM_SIMP_TAC[ARITH] THEN GEN_TAC THEN USE_THEN "smp" (fun th ->
    MP_TAC(SPECL [`(v:real^2)$1`; `4`; `j:A`] th) THEN MP_TAC(SPECL [`(v:real^2)$2`; `5`; `j:A`] th)) THEN
  SIMP_TAC[]);;

(* The sets U lab = labels-guarded chart domain, open and containing the    *)
(* wave domain; smoothness on ldom transfers to them.                        *)
let NS_PF_COV_ULAB = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns69_fixed c
     ==> open {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)} /\
         {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
              &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
         SUBSET {p | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; OPEN_EMPTY; SET_RULE `{p:real^(3,2)finite_sum | p IN s} = s`] THEN
    MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_Ecl] THEN MESON_TAC[]]);;

let NS_PF_COV_ULAB_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (f:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab.
     (!lab. lab IN ns_labels c g ==> smooth_map_on (ns_ldom (ns69_h c)) (f lab))
     ==> smooth_map_on {p | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)} (f lab)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
  ASM_SIMP_TAC[EMPTY_GSPEC; NS_PF_CLASSES_SMOOTH_EMPTY; SET_RULE `{p:real^(3,2)finite_sum | p IN s} = s`]);;

(* The weight facts on the wave domain.                                      *)
let NS_PF_COV_WDOM_WEIGHT = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g
     ==> (!lab x. x IN (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}) lab
                  ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c x /\
                      &0 <= sqrt(ns_shellw c x) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart x))) /\
         (!lab. &0 < ns_beps (ns69_h c) (ns_lband lab) /\ ns_beps (ns69_h c) (ns_lband lab) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_BEPS] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;


(* D_z f = eps d_Z f: exponent beta + 1, hence beta - kappa.                 *)
let NS_PF_COV_WB_COPZ = prove
 (`!(c:ns69ctx) (g:ns69geo) us beta (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!lab. lab IN ns_labels c g ==> smooth_map_on (ns_ldom (ns69_h c)) (Fp lab)) /\
     ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
               (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta Fp
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (beta - ns_kap)
                   (\lab p. ns_cop_z (ns69_h c) (ns_lband lab) (Fp lab) p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "wb"))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_COV_WDOM_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab i. lab IN ns_labels c g
            ==> smooth_map_on (ns_ldom (ns69_h c))
                  (partial_derivative i ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab))`
  (LABEL_TAC "smp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cop_z] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ALPHA THEN EXISTS_TAC `beta + &1` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`(\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})`;
                 `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}`;
                 `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `(\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))`; `beta:real`; `&1`;
                 `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`; `&1`;
                 `\lab. partial_derivative 2 ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)`]
         NS_PF_CLASSES_WB_CMUL) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_COV_ULAB] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COV_ULAB_SMOOTH THEN ASM_SIMP_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RPOW_POW; REAL_POW_1; REAL_MUL_LID; REAL_ARITH `&0 < x ==> abs x <= x`];
    MATCH_MP_TAC NS_PF_CLASSES_WB_PARTIAL THEN ASM_REWRITE_TAC[NS_PF_CLASSES_DIM5; ARITH]]);;

(* The coefficient M d_r R^(d_r - 1) of D_r, read on the wave domain.        *)
let NS_PF_COV_DR_COEFF_WDOM = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ ns_geo_base c g
     ==> (!lab. lab IN ns_labels c g
                ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_Mfac (ns69_h c) (ns_lband lab) * ns_dr (ns69_h c) * fstcart p$1 rpow (ns_dr (ns69_h c) - &1)))) /\
         ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                   (\lab p. &1) (--ns_kap) (\lab p. lift(ns_Mfac (ns69_h c) (ns_lband lab) * ns_dr (ns69_h c) * fstcart p$1 rpow (ns_dr (ns69_h c) - &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`] NS_PF_CLASSES_DR_COEFF) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. if ns69g_n0 g <= n then ns_cshell c else {}:real^(3,2)finite_sum->bool`;
                 `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`; `\n:num p:real^(3,2)finite_sum. &1`;
                 `--ns_kap`;
                 `\n p:real^(3,2)finite_sum. lift(ns_Mfac (ns69_h c) n * ns_dr (ns69_h c) *
                             fstcart p$1 rpow (ns_dr (ns69_h c) - &1))`;
                 `(\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})`; `ns_lband`] NS_PF_CLASSES_WB_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; ns_labels] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* D_r F = d_R F + M d_r R^(d_r - 1) N_r F: exponent beta - kappa.          *)
let NS_PF_COV_WB_COPR = prove
 (`!(c:ns69ctx) (g:ns69geo) us beta (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!lab. lab IN ns_labels c g ==> smooth_map_on (ns_ldom (ns69_h c)) (Fp lab)) /\
     ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
               (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta Fp
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (beta - ns_kap)
                   (\lab p. ns_cop_r (ns69_h c) (ns_lband lab) (Fp lab) p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "wb"))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_COV_WDOM_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab i. lab IN ns_labels c g
            ==> smooth_map_on (ns_ldom (ns69_h c))
                  (partial_derivative i ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab))`
  (LABEL_TAC "smp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_COV_DR_COEFF_WDOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. ns_tdir ns_vr ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab) p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tdir] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
              (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta (\lab p. ns_tdir ns_vr ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab) p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_WB_TDIR THEN EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}` THEN
    ASM_SIMP_TAC[NS_PF_COV_ULAB] THEN GEN_TAC THEN MATCH_MP_TAC NS_PF_COV_ULAB_SMOOTH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
              (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (--ns_kap + beta)
              (\lab p. drop(lift(ns_Mfac (ns69_h c) (ns_lband lab) * ns_dr (ns69_h c) * fstcart p$1 rpow (ns_dr (ns69_h c) - &1))) % ns_tdir ns_vr ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab) p)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`(\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})`; `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}`; `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`; `(\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))`;
                   `--ns_kap`; `beta:real`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. lift(ns_Mfac (ns69_h c) (ns_lband lab) * ns_dr (ns69_h c) * fstcart p$1 rpow (ns_dr (ns69_h c) - &1))`;
                   `\lab p. ns_tdir ns_vr ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab) p`] NS_PF_CLASSES_WB_DROPMUL) THEN
    REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[REAL_POS; NS_PF_COV_ULAB] THEN GEN_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_COV_ULAB_SMOOTH THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_cop_r] THEN MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}` THEN
  ASM_SIMP_TAC[NS_PF_COV_ULAB] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_ULAB_SMOOTH THEN ASM_SIMP_TAC[ETA_AX] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_RMUL THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_CLASSES_WB_ALPHA THEN EXISTS_TAC `beta:real` THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_CLASSES_WB_PARTIAL THEN
    ASM_REWRITE_TAC[NS_PF_CLASSES_DIM5; ARITH];
    MATCH_MP_TAC NS_PF_COV_WB_EXP_EQ THEN EXISTS_TAC `--ns_kap + beta` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* The factor 1/R = R^(-1) on the wave domain: smooth, bounded jets.        *)
let NS_PF_COV_RINV_WDOM = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c
     ==> (!lab. smooth_map_on {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}
                  (\p. lift(fstcart p$1 rpow --(&1)))) /\
         ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                   (\lab p. &1) (&0) (\lab p. lift(fstcart p$1 rpow --(&1)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_SMOOTH_RPOW_R THEN ASM_SIMP_TAC[NS_PF_COV_ULAB] THEN
    REWRITE_TAC[IN_ELIM_THM; ns_ldom; ns_cdom] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`--(&1)`; `min (&1) (ns69_Xa c / &2)`; `&8 * ns69_Xb c + &1`; `LENGTH(l:num list)`]
         NS_PF_CLASSES_RPOW_JETS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `J:real`) THEN MAP_EVERY EXISTS_TAC [`J:real`; `0`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_0; real_pow; REAL_MUL_RID] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC NS_PF_CLASSES_SHELL_R THEN ASM_REWRITE_TAC[]);;

(* R^(-1) F: exponent beta, hence beta - kappa.                             *)
let NS_PF_COV_WB_RINVMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) us beta (Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!lab. lab IN ns_labels c g ==> smooth_map_on (ns_ldom (ns69_h c)) (Fp lab)) /\
     ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
               (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
               (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta Fp
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (beta - ns_kap)
                   (\lab p. fstcart p$1 rpow --(&1) % Fp lab p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "wb"))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_COV_WDOM_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab i. lab IN ns_labels c g
            ==> smooth_map_on (ns_ldom (ns69_h c))
                  (partial_derivative i ((Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab))`
  (LABEL_TAC "smp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_COV_RINV_WDOM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ALPHA THEN EXISTS_TAC `&0 + beta` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`(\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})`; `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}`; `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`; `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`; `(\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))`;
                 `&0`; `beta:real`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. lift(fstcart p$1 rpow --(&1))`;
                 `(Fp:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)`] NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[REAL_MUL_LID; LIFT_DROP; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REAL_POS; NS_PF_COV_ULAB] THEN GEN_TAC THEN
  MATCH_MP_TAC NS_PF_COV_ULAB_SMOOTH THEN ASM_REWRITE_TAC[]);;

(* Pointwise facts on the chart operators D_z, D_r and the factor 1/R.      *)
let NS_PF_COV_INV_RPOW = prove
 (`!x. inv x = x rpow --(&1)`,
  REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]);;

let NS_PF_COV_FST_TSHIFT = prove
 (`!a (p:real^(3,2)finite_sum). fstcart(ns_tshift a p) = fstcart p`,
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART]);;

let NS_PF_COV_OPS_SMOOTH = prove
 (`!(c:ns69ctx) n (f:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 4 <= n /\ smooth_map_on (ns_ldom (ns69_h c)) f
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. ns_cop_z (ns69_h c) n f p) /\
         smooth_map_on (ns_ldom (ns69_h c)) (\p. ns_cop_r (ns69_h c) n f p) /\
         smooth_map_on (ns_ldom (ns69_h c)) (\p. inv(fstcart p$1) % f p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. smooth_map_on (ns_ldom (ns69_h c)) (partial_derivative i (f:real^(3,2)finite_sum->real^N))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_cop_z; ns_cop_r; ns_tdir] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_COV_SM_RMUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `4`] NS_PF_CLASSES_DR_COEFF) THEN ASM_REWRITE_TAC[LE_REFL] THEN
      DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX]];
    MATCH_MP_TAC NS_PF_COV_SM_RMUL THEN ASM_REWRITE_TAC[NS_PF_COV_INV_RPOW] THEN
    MATCH_MP_TAC NS_PF_CLASSES_SMOOTH_RPOW_R THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[]]);;

let NS_PF_COV_OPS_ZERO = prove
 (`!h n (f:real^(3,2)finite_sum->real^N) V p.
     open V /\ p IN V /\ (!q. q IN V ==> f q = vec 0)
     ==> ns_cop_z h n f p = vec 0 /\ ns_cop_r h n f p = vec 0 /\ f p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^(3,2)finite_sum->real^N) p = vec 0` ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS `partial_derivative i (\q:real^(3,2)finite_sum. vec 0:real^N) p` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_cop_z; ns_cop_r; ns_tdir; VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

let NS_PF_COV_OPS_ZPER = prove
 (`!h n (f:real^(3,2)finite_sum->real^N) p a.
     ns_zper f /\ ns_zvec a
     ==> ns_cop_z h n f (ns_tshift a p) = ns_cop_z h n f p /\
         ns_cop_r h n f (ns_tshift a p) = ns_cop_r h n f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (f:real^(3,2)finite_sum->real^N) (ns_tshift a p) =
        partial_derivative i f p`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`f:real^(3,2)finite_sum->real^N`; `i:num`] NS_PF_CLASSES_ZPER_PARTIAL) THEN
    ASM_REWRITE_TAC[ns_zper] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_cop_z; ns_cop_r; ns_tdir; NS_PF_COV_FST_TSHIFT]);;

let NS_PF_COV_OPS_CDESC = prove
 (`!(c:ns69ctx) lab h n (f:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ ns_cdesc c lab f
     ==> ns_cdesc c lab (\p. ns_cop_z h n f p) /\ ns_cdesc c lab (\p. ns_cop_r h n f p) /\
         ns_cdesc c lab (\p. inv(fstcart p$1) % f p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ns_cdesc c lab (partial_derivative i (f:real^(3,2)finite_sum->real^N))` MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COV_CDESC_PARTIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_cdesc c lab (f:real^(3,2)finite_sum->real^N)` THEN
  REWRITE_TAC[ns_cdesc; ns_cop_z; ns_cop_r; ns_tdir; NS_PF_COV_FST_TSHIFT] THEN
  SIMP_TAC[]);;

(* The curl remainder: smoothness, periodicity, descent, support.           *)
let NS_PF_COV_REM_SMOOTH = prove
 (`!(c:ns69ctx) n (C:num->real^(3,2)finite_sum->complex) i.
     ns69_fixed c /\ 4 <= n /\ (!k. 1 <= k /\ k <= 3 ==> smooth_map_on (ns_ldom (ns69_h c)) (C k))
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_curlrem (ns69_h c) n C i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> smooth_map_on (ns_ldom (ns69_h c))
              (\p. ns_cop_z (ns69_h c) n ((C:num->real^(3,2)finite_sum->complex) k) p) /\
            smooth_map_on (ns_ldom (ns69_h c)) (\p. ns_cop_r (ns69_h c) n (C k) p) /\
            smooth_map_on (ns_ldom (ns69_h c)) (\p. inv(fstcart p$1) % C k p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_COV_OPS_SMOOTH THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ns_ldom(ns69_h c)`;
    `\p. if i = 1 then --(ns_cop_z (ns69_h c) n ((C:num->real^(3,2)finite_sum->complex) 2) p)
         else if i = 2 then ns_cop_z (ns69_h c) n (C 1) p - ns_cop_r (ns69_h c) n (C 3) p
         else ns_cop_r (ns69_h c) n (C 2) p + inv(fstcart p$1) % C 2 p`] THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
   [ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[ARITH]];
    SIMP_TAC[ns_curlrem]]);;

let NS_PF_COV_REM_ZPER = prove
 (`!h n (C:num->real^(3,2)finite_sum->complex) i.
     (!k. 1 <= k /\ k <= 3 ==> ns_zper (C k)) ==> ns_zper (ns_curlrem h n C i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "zp") THEN REWRITE_TAC[ns_zper] THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_cop_z h n ((C:num->real^(3,2)finite_sum->complex) k) (ns_tshift a p) =
            ns_cop_z h n (C k) p /\
            ns_cop_r h n (C k) (ns_tshift a p) = ns_cop_r h n (C k) p /\
            C k (ns_tshift a p) = C k p`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "zp" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    ASM_SIMP_TAC[NS_PF_COV_OPS_ZPER] THEN
    UNDISCH_TAC `ns_zper ((C:num->real^(3,2)finite_sum->complex) k)` THEN
    REWRITE_TAC[ns_zper] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_curlrem; NS_PF_CLASSES_TSHIFT_LDOM; NS_PF_COV_FST_TSHIFT; ARITH]);;

let NS_PF_COV_REM_CDESC = prove
 (`!(c:ns69ctx) lab n (C:num->real^(3,2)finite_sum->complex) i.
     ns69_fixed c /\ (!k. 1 <= k /\ k <= 3 ==> ns_cdesc c lab (C k))
     ==> ns_cdesc c lab (ns_curlrem (ns69_h c) n C i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd")) THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_cdesc c lab (\p. ns_cop_z (ns69_h c) n ((C:num->real^(3,2)finite_sum->complex) k) p) /\
            ns_cdesc c lab (\p. ns_cop_r (ns69_h c) n (C k) p) /\ ns_cdesc c lab (C k)`
  (LABEL_TAC "cd2") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "cd" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    ASM_SIMP_TAC[NS_PF_COV_OPS_CDESC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cdesc] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `p:real^(3,2)finite_sum`; `z:real^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_cop_z (ns69_h c) n ((C:num->real^(3,2)finite_sum->complex) k)
              (ns_tshift (ns_Jipow (ns_clev (ns69_h c) m - ns_clev (ns69_h c) (ns_lband lab)) z) p) =
            ns_cop_z (ns69_h c) n (C k) p /\
            ns_cop_r (ns69_h c) n (C k)
              (ns_tshift (ns_Jipow (ns_clev (ns69_h c) m - ns_clev (ns69_h c) (ns_lband lab)) z) p) =
            ns_cop_r (ns69_h c) n (C k) p /\
            C k (ns_tshift (ns_Jipow (ns_clev (ns69_h c) m - ns_clev (ns69_h c) (ns_lband lab)) z) p) =
            C k p`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "cd2" (fun th -> MP_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    REWRITE_TAC[ns_cdesc] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_curlrem; NS_PF_CLASSES_TSHIFT_LDOM; NS_PF_COV_FST_TSHIFT; ARITH]);;

let NS_PF_COV_REM_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    lab n i p.
     ns69_fixed c /\ ns_slot_system c g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P alpha (\lab. G lab k)) /\ lab IN ns_labels c g /\
     ~(p IN ns_Omcut c g lab)
     ==> ns_curlrem (ns69_h c) n (G lab) i p = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cut") STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[ns_curlrem] THEN COND_CASES_TAC THENL [ALL_TAC; REWRITE_TAC[COMPLEX_VEC_0]] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_cop_z (ns69_h c) n
              ((G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k) p = vec 0 /\
            ns_cop_r (ns69_h c) n (G lab k) p = vec 0 /\ G lab k p = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `\lab:num#(int#int#int)#bool. (G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COV_CUT_ZERO_NEAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "cut" (fun th -> ACCEPT_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`)));
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
    MATCH_MP_TAC NS_PF_COV_OPS_ZERO THEN EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH; VECTOR_NEG_0; VECTOR_SUB_RZERO; VECTOR_MUL_RZERO; VECTOR_ADD_RID; COND_ID]);;

(* The bounds of the curl remainder (exponent loss kappa).                   *)
let NS_PF_COV_REM_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us beta (G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) i.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!k. 1 <= k /\ k <= 3
          ==> (!lab. lab IN ns_labels c g ==> smooth_map_on (ns_ldom (ns69_h c)) (G lab k)) /\
              ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                        (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                        (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta (\lab. G lab k)) /\
     1 <= i /\ i <= 3
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (beta - ns_kap)
                   (\lab. ns_curlrem (ns69_h c) (ns_lband lab) (G lab) i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "G") STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_COV_WDOM_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_wbound (\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                      (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (beta - ns_kap)
                      (\lab p. ns_cop_z (ns69_h c) (ns_lband lab) ((G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k) p) /\
            ns_wbound (\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                      (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (beta - ns_kap)
                      (\lab p. ns_cop_r (ns69_h c) (ns_lband lab) (G lab k) p) /\
            ns_wbound (\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                      (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (beta - ns_kap)
                      (\lab p. fstcart p$1 rpow --(&1) % G lab k p)`
  (LABEL_TAC "ops") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "G" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_WB_COPZ; MATCH_MP_TAC NS_PF_COV_WB_COPR;
      MATCH_MP_TAC NS_PF_COV_WB_RINVMUL] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k lab. 1 <= k /\ k <= 3
            ==> smooth_map_on {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}
                  (\p. ns_cop_z (ns69_h c) (ns_lband lab) ((G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k) p) /\
                smooth_map_on {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}
                  (\p. ns_cop_r (ns69_h c) (ns_lband lab) (G lab k) p) /\
                smooth_map_on {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}
                  (\p. fstcart p$1 rpow --(&1) % G lab k p)`
  (LABEL_TAC "usm") THENL
   [MAP_EVERY X_GEN_TAC [`k:num`; `lab:num#(int#int#int)#bool`] THEN DISCH_TAC THEN
    USE_THEN "G" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    REWRITE_TAC[GSYM NS_PF_COV_INV_RPOW] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_COV_ULAB_SMOOTH THEN X_GEN_TAC `lab':num#(int#int#int)#bool` THEN DISCH_TAC THEN
    (MP_TAC(ISPECL [`c:ns69ctx`; `ns_lband lab'`;
                    `(G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab' k`]
                   NS_PF_COV_OPS_SMOOTH) THEN
     ANTS_TAC THENL
      [ASM_SIMP_TAC[] THEN UNDISCH_TAC `(lab':num#(int#int#int)#bool) IN ns_labels c g` THEN
       REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_ARITH_TAC;
       SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. open {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)} /\
          {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
          SUBSET {p | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COV_ULAB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}` THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `\lab p. --(&1) % ns_cop_z (ns69_h c) (ns_lband lab) ((G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab 2) p` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[ns_curlrem; ARITH] THEN
      REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_COV_WB_RSCALE THEN EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}` THEN
    ASM_SIMP_TAC[ARITH; ETA_AX] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    USE_THEN "usm" (MP_TAC o SPECL [`2`; `lab:num#(int#int#int)#bool`]) THEN
    REWRITE_TAC[ARITH; ETA_AX] THEN SIMP_TAC[];
    EXISTS_TAC `\lab p. ns_cop_z (ns69_h c) (ns_lband lab) ((G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab 1) p -
                        ns_cop_r (ns69_h c) (ns_lband lab) (G lab 3) p` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[ns_curlrem; ARITH]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_COV_WB_SUB THEN EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}` THEN
    ASM_SIMP_TAC[ARITH; ETA_AX] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    USE_THEN "usm" (fun th -> MP_TAC(SPECL [`1`; `lab:num#(int#int#int)#bool`] th) THEN
                              MP_TAC(SPECL [`3`; `lab:num#(int#int#int)#bool`] th)) THEN
    REWRITE_TAC[ARITH; ETA_AX] THEN SIMP_TAC[];
    EXISTS_TAC `\lab p. ns_cop_r (ns69_h c) (ns_lband lab) ((G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab 2) p +
                        fstcart p$1 rpow --(&1) % G lab 2 p` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[ns_curlrem; ARITH; NS_PF_COV_INV_RPOW];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}` THEN
    ASM_SIMP_TAC[ARITH; ETA_AX] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    USE_THEN "usm" (MP_TAC o SPECL [`2`; `lab:num#(int#int#int)#bool`]) THEN
    REWRITE_TAC[ARITH; ETA_AX] THEN SIMP_TAC[]]);;

(* Lemma 7.7, remainder part (generic in the potential components).         *)
let NS_PF_COV_REM_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us beta (G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) i.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) beta (\lab. G lab k)) /\
     1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (beta - ns_kap)
           (\lab. ns_curlrem (ns69_h c) (ns_lband lab) (G lab) i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cut") STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> (!lab. lab IN ns_labels c g
                   ==> smooth_map_on (ns_ldom (ns69_h c))
                         ((G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k) /\
                       ns_zper (G lab k) /\ ns_cdesc c lab (G lab k)) /\
            ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                    (\lab. ns_shelld c)
                      (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta (\lab. G lab k)`
  (LABEL_TAC "fk") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "cut" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
      DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `beta:real`;
                     `\lab:num#(int#int#int)#bool. (G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k`;
                     `lab:num#(int#int#int)#bool`] NS_PF_COV_CUT_CDESC) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP NS_PF_COV_WCLS_ACCESS o CONJUNCT1 o
                  MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC NS_PF_COV_REM_WB THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "fk" (fun th -> MP_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN
    SIMP_TAC[]] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> smooth_map_on (ns_ldom (ns69_h c))
              ((G:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k) /\
            ns_zper (G lab k) /\ ns_cdesc c lab (G lab k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "fk" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`)))) THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_REM_SMOOTH THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC NS_PF_COV_REM_ZPER THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_COV_REM_CDESC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_COV_REM_OFF THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `ns_lenv c g us`; `beta:real`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cut" ACCEPT_TAC]);;

(* ========================================================================= *)
(* Fragment f9: Lemma 7.7.  The strong Lemma 7.1 (uniform constants C, c1,   *)
(* quantified before the threshold) gives the normal                        *)
(* context eventually; the conditional curl class then gives NS_LEMMA_7_7.  *)
(* ========================================================================= *)

(* With lambda_0 > 0 the shear direction N is a unit vector.                *)
let NS_PF_COV_LN_UNIT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. &0 < ns_llam0 c g lab ==> norm(ns_lN c g lab) = &1`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ns_shear c (ns_lband lab) (ns69g_x0 g lab) = vec 0` THENL
   [ASM_REWRITE_TAC[ns_llam0; ns_lN; VECTOR_MUL_RZERO; VEC_COMPONENT; REAL_MUL_RZERO;
                    REAL_NEG_0; REAL_MUL_LZERO; SQRT_0; REAL_LT_REFL];
    ASM_SIMP_TAC[ns_lN; NORM_MUL; REAL_ABS_INV; REAL_ABS_NORM; REAL_MUL_LINV; NORM_EQ_0]]);;

let NS_PF_COV_V_NORM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab s.
     &0 < ns_llam0 c g lab ==> &1 <= norm(vector[s; ns_lK c g lab$1; ns_lK c g lab$2]:real^3)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_COV_LN_UNIT) THEN
  REWRITE_TAC[NORM_EQ_1; DOT_2] THEN DISCH_TAC THEN
  REWRITE_TAC[vector_norm] THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
  REWRITE_TAC[DOT_3; VECTOR_3; ns_lK; VECTOR_2] THEN
  MP_TAC(SPEC `s:real` REAL_LE_SQUARE) THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

(* The lower bound |n| >= c1 / 2 from |n - B_s v| <= C / S, B_s >= c1, |v| >= 1. *)
let NS_PF_COV_NORMAL_LOWER = prove
 (`!(n:real^3) v Bs c1 e.
     &0 < c1 /\ c1 <= Bs /\ &1 <= norm v /\ norm(n - Bs % v) <= e /\ e <= c1 / &2
     ==> (c1 / &2) pow 2 <= n dot n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NORM_POW_2] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Bs % v:real^3`; `n:real^3`]
         (NORM_ARITH `!w n:real^N. norm w <= norm n + norm(n - w)`)) THEN
  REWRITE_TAC[NORM_MUL] THEN
  SUBGOAL_THEN `c1 <= abs Bs * norm(v:real^3)` MP_TAC THENL
   [SUBGOAL_THEN `abs Bs = Bs` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `Bs * &1` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_PF_COV_NCTX_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ?c0. ns_pf_cov_nctx c g' us c0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_LEMMA_7_1_STRONG) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `c1:real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[ns_eventually_g] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPEC `&2 * abs C / c1` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  EXISTS_TAC `N + M + 1` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c (ns69g_with_n0 g n1) ==> n1 <= ns_lband lab`
  (LABEL_TAC "band") THENL
   [REWRITE_TAC[ns_labels; IN_ELIM_THM; NS_PF_LABELS_WITH_N0] THEN MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `g' = ns69g_with_n0 g n1` THEN
  DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
   (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
   (X_CHOOSE_THEN `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`
    (CONJUNCTS_THEN2 (LABEL_TAC "lab1")
      (CONJUNCTS_THEN2 (LABEL_TAC "bnd") (CONJUNCTS_THEN2 (LABEL_TAC "jet") (LABEL_TAC "fg"))))))) THEN
  EXISTS_TAC `(c1 / &2) pow 2` THEN REWRITE_TAC[ns_pf_cov_nctx] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "lab1" (fun th -> MP_TAC(MATCH_MP th (ASSUME `lab IN ns_labels c g'`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "lab1" (fun th -> MP_TAC(MATCH_MP th (ASSUME `lab IN ns_labels c g'`))) THEN
    STRIP_TAC THEN
    USE_THEN "bnd" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_COV_NORMAL_LOWER THEN
    MAP_EVERY EXISTS_TAC
     [`vector[ns_lslope c g' us lab (ns_vcoord c g' lab (sndcart(p:real^(3,2)finite_sum)));
              ns_lK c g' lab$1; ns_lK c g' lab$2]:real^3`;
      `ns_lBs c g' us lab`; `C / ns_bS (ns_lband lab)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_V_NORM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `ns_lnormd c g' us lab p` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "band" (fun th -> MP_TAC(MATCH_MP th (ASSUME `lab IN ns_labels c g'`))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&2 * abs C / c1 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&M` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ns_bS; REAL_POW_2; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      TRANS_TAC LE_TRANS `ns_lband lab` THEN REWRITE_TAC[LE_SQUARE_REFL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ns_bS (ns_lband lab)` ASSUME_TAC THENL
     [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&2 * abs C <= ns_bS (ns_lband lab) * c1` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
      UNDISCH_TAC `&2 * abs C / c1 <= ns_bS (ns_lband lab)` THEN
      REWRITE_TAC[real_div; REAL_MUL_ASSOC];
      ALL_TAC] THEN
    MP_TAC(REAL_ARITH `C <= abs C`) THEN REAL_ARITH_TAC;
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "jet" (fun th -> MP_TAC(MATCH_MP th (ASSUME `ALL (\i. 1 <= i /\ i <= 5) l`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `C':real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "j"))) THEN
    MAP_EVERY EXISTS_TAC [`C':real`; `b:num`] THEN
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "j" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`; `1`; `1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* Lemma 7.7 at a fixed geometry with the normal context.                   *)
let NS_PF_COV_CURL_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ 8 <= ns69g_n0 g /\
     ns_pf_cov_nctx c g us c0
     ==> !alpha (m:int) (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
             ~(m = &0) /\
             (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. t lab i))
             ==> (!i. 1 <= i /\ i <= 3
                      ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                            (\lab p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                                (ns_lnorm c g us lab p) (\k. t lab k p) i) /\
                          ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
                            (\lab. ns_curlrem (ns69_h c) (ns_lband lab)
                                     (\k p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                                       (ns_lnorm c g us lab p) (\k'. t lab k' p) k) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
              (\lab p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                  (ns_lnorm c g us lab p)
                                  (\k'. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k' p) k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_POT_CUT THEN EXISTS_TAC `c0:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `alpha + &1 / &2 - ns_kap = (alpha + &1 / &2) - ns_kap` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha + &1 / &2`;
                 `\lab k p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                       (ns_lnorm c g us lab p)
                                       (\k'. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k' p) k`;
                 `i:num`] NS_PF_COV_REM_CUT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* Lemma 7.7 of the paper.                                                  *)
let NS_LEMMA_7_7 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. !alpha (m:int) (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
             ~(m = &0) /\
             (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g' (ns_lenv c g' us) alpha (\lab. t lab i))
             ==> (!i. 1 <= i /\ i <= 3
                      ==> ns_wcls_cut c g' (ns_lenv c g' us) (alpha + &1 / &2)
                            (\lab p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                                (ns_lnorm c g' us lab p) (\k. t lab k p) i) /\
                          ns_wcls_cut c g' (ns_lenv c g' us) (alpha + &1 / &2 - ns_kap)
                            (\lab. ns_curlrem (ns69_h c) (ns_lband lab)
                                     (\k p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                                       (ns_lnorm c g' us lab p) (\k'. t lab k' p) k) i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_NCTX_EVENTUALLY) THEN
  REWRITE_TAC[ns_eventually_g] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N + ns69g_n0 g + 8` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COV_CURL_CLASS THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC NS_PF_LABELS_SLOT_MONO THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[NS_PF_LABELS_WITH_N0] THEN ASM_ARITH_TAC]);;

