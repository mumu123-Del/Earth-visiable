(* ========================================================================= *)
(* Unit ns_t46_p410d_a (stage A of ns_t46_p410d): the comparison function  *)
(* f0 of (B.11) in Appendix B of the paper, for the real-variable side of  *)
(* Prop B.2.  Theorems:                                                    *)
(*   NS_T46P410D_F0_SUMS   : the defining series sums to p410_f0 x,        *)
(*   NS_T46P410D_F0_SMOOTH : p410_f0 is smooth on the real line,            *)
(*   NS_T46P410D_F0_POS    : 1/4 <= p410_f0 x for 0 <= x <= 41/10.          *)
(*                                                                           *)
(* Provenance: the power-series material below (p410d_fk, p410d_fkc and    *)
(* NS_T46P410D_PSER_DERIV ... NS_T46P410D_F0_BOUNDS) is copied from        *)
(* ns_t46_p410b_core.ml, with the names p410b_fk, p410b_fkc, NS_T46P410B_  *)
(* renamed to p410d_fk, p410d_fkc, NS_T46P410D_, since this unit does not  *)
(* load ns_t46_p410b_core.ml.                                              *)
(*                                                                           *)
(* p410d_fk k z = sum over n of (-1/2)^(n+k) z^n / (n! (n+k+1)!) is the    *)
(* k-th derivative of p410_f0 = p410d_fk 0; smoothness follows from the    *)
(* 1D criterion SMOOTH_MAP_ON_REAL_SEQUENCE with a generic power-series    *)
(* derivative lemma; the lower bound from a ratio-test tail bound after    *)
(* the cubic Taylor polynomial (the paper uses the alternating tail).      *)
(* ========================================================================= *)

needs "src/ns_t46_p410_base.ml";;
needs "src/ns_p55_l51.ml";;

prioritize_real();;

type_invention_error := true;;

let p410d_fk = new_definition
 `p410d_fk k z =
    real_infsum (from 0)
      (\n. (--(&1 / &2)) pow (n + k) * z pow n / (&(FACT n) * &(FACT(n + k + 1))))`;;

(* ------------------------------------------------------------------------- *)
(* Termwise differentiation of a real power series whose derivative series  *)
(* has infinite radius.                                                      *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410D_PSER_DERIV = prove
 (`!(c:num->real) x.
     (!r. &0 < r ==> real_summable (from 0) (\n. abs(c n) * &n * r pow n))
     ==> real_summable (from 0) (\n. c n * x pow n) /\
         ((\x. real_infsum (from 0) (\n. c n * x pow n)) has_real_derivative
          real_infsum (from 0) (\n. c(n + 1) * &(n + 1) * x pow n)) (atreal x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `r = abs x + &1` THEN
  SUBGOAL_THEN `&0 < r /\ abs x < r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!y. abs y <= r ==> real_summable (from 0) (\n. (c:num->real) n * y pow n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. abs((c:num->real) n) * &n * r pow n` THEN ASM_SIMP_TAC[] THEN
    EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[GE; IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `r pow n` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real n:num. (c:num->real) n * (&n * y pow (n - 1))`;
                 `\n:num. abs((c:num->real) n) * &n * r pow (n - 1)`;
                 `\y:real. y IN real_interval[--r,r]`; `from 0`]
                REAL_SERIES_COMPARISON_UNIFORM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_summable] THEN
      SUBGOAL_THEN `(\n:num. abs((c:num->real) n) * &n * r pow (n - 1)) =
                    (\n. inv r * (abs(c n) * &n * r pow n))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
        ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
        SUBGOAL_THEN `r pow n = r * r pow (n - 1)` SUBST1_TAC THENL
         [SUBGOAL_THEN `n = SUC(n - 1)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
          THENL [ASM_ARITH_TAC; REWRITE_TAC[real_pow]];
          ALL_TAC] THEN
        UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN ASM_SIMP_TAC[]];
      EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC `l:real->real`)] THEN
  MP_TAC(ISPECL [`real_interval[--r,r]`; `\n:num y:real. (c:num->real) n * y pow n`;
                 `\n:num y:real. (c:num->real) n * (&n * y pow (n - 1))`; `l:real->real`;
                 `from 0`] HAS_REAL_DERIVATIVE_SERIES) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      MP_TAC(ISPECL [`\t:real. t`; `&1`; `x':real`; `n:num`] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_RID];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN REWRITE_TAC[GE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`x:real`; `real_infsum (from 0) (\n. (c:num->real) n * x pow n)`] THEN
      REWRITE_TAC[IN_REAL_INTERVAL; REAL_SUMS_INFSUM] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]];
    DISCH_THEN(X_CHOOSE_TAC `g:real->real`)] THEN
  SUBGOAL_THEN `real_infsum (from 0) (\n. c(n + 1) * &(n + 1) * x pow n) = (l:real->real) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    MP_TAC(ISPECL [`1`; `\n:num. (c:num->real) n * (&n * x pow (n - 1))`; `(l:real->real) x`;
                   `0`] REAL_SUMS_REINDEX) THEN
    REWRITE_TAC[ADD_SUB; ADD_CLAUSES] THEN
    SUBGOAL_THEN `(\n. (c:num->real)(SUC n) * (&(SUC n) * x pow n)) =
                  (\n. c(n + 1) * &(n + 1) * x pow n)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ADD1]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `((\n. (c:num->real) n * (&n * x pow (n - 1))) real_sums (l:real->real) x)
                  (from 0)` MP_TAC THENL
     [REWRITE_TAC[real_sums; REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (fun th ->
        can (find_term ((=) `l:real->real`)) (concl th) && is_forall(concl th) &&
        not(can (find_term ((=) `g:real->real`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_SUMS_OFFSET)) THEN
      REWRITE_TAC[ARITH] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
      REWRITE_TAC[SUM_SING_NUMSEG; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`g:real->real`; `r - abs x`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th ->
      can (find_term ((=) `g:real->real`)) (concl th))) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
      can (find_term ((=) `g:real->real`)) (concl th))) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPEC `real_interval(--r,r)` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`g:real->real`; `(l:real->real) x`; `x:real`; `real_interval(--r,r)`]
                  HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
    REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of p410d_fk and their elementary properties.            *)
(* ------------------------------------------------------------------------- *)

let p410d_fkc = new_definition
 `p410d_fkc k n = (--(&1 / &2)) pow (n + k) / (&(FACT n) * &(FACT(n + k + 1)))`;;

let NS_T46P410D_FK_ALT = prove
 (`!k z. p410d_fk k z = real_infsum (from 0) (\n. p410d_fkc k n * z pow n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410d_fk; p410d_fkc] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_T46P410D_FACT_POS = prove
 (`!n. &0 < &(FACT n)`,
  REWRITE_TAC[REAL_OF_NUM_LT; FACT_LT]);;

let NS_T46P410D_FKC_SHIFT = prove
 (`!k n. p410d_fkc k (n + 1) * &(n + 1) = p410d_fkc (k + 1) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410d_fkc] THEN
  SUBGOAL_THEN `n + 1 + k = n + k + 1 /\ (n + 1) + k + 1 = n + (k + 1) + 1` STRIP_ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM ADD1; FACT; GSYM REAL_OF_NUM_MUL] THEN
  REWRITE_TAC[ADD1] THEN
  MP_TAC(SPEC `n:num` NS_T46P410D_FACT_POS) THEN
  MP_TAC(SPEC `n + (k + 1) + 1` NS_T46P410D_FACT_POS) THEN
  SUBGOAL_THEN `&0 < &(n + 1)` MP_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC REAL_FIELD);;

let NS_T46P410D_FKC_ABS = prove
 (`!k n. abs(p410d_fkc k n) = (&1 / &2) pow (n + k) / (&(FACT n) * &(FACT(n + k + 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410d_fkc; REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NEG;
                                  REAL_ABS_MUL; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let NS_T46P410D_FKC_RATIO = prove
 (`!k n. abs(p410d_fkc k (n + 1)) * (&2 * &(n + 1) * &(n + k + 2)) = abs(p410d_fkc k n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_T46P410D_FKC_ABS] THEN
  SUBGOAL_THEN `(n + 1) + k + 1 = SUC(n + k + 1) /\ n + 1 = SUC n /\
                n + k + 2 = SUC(n + k + 1) /\ (n + 1) + k = SUC(n + k)` STRIP_ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[FACT; GSYM REAL_OF_NUM_MUL; real_pow] THEN
  MP_TAC(SPEC `n:num` NS_T46P410D_FACT_POS) THEN
  MP_TAC(SPEC `n + k + 1` NS_T46P410D_FACT_POS) THEN
  SUBGOAL_THEN `&0 < &(SUC n) /\ &0 < &(SUC(n + k + 1))` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_T46P410D_RATIO_ALG = prove
 (`!B P r n m. &0 <= B /\ &0 <= P /\ &0 < r /\ r <= n /\ &1 <= n /\ &0 <= m
               ==> B * (n + &1) * (r * P) <= &1 / &2 * ((B * (&2 * (n + &1) * (n + m + &2))) * n * P)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
  SUBGOAL_THEN `&1 / &2 * ((B * (&2 * (n + &1) * (n + m + &2))) * n * P) - B * (n + &1) * (r * P) =
                (B * (n + &1) * P) * (n * (n + m + &2) - r)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 <= n * (n + m + &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_T46P410D_FK_MAJ = prove
 (`!k r. &0 < r ==> real_summable (from 0) (\n. abs(p410d_fkc k n) * &n * r pow n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_summable] THEN
  MP_TAC(SPEC `r:real` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  MATCH_MP_TAC REAL_SERIES_RATIO THEN
  MAP_EVERY EXISTS_TAC [`&1 / &2`; `N0 + 1`] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[GE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `r <= &n /\ &1 <= &n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N0` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `n:num`] NS_T46P410D_FKC_RATIO) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ADD1; REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM; REAL_ABS_ABS] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`; REAL_POW_ADD; REAL_POW_1;
               GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPECL [`abs(p410d_fkc k (n + 1))`; `r pow n`; `r:real`; `&n`; `&k`]
                NS_T46P410D_RATIO_ALG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_POS; REAL_POW_LE; REAL_LT_IMP_LE; REAL_POS]; REAL_ARITH_TAC]);;

let NS_T46P410D_FK_DERIV = prove
 (`!k z. real_summable (from 0) (\n. p410d_fkc k n * z pow n) /\
         (p410d_fk k has_real_derivative p410d_fk (k + 1) z) (atreal z)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`p410d_fkc k`; `z:real`] NS_T46P410D_PSER_DERIV) THEN
  REWRITE_TAC[NS_T46P410D_FK_MAJ] THEN
  REWRITE_TAC[REAL_MUL_ASSOC; NS_T46P410D_FKC_SHIFT] THEN
  REWRITE_TAC[GSYM NS_T46P410D_FK_ALT] THEN
  SUBGOAL_THEN `(\x. p410d_fk k x) = p410d_fk k` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ETA_AX]);;

let NS_T46P410D_FK_SMOOTH = prove
 (`!k. smooth_map_on (:real^1) (lift o p410d_fk k o drop)`,
  MP_TAC(ISPECL [`(:real)`; `p410d_fk`] SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
  REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV; IMAGE_LIFT_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[GSYM ADD1; NS_T46P410D_FK_DERIV] THEN
  REWRITE_TAC[ADD1; NS_T46P410D_FK_DERIV]);;

let NS_T46P410D_F0_FK = prove
 (`!z. p410_f0 z = p410d_fk 0 z`,
  GEN_TAC THEN REWRITE_TAC[p410_f0; p410d_fk; ADD_CLAUSES] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `(--(z / &2)) pow n = (--(&1 / &2)) pow n * z pow n` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Tails of series with a ratio bound, and the split of p410d_fk into a     *)
(* partial sum and a small tail.                                            *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410D_TAIL = prove
 (`!(a:num->real) N q.
     &0 < q /\ q < &1 /\ (!n. N <= n ==> abs(a(n + 1)) <= q * abs(a n))
     ==> real_summable (from N) a /\
         abs(real_infsum (from N) a) <= abs(a N) / (&1 - q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. N <= n ==> abs((a:num->real) n) * q pow N <= abs(a N) * q pow n`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[LE] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_LE_REFL];
      REWRITE_TAC[LE] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[REAL_LE_REFL];
        FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[ADD1] THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(q * abs((a:num->real) n)) * q pow N` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
          SUBGOAL_THEN `(q * abs((a:num->real) n)) * q pow N = q * (abs(a n) * q pow N) /\
                        abs((a:num->real) N) * q pow n * q = q * (abs(a N) * q pow n)`
          (CONJUNCTS_THEN SUBST1_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:real`] REAL_SUMS_GP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `abs((a:num->real) N) / q pow N` o MATCH_MP REAL_SERIES_LMUL) THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MP_TAC(ISPECL [`a:num->real`; `\n. abs((a:num->real) N) / q pow N * q pow n`; `from N`;
                 `abs((a:num->real) N) / q pow N * q pow N / (&1 - q)`]
                REAL_SERIES_COMPARISON_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < q pow N` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    SPEC_TAC(`q pow N`,`p:real`) THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; real_div; REAL_ARITH `(a * inv p) * b = (a * b) * inv p`] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[REAL_SUMS_SUMMABLE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  UNDISCH_TAC `abs l <= abs((a:num->real) N) / q pow N * q pow N / (&1 - q)` THEN
  SUBGOAL_THEN `&0 < q pow N` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SPEC_TAC(`q pow N`,`p:real`) THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `abs(l:real)`)) (concl th))) THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> l <= x ==> l <= y`) THEN
  UNDISCH_TAC `&0 < p` THEN UNDISCH_TAC `q < &1` THEN CONV_TAC REAL_FIELD);;

let NS_T46P410D_FK_SPLIT = prove
 (`!k N z q.
     1 <= N /\ &0 < q /\ q < &1 /\
     (!n. N <= n ==> abs z <= q * (&2 * &(n + 1) * &(n + k + 2)))
     ==> abs(p410d_fk k z - sum(0..N-1) (\n. p410d_fkc k n * z pow n)) <=
         abs(p410d_fkc k N * z pow N) / (&1 - q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. p410d_fkc k n * z pow n`; `N:num`; `q:real`] NS_T46P410D_TAIL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_POW_ADD; REAL_POW_1] THEN
    MP_TAC(SPECL [`k:num`; `n:num`] NS_T46P410D_FKC_RATIO) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `abs(p410d_fkc k (n + 1)) * abs z pow n * abs z =
      (abs(p410d_fkc k (n + 1)) * abs z pow n) * abs z /\
      q * (abs(p410d_fkc k (n + 1)) * &2 * &(n + 1) * &(n + k + 2)) * abs z pow n =
      (abs(p410d_fkc k (n + 1)) * abs z pow n) * (q * &2 * &(n + 1) * &(n + k + 2))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_POW_LE];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o BETA_RULE)) THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> abs a <= c ==> abs b <= c`) THEN
  MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
  MP_TAC(ISPECL [`\n. p410d_fkc k n * z pow n`; `p410d_fk k z`; `0`; `N:num`]
                REAL_SUMS_OFFSET) THEN
  REWRITE_TAC[NS_T46P410D_FK_ALT; REAL_SUMS_INFSUM; NS_T46P410D_FK_DERIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Explicit partial sums of f0 and f0' with tail bounds.                     *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410D_PROD_LB = prove
 (`!n k a b. a <= n + 1 /\ b <= n + k + 2
             ==> &2 * &a * &b <= &2 * &(n + 1) * &(n + k + 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
  REPEAT(MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC) THEN ASM_ARITH_TAC);;

let NS_T46P410D_F0_SPLIT3 = prove
 (`!z. &0 <= z /\ z <= &41 / &10
       ==> abs(p410_f0 z - (&1 - z / &4 + z pow 2 / &48 - z pow 3 / &1152)) <=
           z pow 4 / &42000`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_T46P410D_F0_FK] THEN
  MP_TAC(SPECL [`0`; `4`; `z:real`; `&41 / &600`] NS_T46P410D_FK_SPLIT) THEN
  ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[ARITH] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`n:num`; `0`; `5`; `6`] NS_T46P410D_PROD_LB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  REWRITE_TAC[p410d_fkc] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN `&0 <= z pow 4` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* The lower bound of (B.11), with 1/4 in place of .265, and f0 <= 1.      *)
let NS_T46P410D_F0_BOUNDS = prove
 (`!z. &0 <= z /\ z <= &41 / &10 ==> &1 / &4 <= p410_f0 z /\ p410_f0 z <= &1`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:real` NS_T46P410D_F0_SPLIT3) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `z pow 4 <= (&41 / &10) pow 4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ABBREV_TAC `s = &41 / &10 - z` THEN
    SUBGOAL_THEN `z = &41 / &10 - s /\ &0 <= s /\ &0 <= s pow 2 /\ &0 <= s pow 3`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `z pow 4 <= (&41 / &10) pow 4` THEN
    UNDISCH_TAC `abs(p410_f0 z - (&1 - z / &4 + z pow 2 / &48 - z pow 3 / &1152)) <=
                 z pow 4 / &42000` THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    UNDISCH_TAC `&0 <= s` THEN UNDISCH_TAC `&0 <= s pow 2` THEN UNDISCH_TAC `&0 <= s pow 3` THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `z pow 2 <= &41 / &10 * z /\ &0 <= z pow 3 /\
                  z pow 4 <= (&41 / &10) pow 3 * z`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `z pow 4 = z pow 3 * z` SUBST1_TAC THENL
         [REWRITE_TAC[num_CONV `4`; real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `abs(p410_f0 z - (&1 - z / &4 + z pow 2 / &48 - z pow 3 / &1152)) <=
                 z pow 4 / &42000` THEN
    UNDISCH_TAC `z pow 2 <= &41 / &10 * z` THEN UNDISCH_TAC `&0 <= z pow 3` THEN
    UNDISCH_TAC `z pow 4 <= (&41 / &10) pow 3 * z` THEN UNDISCH_TAC `&0 <= z` THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The three theorems of group (A).                                          *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410D_F0_TERMS = prove
 (`!x. (\n. (--(x / &2)) pow n / (&(FACT n) * &(FACT(n + 1)))) =
       (\n. p410d_fkc 0 n * x pow n)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; p410d_fkc; ADD_CLAUSES] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `(--(x / &2)) pow n = (--(&1 / &2)) pow n * x pow n` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_T46P410D_F0_SUMS = prove
 (`!x. ((\n. (--(x / &2)) pow n / (&(FACT n) * &(FACT(n + 1)))) real_sums p410_f0 x) (from 0)`,
  GEN_TAC THEN REWRITE_TAC[p410_f0; REAL_SUMS_INFSUM; NS_T46P410D_F0_TERMS] THEN
  REWRITE_TAC[NS_T46P410D_FK_DERIV]);;

let NS_T46P410D_F0_SMOOTH = prove
 (`smooth_map_on (:real^1) (lift o p410_f0 o drop)`,
  SUBGOAL_THEN `p410_f0 = p410d_fk 0` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_T46P410D_F0_FK]; REWRITE_TAC[NS_T46P410D_FK_SMOOTH]]);;

let NS_T46P410D_F0_POS = prove
 (`!x. &0 <= x /\ x <= &41 / &10 ==> &1 / &4 <= p410_f0 x`,
  MESON_TAC[NS_T46P410D_F0_BOUNDS]);;

