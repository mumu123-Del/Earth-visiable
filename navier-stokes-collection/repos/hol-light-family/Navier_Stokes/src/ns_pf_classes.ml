(* ========================================================================= *)
(* File ns_pf_classes.ml: Proposition 6.6 of the paper, the                  *)
(* calculus of the coefficient classes M_alpha (ns_mcls) and W_alpha         *)
(* (ns_wcls, ns_wcls_cut): sums, products M.M, M.W, W.W, the zero harmonic   *)
(* W.conj(W) in M, coordinate derivatives and the chart operators (6.32).    *)
(*                                                                           *)
(* Fragment f0: generic lemmas on the weighted bounds ns_wbound: a pointwise *)
(* bilinear Leibniz estimate, finiteness of the multi-indices of bounded     *)
(* length, uniform constants up to a given order, sums, bilinear products,   *)
(* weights, exponents, scalar factors, derivatives, reindexing.              *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Partial derivatives of a bilinear combination, and the Leibniz estimate  *)
(* at one point (all multi-indices up to order m).                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_PARTIAL_BILINEAR = prove
 (`!(h:real^P->real^Q->real^R) (f:real^M->real^P) (g:real^M->real^Q) i x.
    bilinear h /\ f differentiable (at x) /\ g differentiable (at x)
    ==> partial_derivative i (\y. h (f y) (g y)) x =
        h (f x) (partial_derivative i g x) + h (partial_derivative i f x) (g x)`,
  REWRITE_TAC[FRECHET_DERIVATIVE_WORKS; partial_derivative] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real^P->real^Q->real^R`; `f:real^M->real^P`; `g:real^M->real^Q`;
                 `frechet_derivative (f:real^M->real^P) (at x)`;
                 `frechet_derivative (g:real^M->real^Q) (at x)`; `x:real^M`]
         HAS_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th]));;

let NS_PF_CLASSES_PARTIAL_BILINEAR_OPEN = prove
 (`!(h:real^P->real^Q->real^R) (U:real^M->bool) (f:real^M->real^P) (g:real^M->real^Q) i.
    bilinear h /\ open U /\ smooth_map_on U f /\ smooth_map_on U g
    ==> !y. y IN U
            ==> partial_derivative i (\y. h (f y) (g y)) y =
                h (f y) (partial_derivative i g y) + h (partial_derivative i f y) (g y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_PARTIAL_BILINEAR THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `U:real^M->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_CLASSES_LEIBNIZ_ARITH = prove
 (`!m K A B a b. &0 <= K /\ &0 <= a /\ a <= A /\ &0 <= b /\ b <= B
                 ==> K * a * b <= &2 pow m * K * A * B`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `K * A * B:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_POW_LE_1; REAL_OF_NUM_LE; ARITH_RULE `1 <= 2`] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_CLASSES_LEIBNIZ_AT = prove
 (`!m (h:real^P->real^Q->real^R) K (U:real^M->bool) x.
    open U /\ x IN U /\ bilinear h /\ &0 <= K /\
    (!u v. norm(h u v) <= K * norm u * norm v)
    ==> !(f:real^M->real^P) (g:real^M->real^Q) A B.
          smooth_map_on U f /\ smooth_map_on U g /\
          (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m
               ==> norm(iterated_partial l f x) <= A) /\
          (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m
               ==> norm(iterated_partial l g x) <= B)
          ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m
                  ==> norm(iterated_partial l (\y. h (f y) (g y)) x) <= &2 pow m * K * A * B`,
  INDUCT_TAC THENL
   [MAP_EVERY X_GEN_TAC [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`] THEN
    STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`f:real^M->real^P`; `g:real^M->real^Q`; `A:real`; `B:real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "bf") (LABEL_TAC "bg")))) THEN
    SUBGOAL_THEN `norm((f:real^M->real^P) x) <= A /\ norm((g:real^M->real^Q) x) <= B`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "bf" (MP_TAC o SPEC `[]:num list`);
        USE_THEN "bg" (MP_TAC o SPEC `[]:num list`)] THEN
      REWRITE_TAC[ALL; LENGTH; LE_0; iterated_partial];
      ALL_TAC] THEN
    REWRITE_TAC[LE; LENGTH_EQ_NIL] THEN X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[iterated_partial] THEN
    TRANS_TAC REAL_LE_TRANS `K * norm((f:real^M->real^P) x) * norm((g:real^M->real^Q) x)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CLASSES_LEIBNIZ_ARITH THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:real^M->real^P`; `g:real^M->real^Q`; `A:real`; `B:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bf") (LABEL_TAC "bg")))) THEN
  SUBGOAL_THEN `norm((f:real^M->real^P) x) <= A /\ norm((g:real^M->real^Q) x) <= B`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "bf" (MP_TAC o SPEC `[]:num list`);
      USE_THEN "bg" (MP_TAC o SPEC `[]:num list`)] THEN
    REWRITE_TAC[ALL; LENGTH; LE_0; iterated_partial];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN
  DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[iterated_partial] THEN DISCH_THEN(K ALL_TAC) THEN
    TRANS_TAC REAL_LE_TRANS `K * norm((f:real^M->real^P) x) * norm((g:real^M->real^Q) x)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CLASSES_LEIBNIZ_ARITH THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; NS_JET_ITERATED_PARTIAL_SNOC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l' (partial_derivative i (\y. (h:real^P->real^Q->real^R) ((f:real^M->real^P) y) ((g:real^M->real^Q) y))) x =
    iterated_partial l' (\y. h (f y) (partial_derivative i g y)) x +
    iterated_partial l' (\y. h (partial_derivative i f y) (g y)) x`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `iterated_partial l'
        (\y. (h:real^P->real^Q->real^R) ((f:real^M->real^P) y) (partial_derivative i (g:real^M->real^Q) y) +
             h (partial_derivative i f y) (g y)) x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `U:real^M->bool` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CLASSES_PARTIAL_BILINEAR_OPEN THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l':num list`; `U:real^M->bool`;
                     `\y. (h:real^P->real^Q->real^R) ((f:real^M->real^P) y) (partial_derivative i (g:real^M->real^Q) y)`;
                     `\y. (h:real^P->real^Q->real^R) (partial_derivative i (f:real^M->real^P) y) ((g:real^M->real^Q) y)`]
             NS_JET_ITERATED_PARTIAL_ADD) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_BILINEAR_OPEN THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
        DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC m * K * A * B = &2 pow m * K * A * B + &2 pow m * K * A * B`
  SUBST1_TAC THENL [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:real^R) <= A /\ norm(b:real^R) <= B ==> norm(a + b) <= A + B`) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:real^M->real^P`; `partial_derivative i (g:real^M->real^Q)`;
                               `A:real`; `B:real`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN USE_THEN "bf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "bg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`partial_derivative i (f:real^M->real^P)`; `g:real^M->real^Q`;
                               `A:real`; `B:real`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "bf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC;
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN USE_THEN "bg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many multi-indices of bounded length; merging finitely many     *)
(* monotone bounds.                                                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_MULTI_FINITE = prove
 (`!d m. FINITE {l:num list | ALL (\i. 1 <= i /\ i <= d) l /\ LENGTH l <= m}`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{[]:num list}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING; LE; LENGTH_EQ_NIL] THEN MESON_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `([]:num list) INSERT
                IMAGE (\p:num#(num list). CONS (FST p) (SND p))
                  ((1..d) CROSS {l:num list | ALL (\i. 1 <= i /\ i <= d) l /\ LENGTH l <= m})` THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_NUMSEG] THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LENGTH; NOT_CONS_NIL; CONS_11; LE_SUC] THEN
    MESON_TAC[]]);;

let NS_PF_CLASSES_FINITE_MERGE = prove
 (`!(P:B->real->num->bool) k.
    FINITE k /\
    (!j C C' b b'. P j C b /\ C <= C' /\ b <= b' ==> P j C' b') /\
    (!j. j IN k ==> ?C b. P j C b)
    ==> ?C b. &0 <= C /\ !j. j IN k ==> P j C b`,
  GEN_TAC THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mono") MP_TAC)) THEN
  UNDISCH_TAC `FINITE(k:B->bool)` THEN SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
    REWRITE_TAC[NOT_IN_EMPTY; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `k:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "ex") THEN
  REMOVE_THEN "IH" MP_TAC THEN ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "ex" (MP_TAC o SPEC `a:B`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `b2:num`)) THEN
  MAP_EVERY EXISTS_TAC [`max C1 C2`; `MAX b1 b2`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `j:B` THEN STRIP_TAC THENL
   [USE_THEN "mono" MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`C2:real`; `b2:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ARITH_TAC];
    USE_THEN "mono" MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`C1:real`; `b1:num`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Weighted bounds: uniform constants up to a given order.  Here and below   *)
(* t = S lg >= 1 and w >= 0 on the domain, E > 0.                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_WB_MONO_ARITH = prove
 (`!C C' e t w b b'.
     &0 <= C /\ C <= C' /\ &0 <= e /\ &1 <= t /\ &0 <= w /\ b <= b'
     ==> C * e * t pow b * w <= C' * e * t pow b' * w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= t pow b /\ t pow b <= t pow b'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
                    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_CLASSES_WB_UNIFORM = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N).
    ns_wbound s E S lg w alpha f /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j)
    ==> !m. ?C b. &0 <= C /\
          !l j x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s j
                  ==> norm(iterated_partial l (f j) x) <=
                      C * E j rpow alpha * (S j * lg j x) pow b * w j x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dom") (LABEL_TAC "E"))) THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`\l C b. &0 <= C /\
             !j x. (x:real^M) IN s j
                   ==> norm(iterated_partial l ((f:A->real^M->real^N) j) x) <=
                       C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b *
                       (w:A->real^M->real) j x`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m}`]
   NS_PF_CLASSES_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_CLASSES_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num list`; `C:real`; `C':real`; `b:num`; `b':num`] THEN
      STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b *
        (w:A->real^M->real) j x` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_PF_CLASSES_WB_MONO_ARITH THEN
      ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
      MAP_EVERY EXISTS_TAC [`abs C`; `b:num`] THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b *
        (w:A->real^M->real) j x` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_ABS_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_LE THEN
      USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    MESON_TAC[]]);;

(* Every multi-index of bounded order: the converse direction.               *)
let NS_PF_CLASSES_WB_OF_UNIFORM = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N).
    (!m. ?C b. !l j x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s j
                       ==> norm(iterated_partial l (f j) x) <=
                           C * E j rpow alpha * (S j * lg j x) pow b * w j x)
    ==> ns_wbound s E S lg w alpha f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_wbound] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH(l:num list)`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  ASM_SIMP_TAC[LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Closure of weighted bounds: sums, bilinear products, weights, exponents, *)
(* scalar factors, derivatives, reindexing, local equality.                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_WB_ADD = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) g.
    (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j) /\ smooth_map_on (U j) (g j)) /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
    ns_wbound s E S lg w alpha f /\ ns_wbound s E S lg w alpha g
    ==> ns_wbound s E S lg w alpha (\j x. f j x + g j x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "dom")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "wf") (LABEL_TAC "wg"))))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `f:A->real^M->real^N`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `g:A->real^M->real^N`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ug") THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  USE_THEN "ug" (X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`C1 + C2:real`; `MAX b1 b2`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "U" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  SUBGOAL_THEN `(x:real^M) IN U(j:A)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (f:A->real^M->real^N) j x + g j x) x =
    iterated_partial l (f j) x + iterated_partial l (g j) x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `(U:A->real^M->bool) j`; `(f:A->real^M->real^N) j`;
                   `(g:A->real^M->real^N) j`] NS_JET_ITERATED_PARTIAL_ADD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < (E:A->real) j rpow alpha` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(iterated_partial l ((f:A->real^M->real^N) j) x) +
    norm(iterated_partial l ((g:A->real^M->real^N) j) x)` THEN
  REWRITE_TAC[NORM_TRIANGLE] THEN
  TRANS_TAC REAL_LE_TRANS
   `C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
    (w:A->real^M->real) j x +
    C2 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b2 *
    (w:A->real^M->real) j x` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WB_MONO_ARITH THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_RULE `b1 <= MAX b1 b2 /\ b2 <= MAX b1 b2`] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_CLASSES_WB_BILINEAR = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w1 w2 alpha beta
    (h:real^P->real^Q->real^R) (f:A->real^M->real^P) (g:A->real^M->real^Q).
    bilinear h /\
    (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j) /\ smooth_map_on (U j) (g j)) /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w1 j x /\ &0 <= w2 j x) /\ (!j. &0 < E j) /\
    ns_wbound s E S lg w1 alpha f /\ ns_wbound s E S lg w2 beta g
    ==> ns_wbound s E S lg (\j x. w1 j x * w2 j x) (alpha + beta) (\j x. h (f j x) (g j x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "dom")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "wf") (LABEL_TAC "wg")))))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w1:A->real^M->real`; `alpha:real`; `f:A->real^M->real^P`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w2:A->real^M->real`; `beta:real`; `g:A->real^M->real^Q`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "ug") THEN
  FIRST_ASSUM(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC o MATCH_MP BILINEAR_BOUNDED_POS) THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  USE_THEN "ug" (X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow (LENGTH(l:num list)) * K * C1 * C2`; `b1 + b2:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "U" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  SUBGOAL_THEN `(x:real^M) IN U(j:A)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`LENGTH(l:num list)`; `h:real^P->real^Q->real^R`; `K:real`;
                 `(U:A->real^M->bool) j`; `x:real^M`] NS_PF_CLASSES_LEIBNIZ_AT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(f:A->real^M->real^P) j`; `(g:A->real^M->real^Q) j`;
    `C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
     (w1:A->real^M->real) j x`;
    `C2 * (E:A->real) j rpow beta * ((S:A->real) j * (lg:A->real^M->real) j x) pow b2 *
     (w2:A->real^M->real) j x`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
  ASM_SIMP_TAC[RPOW_ADD; REAL_POW_ADD] THEN REAL_ARITH_TAC);;

let NS_PF_CLASSES_WB_WEIGHT = prove
 (`!(s:A->real^M->bool) E S lg w w' alpha (f:A->real^M->real^N).
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x /\ w j x <= w' j x) /\ (!j. &0 < E j) /\
    ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w' alpha f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dom") (CONJUNCTS_THEN2 (LABEL_TAC "E") (LABEL_TAC "wf"))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `f:A->real^M->real^N`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`C1:real`; `b1:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
    (w:A->real^M->real) j x` THEN
  ASM_SIMP_TAC[LE_REFL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC);;

let NS_PF_CLASSES_WB_ALPHA = prove
 (`!(s:A->real^M->bool) E S lg w alpha beta (f:A->real^M->real^N).
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j /\ E j <= &1) /\
    beta <= alpha /\ ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w beta f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dom") (CONJUNCTS_THEN2 (LABEL_TAC "E")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wf")))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `f:A->real^M->real^N`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`C1:real`; `b1:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "E" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  TRANS_TAC REAL_LE_TRANS
   `C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
    (w:A->real^M->real) j x` THEN
  ASM_SIMP_TAC[LE_REFL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_MONO_INV] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC);;

let NS_PF_CLASSES_ITERATED_PARTIAL_CMUL = prove
 (`!l (U:real^M->bool) c (f:real^M->real^N).
    open U /\ smooth_map_on U f
    ==> !x. x IN U ==> iterated_partial l (\x. c % f x) x = c % iterated_partial l f x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  MAP_EVERY X_GEN_TAC [`U:real^M->bool`; `c:real`; `f:real^M->real^N`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `partial_derivative h (\y. c % iterated_partial t (f:real^M->real^N) y) (x:real^M)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `U:real^M->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_PF_CLASSES_WB_CMUL = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha gamma (c:A->real) K (f:A->real^M->real^N).
    (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
    (!j. ~(s j = {}) ==> abs(c j) <= K * E j rpow gamma) /\
    ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w (alpha + gamma) (\j x. c j % f j x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "dom")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "wf"))))) THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `E:A->real`; `S:A->real`; `lg:A->real^M->real`;
                 `w:A->real^M->real`; `alpha:real`; `f:A->real^M->real^N`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "uf") THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "uf" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) o
                 SPEC `LENGTH(l:num list)`) THEN
  MAP_EVERY EXISTS_TAC [`abs K * C1`; `b1:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "U" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  SUBGOAL_THEN `(x:real^M) IN U(j:A)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (c:A->real) j % (f:A->real^M->real^N) j x) x =
    c j % iterated_partial l (f j) x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `(U:A->real^M->bool) j`; `(c:A->real) j`;
                   `(f:A->real^M->real^N) j`] NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "dom" (MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < (E:A->real) j rpow alpha /\ &0 < (E:A->real) j rpow gamma` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((c:A->real) j) <= abs K * (E:A->real) j rpow gamma` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `K * (E:A->real) j rpow gamma` THEN CONJ_TAC THENL
     [USE_THEN "c" MATCH_MP_TAC THEN ASM SET_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `(abs K * (E:A->real) j rpow gamma) *
    (C1 * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j x) pow b1 *
     (w:A->real^M->real) j x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; LE_REFL];
    ASM_SIMP_TAC[RPOW_ADD] THEN REAL_ARITH_TAC]);;

let NS_PF_CLASSES_WB_PARTIAL = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) i.
    1 <= i /\ i <= dimindex(:M) /\ ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w alpha (\j. partial_derivative i (f j))`,
  REWRITE_TAC[ns_wbound] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND l [i:num]`) THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; NS_JET_ITERATED_PARTIAL_SNOC]);;

let NS_PF_CLASSES_WB_REINDEX = prove
 (`!(s:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) (s':B->real^M->bool) (sg:B->A).
    ns_wbound s E S lg w alpha f /\ (!j x. x IN s' j ==> x IN s (sg j))
    ==> ns_wbound s' (\j. E(sg j)) (\j. S(sg j)) (\j. lg(sg j)) (\j. w(sg j)) alpha (\j. f(sg j))`,
  REWRITE_TAC[ns_wbound] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN ASM_MESON_TAC[]);;

let NS_PF_CLASSES_WB_LOCAL = prove
 (`!(s:A->real^M->bool) (V:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) f'.
    (!j. open (V j) /\ s j SUBSET V j /\ (!x. x IN V j ==> f j x = f' j x)) /\
    ns_wbound s E S lg w alpha f
    ==> ns_wbound s E S lg w alpha f'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "V") (LABEL_TAC "wf")) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  REMOVE_THEN "wf" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:A` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:real^M` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
  EXISTS_TAC `(V:A->real^M->bool) j` THEN
  USE_THEN "V" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* ========================================================================= *)
(* Fragment f1: the fixed data and the shell.  Exponent and shell facts from *)
(* ns69_fixed; the chart domain, the lifted domain and the shell are open;   *)
(* the flat weight is in (0,1] and the growth factor S lg is >= 1 on the     *)
(* shell; smoothness of q and X on the chart domain.                         *)
(* ========================================================================= *)

let NS_PF_CLASSES_FIXED_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c /\
         &0 < ns69_aa c /\ &0 < ns69_ab c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_leading_profiles] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Flat weight and edge distance (adapted from NS_BP_EXPW_LE1,               *)
(* NS_BP_LOG_RATIO, NS_BP_FLATW_EQ, NS_BP_FLATW_BOUNDS, NS_BP_DELTA_BOUNDS   *)
(* of ns_t46_asm.ml).                                                        *)

let NS_PF_CLASSES_EXPW_LE1 = prove
 (`!c y. &0 <= c ==> exp(--(c / y pow 2)) <= &1`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_LE_POW_2]);;

let NS_PF_CLASSES_LOG_RATIO = prove
 (`!x y. &0 < x /\ &0 < y ==> (&0 < log(x / y) <=> y < x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LT] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_1] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID];
    DISCH_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]]);;

let NS_PF_CLASSES_FLATW_EQ = prove
 (`!aa ab Xa Xb X.
     Xa < X /\ X < Xb
     ==> ns_flatw aa ab Xa Xb X =
         exp(--(aa / log(X / Xa) pow 2)) * exp(--(ab / log(Xb / X) pow 2))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_flatw; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_CLASSES_FLATW_BOUNDS = prove
 (`!aa ab Xa Xb X.
     &0 <= aa /\ &0 <= ab /\ Xa < X /\ X < Xb
     ==> &0 < ns_flatw aa ab Xa Xb X /\
         ns_flatw aa ab Xa Xb X <= exp(--(aa / log(X / Xa) pow 2)) /\
         ns_flatw aa ab Xa Xb X <= exp(--(ab / log(Xb / X) pow 2)) /\
         ns_flatw aa ab Xa Xb X <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_FLATW_EQ] THEN
  MP_TAC(SPECL [`aa:real`; `log(X / Xa)`] NS_PF_CLASSES_EXPW_LE1) THEN
  MP_TAC(SPECL [`ab:real`; `log(Xb / X)`] NS_PF_CLASSES_EXPW_LE1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `--(aa / log(X / Xa) pow 2)` REAL_EXP_POS_LT) THEN
  MP_TAC(SPEC `--(ab / log(Xb / X) pow 2)` REAL_EXP_POS_LT) THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_PF_CLASSES_DELTA_BOUNDS = prove
 (`!Xa Xb X. &0 < Xa /\ Xa < X /\ X < Xb
             ==> &0 < ns_delta Xa Xb X /\ ns_delta Xa Xb X <= &1 /\
                 ns_delta Xa Xb X <= log(X / Xa) /\ ns_delta Xa Xb X <= log(Xb / X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:real`; `Xa:real`] NS_PF_CLASSES_LOG_RATIO) THEN
  MP_TAC(SPECL [`Xb:real`; `X:real`] NS_PF_CLASSES_LOG_RATIO) THEN
  SUBGOAL_THEN `&0 < X /\ &0 < Xb` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_delta] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of q and X; the chart domain and the lifted domain are open.   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_LINEAR_ZT = prove
 (`linear (\x:real^3. vector[x$2; x$3]:real^2)`,
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT]);;

let NS_PF_CLASSES_OPEN_T = prove
 (`open {x:real^3 | &0 < x$3}`,
  MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
  REWRITE_TAC[real_gt]);;

let NS_PF_CLASSES_QS_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {x:real^3 | &0 < x$3} (\x. lift(ns_qs h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(ns_qs h x)) =
    (\w:real^2. lift(ns_q h (w$1) (w$2))) o (\x:real^3. vector[x$2; x$3]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_qs; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
  ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; NS_PF_CLASSES_OPEN_T] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    REWRITE_TAC[NS_PF_CLASSES_OPEN_T; NS_PF_CLASSES_LINEAR_ZT]]);;

let NS_PF_CLASSES_OPEN_CDOM = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open(ns_cdom h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_cdom h =
    {x:real^3 | x$1 > &0} INTER
    {x:real^3 | x IN {x:real^3 | &0 < x$3} /\
                lift(ns_qs h x) IN ({y:real^1 | y$1 > inv(&4)} INTER {y:real^1 | y$1 < &4})}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_cdom; EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  REWRITE_TAC[NS_PF_CLASSES_OPEN_T] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN MATCH_MP_TAC NS_PF_CLASSES_QS_SMOOTH THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]]);;

let NS_PF_CLASSES_OPEN_LDOM = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open(ns_ldom h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ldom] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM; LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_CLASSES_CDOM_T = prove
 (`!h. ns_cdom h SUBSET {x:real^3 | &0 < x$3}`,
  REWRITE_TAC[ns_cdom; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_CLASSES_XC_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> smooth_map_on (ns_cdom h) (\x. lift(ns_Xc h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_cdom h) (\x. lift(ns_qs h x))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_CDOM_T; NS_PF_CLASSES_QS_SMOOTH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_cdom h`; `\x:real^3. lift(drop(lift(x$1)) pow 2)`;
                 `\x:real^3. lift(&2 * drop(lift(ns_qs h x)))`] SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM; LIFT_DROP; ns_Xc] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns_cdom h`; `\x:real^3. lift(x$1)`; `2`] SMOOTH_MAP_ON_LIFT_POW) THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM; SMOOTH_MAP_ON_LIFT_COORDINATE; LIFT_DROP];
    MP_TAC(ISPECL [`ns_cdom h`; `&2`; `\x:real^3. lift(ns_qs h x)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM; LIFT_DROP];
    REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

let NS_PF_CLASSES_XC_CONTINUOUS = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> (\p:real^(3,2)finite_sum. lift(ns_Xc h (fstcart p))) continuous_on ns_ldom h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
  SUBGOAL_THEN
   `(\p:real^(3,2)finite_sum. lift(ns_Xc h (fstcart p))) =
    (\x. lift(ns_Xc h x)) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom h` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; NS_PF_CLASSES_OPEN_CDOM; NS_PF_CLASSES_XC_SMOOTH] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; LINEAR_FSTCART]]);;

(* ------------------------------------------------------------------------- *)
(* The shell under the fixed data: weights in (0,1], growth factor >= 1.     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_SHELL = prove
 (`!(c:ns69ctx) p. ns69_fixed c /\ p IN ns_cshell c
     ==> p IN ns_ldom (ns69_h c) /\
         ns69_Xa c < ns_Xc (ns69_h c) (fstcart p) /\ ns_Xc (ns69_h c) (fstcart p) < ns69_Xb c /\
         &0 < ns_shellw c p /\ ns_shellw c p <= &1 /\ &1 <= ns_shelld c p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  UNDISCH_TAC `p IN ns_cshell c` THEN
  REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_shellw; ns_shelld] THEN
  MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`;
                `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))`] NS_PF_CLASSES_FLATW_BOUNDS) THEN
  MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`;
                `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))`] NS_PF_CLASSES_DELTA_BOUNDS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]);;

let NS_PF_CLASSES_GROWTH = prove
 (`!(c:ns69ctx) n p. ns69_fixed c /\ 1 <= n /\ p IN ns_cshell c ==> &1 <= ns_bS n * ns_shelld c p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_CLASSES_BEPS = prove
 (`!h n. &0 < h ==> &0 < ns_beps h n /\ ns_beps h n <= &1`,
  REWRITE_TAC[ns_beps; ns_bQ] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN
    SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
    MATCH_MP_TAC RPOW_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC]);;

(* The data of the mean class as a weighted bound, packaged.                 *)
let NS_PF_CLASSES_MDOM = prove
 (`!(c:ns69ctx) n0. ns69_fixed c /\ 1 <= n0
    ==> open(ns_ldom (ns69_h c)) /\
        (!n. (if n0 <= n then ns_cshell c else {}) SUBSET ns_ldom (ns69_h c)) /\
        (!n p. p IN (if n0 <= n then ns_cshell c else {})
               ==> &1 <= ns_bS n * ns_shelld c p /\ &0 <= ns_shellw c p /\
                   &0 < ns_shellw c p /\ ns_shellw c p <= &1) /\
        (!n. &0 < ns_beps (ns69_h c) n /\ ns_beps (ns69_h c) n <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[EMPTY_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[NS_PF_CLASSES_SHELL];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_GROWTH) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]]);;

let NS_PF_CLASSES_SMOOTH_EMPTY = prove
 (`!f:real^M->real^N. smooth_map_on {} f`,
  REWRITE_TAC[smooth_map_on] THEN
  SUBGOAL_THEN `!n (f:real^M->real^N). continuously_differentiable n {} f`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_0; CONTINUOUS_ON_EMPTY;
                                  CONTINUOUSLY_DIFFERENTIABLE_SUC; NOT_IN_EMPTY] THEN
  GEN_TAC THEN EXISTS_TAC `\(x:real^M) (h:real^M). vec 0:real^N` THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Z^2-periodicity: sums, scalar multiples, bilinear combinations, functions *)
(* of the slow point only, partial derivatives.                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_ZPER_ADD = prove
 (`!(f:real^(3,2)finite_sum->real^N) g. ns_zper f /\ ns_zper g ==> ns_zper (\p. f p + g p)`,
  REWRITE_TAC[ns_zper] THEN MESON_TAC[]);;

let NS_PF_CLASSES_ZPER_CMUL = prove
 (`!(f:real^(3,2)finite_sum->real^N) c. ns_zper f ==> ns_zper (\p. c % f p)`,
  REWRITE_TAC[ns_zper] THEN MESON_TAC[]);;

let NS_PF_CLASSES_ZPER_BILINEAR = prove
 (`!(h:real^P->real^Q->real^R) (f:real^(3,2)finite_sum->real^P) (g:real^(3,2)finite_sum->real^Q).
     ns_zper f /\ ns_zper g ==> ns_zper (\p. h (f p) (g p))`,
  REWRITE_TAC[ns_zper] THEN MESON_TAC[]);;

let NS_PF_CLASSES_ZPER_FST = prove
 (`!(f:real^(3,2)finite_sum->real^N).
     (!p q. fstcart p = fstcart q ==> f p = f q) ==> ns_zper f`,
  REWRITE_TAC[ns_zper; ns_tshift] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART]);;

let NS_PF_CLASSES_TSHIFT_ADD = prove
 (`!a (p:real^(3,2)finite_sum). ns_tshift a p = p + pastecart (vec 0) a`,
  REWRITE_TAC[ns_tshift; PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART;
              FSTCART_ADD; SNDCART_ADD; VECTOR_ADD_RID]);;

let NS_PF_CLASSES_ZVEC_NEG = prove
 (`!a. ns_zvec a ==> ns_zvec (--a)`,
  SIMP_TAC[ns_zvec; VECTOR_NEG_COMPONENT; INTEGER_NEG]);;

let NS_PF_CLASSES_TSHIFT_NEG = prove
 (`!a (p:real^(3,2)finite_sum). ns_tshift (--a) (ns_tshift a p) = p`,
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART;
              VECTOR_ARITH `(x + a) + --a = x:real^N`; PASTECART_FST_SND]);;

let NS_PF_CLASSES_ZPER_HAS_DERIVATIVE = prove
 (`!(f:real^(3,2)finite_sum->real^N) D p a.
     ns_zper f /\ ns_zvec a /\ (f has_derivative D) (at (ns_tshift a p))
     ==> (f has_derivative D) (at p)`,
  REWRITE_TAC[ns_zper] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `((f:real^(3,2)finite_sum->real^N) has_derivative D) (at (ns_tshift a p))` THEN
  REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:real^(3,2)finite_sum->real^N) = (\z. f(z + pastecart (vec 0) a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^(3,2)finite_sum` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:real^(3,2)finite_sum`; `a:real^2`]) THEN
    ASM_REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD] THEN MESON_TAC[];
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSLATION THEN ASM_REWRITE_TAC[]]);;

let NS_PF_CLASSES_ZPER_PARTIAL = prove
 (`!(f:real^(3,2)finite_sum->real^N) i. ns_zper f ==> ns_zper (partial_derivative i f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_zper; partial_derivative] THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
  AP_THM_TAC THEN REWRITE_TAC[frechet_derivative] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `D:real^(3,2)finite_sum->real^N` THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_ZPER_HAS_DERIVATIVE THEN EXISTS_TAC `a:real^2` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_CLASSES_ZPER_HAS_DERIVATIVE THEN EXISTS_TAC `--a:real^2` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_NEG; NS_PF_CLASSES_TSHIFT_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* The mean class asks for Z^2-periodicity on a set (the                     *)
(* lifted domain) only, in the explicit form                                 *)
(*   !p a. p IN s /\ ns_zvec a ==> f (ns_tshift a p) = f p.                  *)
(* Its closure rules: from global periodicity, sums, scalar multiples,       *)
(* bilinear products, and (on an open shift-invariant set) derivatives.      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_TSHIFT_LDOM = prove
 (`!h a p. ns_tshift a p IN ns_ldom h <=> p IN ns_ldom h`,
  REWRITE_TAC[ns_tshift; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]);;

let NS_PF_CLASSES_LZPER_OF_ZPER = prove
 (`!s (f:real^(3,2)finite_sum->real^N).
     ns_zper f ==> !p a. p IN s /\ ns_zvec a ==> f (ns_tshift a p) = f p`,
  SIMP_TAC[ns_zper]);;

let NS_PF_CLASSES_LZPER_ADD = prove
 (`!s (f:real^(3,2)finite_sum->real^N) g.
     (!p a. p IN s /\ ns_zvec a ==> f (ns_tshift a p) = f p) /\
     (!p a. p IN s /\ ns_zvec a ==> g (ns_tshift a p) = g p)
     ==> !p a. p IN s /\ ns_zvec a ==> f (ns_tshift a p) + g (ns_tshift a p) = f p + g p`,
  SIMP_TAC[]);;

let NS_PF_CLASSES_LZPER_CMUL = prove
 (`!s (f:real^(3,2)finite_sum->real^N) c.
     (!p a. p IN s /\ ns_zvec a ==> f (ns_tshift a p) = f p)
     ==> !p a. p IN s /\ ns_zvec a ==> c % f (ns_tshift a p) = c % f p`,
  SIMP_TAC[]);;

let NS_PF_CLASSES_LZPER_BILINEAR = prove
 (`!s (h:real^P->real^Q->real^R) (f:real^(3,2)finite_sum->real^P) (g:real^(3,2)finite_sum->real^Q).
     (!p a. p IN s /\ ns_zvec a ==> f (ns_tshift a p) = f p) /\
     (!p a. p IN s /\ ns_zvec a ==> g (ns_tshift a p) = g p)
     ==> !p a. p IN s /\ ns_zvec a ==> h (f (ns_tshift a p)) (g (ns_tshift a p)) = h (f p) (g p)`,
  SIMP_TAC[]);;

let NS_PF_CLASSES_LZPER_MUL = prove
 (`!s (f:real^(3,2)finite_sum->real^1) (g:real^(3,2)finite_sum->real^N).
     (!p a. p IN s /\ ns_zvec a ==> f (ns_tshift a p) = f p) /\
     (!p a. p IN s /\ ns_zvec a ==> g (ns_tshift a p) = g p)
     ==> !p a. p IN s /\ ns_zvec a ==> drop(f (ns_tshift a p)) % g (ns_tshift a p) = drop(f p) % g p`,
  SIMP_TAC[]);;

(* Partial derivatives commute with translations of the argument.           *)
let NS_PF_CLASSES_TRANSLATE_PARTIAL = prove
 (`!(f:real^M->real^N) v p i.
     partial_derivative i f (p + v) = partial_derivative i (\q. f(q + v)) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[partial_derivative] THEN AP_THM_TAC THEN
  REWRITE_TAC[frechet_derivative] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `D:real^M->real^N` THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSLATION THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`\q:real^M. (f:real^M->real^N)(q + v)`; `D:real^M->real^N`; `--v:real^M`;
                   `p + v:real^M`] HAS_DERIVATIVE_TRANSLATION) THEN
    REWRITE_TAC[VECTOR_ARITH `(p + v) + --v:real^N = p`; VECTOR_ARITH `(z + --v) + v:real^N = z`] THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

let NS_PF_CLASSES_LZPER_PARTIAL = prove
 (`!s (f:real^(3,2)finite_sum->real^N) i.
     open s /\ (!p a. p IN s /\ ns_zvec a ==> ns_tshift a p IN s) /\
     (!p a. p IN s /\ ns_zvec a ==> f (ns_tshift a p) = f p)
     ==> !p a. p IN s /\ ns_zvec a
               ==> partial_derivative i f (ns_tshift a p) = partial_derivative i f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN
  STRIP_TAC THEN REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD; NS_PF_CLASSES_TRANSLATE_PARTIAL] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM NS_PF_CLASSES_TSHIFT_ADD] THEN ASM_SIMP_TAC[]);;

let NS_PF_CLASSES_LZPER_LDOM_PARTIAL = prove
 (`!h (f:real^(3,2)finite_sum->real^N) i.
     &0 < h /\ h < &1 / &2 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> f (ns_tshift a p) = f p)
     ==> !p a. p IN ns_ldom h /\ ns_zvec a
               ==> partial_derivative i f (ns_tshift a p) = partial_derivative i f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_LZPER_PARTIAL THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; NS_PF_CLASSES_TSHIFT_LDOM]);;

(* ------------------------------------------------------------------------- *)
(* Derivatives of a smooth function vanishing outside the shell vanish       *)
(* outside the shell: every such point is a limit, along the R direction,    *)
(* of points with an open neighbourhood outside the shell.                   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_CONTINUOUS_ZERO = prove
 (`!(g:real^M->real^N) p.
     g continuous (at p) /\ (!d. &0 < d ==> ?q. dist(q,p) < d /\ g q = vec 0) ==> g p = vec 0`,
  REWRITE_TAC[continuous_at] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "z")) THEN
  ASM_CASES_TAC `(g:real^M->real^N) p = vec 0` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "c" (MP_TAC o SPEC `norm((g:real^M->real^N) p)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NORM_POS_LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d"))) THEN
  USE_THEN "z" (MP_TAC o SPEC `d:real`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:real^M` STRIP_ASSUME_TAC) THEN
  USE_THEN "d" (MP_TAC o SPEC `q:real^M`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[dist; VECTOR_SUB_LZERO; NORM_NEG; REAL_LT_REFL]);;

let NS_PF_CLASSES_RSHIFT = prove
 (`!h (p:real^(3,2)finite_sum) s.
     fstcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2))$1 = fstcart p$1 + s /\
     fstcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2))$2 = fstcart p$2 /\
     fstcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2))$3 = fstcart p$3 /\
     sndcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2)) = sndcart p /\
     ns_qs h (fstcart (p + s % pastecart (basis 1:real^3) (vec 0:real^2))) = ns_qs h (fstcart p) /\
     dist(p + s % pastecart (basis 1:real^3) (vec 0:real^2), p) = abs s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; FSTCART_PASTECART;
              SNDCART_PASTECART; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_MUL_RZERO;
              VECTOR_ADD_RID; ns_qs] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_RID] THEN
  REWRITE_TAC[NORM_ARITH `dist(p + x:real^N, p) = norm x`; NORM_MUL; NORM_PASTECART_0] THEN
  SIMP_TAC[NORM_BASIS; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_CLASSES_PARTIAL_VANISH = prove
 (`!h Xa Xb (f:real^(3,2)finite_sum->real^N) i.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) f /\
     (!p. p IN ns_ldom h /\ ~(p IN ns_shell h Xa Xb) ==> f p = vec 0)
     ==> !p. p IN ns_ldom h /\ ~(p IN ns_shell h Xa Xb) ==> partial_derivative i f p = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van")))) THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_CONTINUOUS_ZERO THEN CONJ_TAC THENL
   [SUBGOAL_THEN `partial_derivative i (f:real^(3,2)finite_sum->real^N) continuous_on ns_ldom h`
    MP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT]];
    ALL_TAC] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  (* local zero: f vanishes on an open set containing q *)
  SUBGOAL_THEN
   `!q O. open O /\ q IN O /\ O SUBSET ns_ldom h /\ (!q'. q' IN O ==> ~(q' IN ns_shell h Xa Xb))
          ==> partial_derivative i (f:real^(3,2)finite_sum->real^N) q = vec 0`
  (LABEL_TAC "loc") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `partial_derivative i (\x:real^(3,2)finite_sum. vec 0:real^N) q` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]] THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `O:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `q':real^(3,2)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "van" MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < fstcart(p:real^(3,2)finite_sum)$1 /\ &0 < fstcart p$3 /\
                inv(&4) < ns_qs h (fstcart p) /\ ns_qs h (fstcart p) < &4`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ns_ldom h` THEN REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc h (fstcart(p:real^(3,2)finite_sum)) <= Xa \/ Xb <= ns_Xc h (fstcart p)`
  MP_TAC THENL
   [UNDISCH_TAC `~(p IN ns_shell h Xa Xb)` THEN UNDISCH_TAC `p IN ns_ldom h` THEN
    REWRITE_TAC[ns_ldom; ns_shell; IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `s0 = min (d / &2) (fstcart(p:real^(3,2)finite_sum)$1 / &2)` THEN
  SUBGOAL_THEN `&0 < s0 /\ s0 < d /\ s0 < fstcart(p:real^(3,2)finite_sum)$1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * ns_qs h (fstcart(p:real^(3,2)finite_sum))` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `p + --s0 % pastecart (basis 1:real^3) (vec 0:real^2)` THEN
    REWRITE_TAC[NS_PF_CLASSES_RSHIFT] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "loc" MATCH_MP_TAC THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | q IN ns_ldom h /\
                                          lift(ns_Xc h (fstcart q)) IN {y:real^1 | y$1 < Xa}}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_XC_CONTINUOUS; OPEN_HALFSPACE_COMPONENT_LT];
      REWRITE_TAC[IN_ELIM_THM; ns_ldom; ns_cdom; GSYM drop; LIFT_DROP; NS_PF_CLASSES_RSHIFT] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `ns_Xc h (fstcart(p:real^(3,2)finite_sum))` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_Xc; NS_PF_CLASSES_RSHIFT] THEN
      ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM; ns_shell; GSYM drop; LIFT_DROP] THEN REAL_ARITH_TAC];
    EXISTS_TAC `p + s0 % pastecart (basis 1:real^3) (vec 0:real^2)` THEN
    REWRITE_TAC[NS_PF_CLASSES_RSHIFT] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "loc" MATCH_MP_TAC THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | q IN ns_ldom h /\
                                          lift(ns_Xc h (fstcart q)) IN {y:real^1 | y$1 > Xb}}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_XC_CONTINUOUS; OPEN_HALFSPACE_COMPONENT_GT];
      REWRITE_TAC[IN_ELIM_THM; ns_ldom; ns_cdom; GSYM drop; LIFT_DROP; NS_PF_CLASSES_RSHIFT;
                  real_gt] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `ns_Xc h (fstcart(p:real^(3,2)finite_sum))` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_Xc; NS_PF_CLASSES_RSHIFT] THEN
      ASM_SIMP_TAC[REAL_LT_DIV2_EQ] THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM; ns_shell; GSYM drop; LIFT_DROP; real_gt] THEN REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Fragment f2: the mean class M_alpha (ns_mcls): finite sums, products     *)
(* M.M, coordinate derivatives (Proposition 6.6, (6.30) and the first row  *)
(* of (6.32)), and the general rules used by the chart operators below.    *)
(* ========================================================================= *)

let NS_PF_CLASSES_CSHELL_LDOM = prove
 (`!c:ns69ctx. ns_cshell c SUBSET ns_ldom (ns69_h c)`,
  REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_CLASSES_DIM5 = prove
 (`dimindex(:(3,2)finite_sum) = 5`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2] THEN ARITH_TAC);;

(* The open sets of the band-indexed bounds: the lifted domain for n >= n0. *)
let NS_PF_CLASSES_MU = prove
 (`!(c:ns69ctx) n0 (f:num->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (f n))
    ==> !j. open (if n0 <= j then ns_ldom (ns69_h c) else {}) /\
            (if n0 <= j then ns_cshell c else {}) SUBSET (if n0 <= j then ns_ldom (ns69_h c) else {}) /\
            smooth_map_on (if n0 <= j then ns_ldom (ns69_h c) else {}) (f j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[OPEN_EMPTY; EMPTY_SUBSET; NS_PF_CLASSES_SMOOTH_EMPTY; NS_PF_CLASSES_CSHELL_LDOM] THEN
  MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Proposition 6.6: closure of M_alpha under finite sums.                    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_MCLS_ADD = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) f'.
    ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\ ns_mcls c n0 alpha f'
    ==> ns_mcls c n0 alpha (\n p. f n p + f' n p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "f") ASSUME_TAC)
                    (CONJUNCTS_THEN2 (LABEL_TAC "f'") ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_MDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "f" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN
    USE_THEN "f'" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[VECTOR_ADD_LID]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN
  EXISTS_TAC `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN BETA_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `f:num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_MU) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `f':num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_MU) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Proposition 6.6 (6.30): M_alpha M_beta in M_(alpha+beta).                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_W2_LE = prove
 (`!w. &0 <= w /\ w <= &1 ==> &0 <= w * w /\ w * w <= w`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_CLASSES_MCLS_MUL = prove
 (`!(c:ns69ctx) n0 alpha beta (f:num->real^(3,2)finite_sum->real^1)
    (f':num->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\ ns_mcls c n0 beta f'
    ==> ns_mcls c n0 (alpha + beta) (\n p. drop(f n p) % f' n p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "f") ASSUME_TAC)
                    (CONJUNCTS_THEN2 (LABEL_TAC "f'") ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_MDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "f" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN
    USE_THEN "f'" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[DROP_VEC; VECTOR_MUL_LZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN
  EXISTS_TAC `\(n:num) (p:real^(3,2)finite_sum). ns_shellw c p * ns_shellw c p` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_CLASSES_W2_LE; REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`;
                 `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}`;
                 `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`;
                 `\n:num. ns_shellw c`; `\n:num. ns_shellw c`; `alpha:real`; `beta:real`;
                 `\(u:real^1) (v:real^N). drop u % v`;
                 `f:num->real^(3,2)finite_sum->real^1`;
                 `f':num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_WB_BILINEAR) THEN
  REWRITE_TAC[BILINEAR_DROP_MUL] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `f:num->real^(3,2)finite_sum->real^1`] NS_PF_CLASSES_MU) THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `f':num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_MU) THEN
      ASM_SIMP_TAC[];
      ASM_MESON_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Proposition 6.6 (6.32), first row: coordinate derivatives keep M_alpha.  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_MCLS_PARTIAL = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) i.
    ns69_fixed c /\ ns_mcls c n0 alpha f /\ 1 <= i /\ i <= 5
    ==> ns_mcls c n0 alpha (\n. partial_derivative i (f n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "f") ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "f" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM];
      MATCH_MP_TAC NS_PF_CLASSES_LZPER_LDOM_PARTIAL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_cshell] THEN MATCH_MP_TAC NS_PF_CLASSES_PARTIAL_VANISH THEN
      ASM_REWRITE_TAC[GSYM ns_cshell]];
    MATCH_MP_TAC NS_PF_CLASSES_WB_PARTIAL THEN ASM_REWRITE_TAC[NS_PF_CLASSES_DIM5]]);;

(* ------------------------------------------------------------------------- *)
(* General rules for M_alpha: lower exponents, band factors, multipliers.    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_MCLS_ALPHA = prove
 (`!(c:ns69ctx) n0 alpha beta (f:num->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\ beta <= alpha
    ==> ns_mcls c n0 beta f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_MDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ALPHA THEN EXISTS_TAC `alpha:real` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REAL_LT_IMP_LE]);;

let NS_PF_CLASSES_MCLS_CMUL = prove
 (`!(c:ns69ctx) n0 alpha gamma (k:num->real) K (f:num->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\
    (!n. n0 <= n ==> abs(k n) <= K * ns_beps (ns69_h c) n rpow gamma)
    ==> ns_mcls c n0 (alpha + gamma) (\n p. k n % f n p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "f") ASSUME_TAC) ASSUME_TAC))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_MDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "f" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_CMUL THEN
  MAP_EVERY EXISTS_TAC [`\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}`; `K:real`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN BETA_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `f:num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_MU) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

(* Multiplication by a band-indexed coefficient m bounded with weight one    *)
(* (no support condition), depending on the slow point only.                 *)
let NS_PF_CLASSES_MCLS_MULT = prove
 (`!(c:ns69ctx) n0 alpha gamma (m:num->real^(3,2)finite_sum->real^1)
    (f:num->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\
    (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (m n) /\ ns_zper (m n)) /\
    ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
              (\n. ns_shelld c) (\n p. &1) gamma m
    ==> ns_mcls c n0 (alpha + gamma) (\n p. drop(m n p) % f n p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "f") ASSUME_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "m") ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_MDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "f" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN
    USE_THEN "m" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      UNDISCH_TAC `ns_zper ((m:num->real^(3,2)finite_sum->real^1) n)` THEN
      REWRITE_TAC[ns_zper] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN
  EXISTS_TAC `\(n:num) (p:real^(3,2)finite_sum). &1 * ns_shellw c p` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_LID; REAL_LE_REFL] THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`;
                 `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}`;
                 `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`;
                 `\(n:num) (p:real^(3,2)finite_sum). &1`; `\n:num. ns_shellw c`;
                 `gamma:real`; `alpha:real`;
                 `\(u:real^1) (v:real^N). drop u % v`;
                 `m:num->real^(3,2)finite_sum->real^1`;
                 `f:num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_WB_BILINEAR) THEN
  REWRITE_TAC[BILINEAR_DROP_MUL] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `m:num->real^(3,2)finite_sum->real^1`] NS_PF_CLASSES_MU) THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `f:num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_MU) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_POS] THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* Fragment f3: the band factors of the chart operators (6.6): the torus     *)
(* level i(n) of (6.5) is either characterised or an @-value, so the factors *)
(* M = Lg^i(n-2) Q^(d_r/2) and c = Tg^i(n-2) Q^(1+h) satisfy                 *)
(* M <= K eps^(-kappa) and c <= K for n >= 4 (Proposition 6.6, Step 3).      *)
(* ========================================================================= *)

let NS_PF_CLASSES_SQRT2_BOUNDS = prove
 (`&1 <= sqrt(&2) /\ sqrt(&2) <= &3 / &2`,
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LSQRT THEN REAL_ARITH_TAC]);;

let NS_PF_CLASSES_LOG2 = prove
 (`&1 / &2 <= log(&2)`,
  MP_TAC(SPEC `&1 / &2` REAL_EXP_BOUND_LEMMA) THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `log(exp(&1 / &2)) <= log(&2)` MP_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[LOG_EXP]]);;

let NS_PF_CLASSES_RHOG = prove
 (`&1 / &10 <= ns_rhog /\ &0 < log ns_Tg /\ &2 <= ns_Lg /\ &5 <= ns_Tg /\
   ns_Lg = ns_Tg rpow ns_rhog`,
  MP_TAC NS_PF_CLASSES_SQRT2_BOUNDS THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= ns_Lg /\ ns_Lg <= &3 /\ &5 <= ns_Tg /\ ns_Tg <= &6` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_Lg; ns_Tg] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log ns_Tg /\ log ns_Tg <= &5 /\ &1 / &2 <= log ns_Lg` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `ns_Tg - &1` LOG_LE) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `&1 + (x - &1) = x`] THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `log(&2)` THEN REWRITE_TAC[NS_PF_CLASSES_LOG2] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_rhog] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < ns_Tg /\ &0 < ns_Lg` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[rpow] THEN
    SUBGOAL_THEN `log ns_Lg / log ns_Tg * log ns_Tg = log ns_Lg` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < log ns_Tg` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[EXP_LOG]]]);;

let NS_PF_CLASSES_DR = prove
 (`!h. &0 < h /\ h < &1 / &100
       ==> &0 <= ns_dr h / &2 /\ ns_dr h / &2 = (&1 + h) * ns_rhog - h * ns_kap`,
  GEN_TAC THEN STRIP_TAC THEN MP_TAC NS_PF_CLASSES_RHOG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= h * ns_rhog` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_dr; ns_kap] THEN ASM_REAL_ARITH_TAC);;

(* The torus level: characterised, or the fixed @-value of an empty set.    *)
let NS_PF_CLASSES_ILEV_CASES = prove
 (`!h n. ns_Tg pow (ns_ilev h n) <= ns_bQ n rpow (--(&1 + h)) / ns_bS n \/
         ns_ilev h n = (@i:num. F)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `?i. ns_Tg pow i <= ns_bQ n rpow (--(&1 + h)) / ns_bS n /\
                     ns_bQ n rpow (--(&1 + h)) / ns_bS n < ns_Tg pow (SUC i)` THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM(X_CHOOSE_TAC `i:num`) THEN
    MP_TAC(ISPECL [`\i. ns_Tg pow i <= ns_bQ n rpow (--(&1 + h)) / ns_bS n /\
                        ns_bQ n rpow (--(&1 + h)) / ns_bS n < ns_Tg pow (SUC i)`; `i:num`] SELECT_AX) THEN
    ASM_REWRITE_TAC[ns_ilev] THEN SIMP_TAC[];
    DISJ2_TAC THEN REWRITE_TAC[ns_ilev] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_MESON_TAC[]]);;

let NS_PF_CLASSES_BQ = prove
 (`(!n. &0 < ns_bQ n /\ ns_bQ n <= &1) /\
   (!n. 2 <= n ==> ns_bQ (n - 2) = &4 * ns_bQ n)`,
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_bQ] THEN CONJ_TAC THENL
     [SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
      MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bQ] THEN
    FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
    REWRITE_TAC[ARITH_RULE `(2 + d) - 2 = d`; REAL_POW_ADD] THEN
    SUBGOAL_THEN `&0 < &2 pow d` MP_TAC THENL
     [SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH]; CONV_TAC REAL_FIELD]]);;

let NS_PF_CLASSES_EPS_KAP = prove
 (`!h n. &0 < h
         ==> ns_beps h n rpow (--ns_kap) = ns_bQ n rpow (--(h * ns_kap)) /\
             &1 <= ns_beps h n rpow (--ns_kap)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ns_beps] THEN
    SIMP_TAC[RPOW_RPOW; NS_PF_CLASSES_BQ; REAL_LT_IMP_LE] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_1_LE THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_1_LE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC]);;

(* Tg^i(n-2) <= Q_n^(-(1+h)) when the level is characterised (n >= 4).      *)
let NS_PF_CLASSES_TG_LEVEL = prove
 (`!h n. &0 < h /\ 4 <= n /\
         ns_Tg pow (ns_ilev h (n - 2)) <= ns_bQ (n - 2) rpow (--(&1 + h)) / ns_bS (n - 2)
         ==> ns_Tg pow (ns_ilev h (n - 2)) <= ns_bQ n rpow (--(&1 + h))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `x <= a ==> a <= b ==> x <= b`)) THEN
  SUBGOAL_THEN `&1 <= ns_bS (n - 2)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_bQ (n - 2) rpow (--(&1 + h))` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN SIMP_TAC[NS_PF_CLASSES_BQ; REAL_LT_IMP_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `ns_bQ (n - 2) rpow (--(&1 + h))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_BQ; RPOW_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  SIMP_TAC[RPOW_POS_LE; NS_PF_CLASSES_BQ; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
  MATCH_MP_TAC RPOW_LE_1 THEN ASM_REAL_ARITH_TAC);;

let NS_PF_CLASSES_MFAC = prove
 (`!h n. &0 < h /\ h < &1 / &100 /\ 4 <= n
         ==> &0 <= ns_Mfac h n /\
             ns_Mfac h n <= (&1 + ns_Lg pow (@i:num. F)) * ns_beps h n rpow (--ns_kap)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC NS_PF_CLASSES_RHOG THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  SUBGOAL_THEN `&0 <= ns_dr h / &2` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_CLASSES_DR]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_beps h n rpow (--ns_kap)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_CLASSES_EPS_KAP]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bQ n /\ ns_bQ n <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_CLASSES_BQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_bQ n rpow (ns_dr h / &2) /\ ns_bQ n rpow (ns_dr h / &2) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN MATCH_MP_TAC RPOW_1_LE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[ns_Mfac; ns_clev] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_Lg pow (@i:num. F)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISJ_CASES_TAC (SPECL [`h:real`; `n - 2`] NS_PF_CLASSES_ILEV_CASES) THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `ns_Lg pow (@i:num. F) * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]] THEN
  SUBGOAL_THEN `ns_Lg pow (ns_ilev h (n - 2)) <= ns_bQ n rpow (--((&1 + h) * ns_rhog))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_Lg pow (ns_ilev h (n - 2)) = (ns_Tg pow (ns_ilev h (n - 2))) rpow ns_rhog`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
       [CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_PF_CLASSES_RHOG)))] THEN
      REWRITE_TAC[GSYM RPOW_POW] THEN
      SUBGOAL_THEN `&0 <= ns_Tg` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RPOW_RPOW] THEN REWRITE_TAC[REAL_MUL_SYM];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(ns_bQ n rpow (--(&1 + h))) rpow ns_rhog` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_PF_CLASSES_TG_LEVEL THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN REWRITE_TAC[REAL_MUL_LNEG; REAL_LE_REFL]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `ns_bQ n rpow (--((&1 + h) * ns_rhog)) * ns_bQ n rpow (ns_dr h / &2)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
  SUBGOAL_THEN `ns_dr h / &2 = (&1 + h) * ns_rhog - h * ns_kap` SUBST1_TAC THENL
   [ASM_MESON_TAC[NS_PF_CLASSES_DR]; ALL_TAC] THEN
  SUBGOAL_THEN `--((&1 + h) * ns_rhog) + ((&1 + h) * ns_rhog - h * ns_kap) = --(h * ns_kap)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bQ n rpow (--(h * ns_kap)) = ns_beps h n rpow (--ns_kap)` SUBST1_TAC THENL
   [ASM_MESON_TAC[NS_PF_CLASSES_EPS_KAP]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_CLASSES_CFAC = prove
 (`!h n. &0 < h /\ h < &1 / &100 /\ 4 <= n
         ==> &0 <= ns_cfac h n /\ ns_cfac h n <= &1 + ns_Tg pow (@i:num. F)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC NS_PF_CLASSES_RHOG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_bQ n /\ ns_bQ n <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_CLASSES_BQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_bQ n rpow (&1 + h) /\ ns_bQ n rpow (&1 + h) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN MATCH_MP_TAC RPOW_1_LE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_Tg pow (@i:num. F)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_cfac; ns_clev] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISJ_CASES_TAC (SPECL [`h:real`; `n - 2`] NS_PF_CLASSES_ILEV_CASES) THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `ns_Tg pow (@i:num. F) * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]] THEN
  TRANS_TAC REAL_LE_TRANS `ns_bQ n rpow (--(&1 + h)) * ns_bQ n rpow (&1 + h)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CLASSES_TG_LEVEL THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ADD_LINV; RPOW_0] THEN ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f4: the coefficient of D_r.  On the shell R is confined to a     *)
(* compact interval of (0,oo), so every derivative of R^(d_r - 1) is bounded *)
(* there (composition with the falling-factorial derivative sequence), and   *)
(* M d_r R^(d_r - 1) has all its jets bounded by C eps^(-kappa).             *)
(* ========================================================================= *)

let NS_PF_CLASSES_SHELL_R = prove
 (`!(c:ns69ctx) p. ns69_fixed c /\ p IN ns_cshell c
     ==> min (&1) (ns69_Xa c / &2) < fstcart p$1 /\ fstcart p$1 < &8 * ns69_Xb c + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  UNDISCH_TAC `p IN ns_cshell c` THEN
  REWRITE_TAC[ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM; ns_Xc] THEN
  ABBREV_TAC `R = fstcart(p:real^(3,2)finite_sum)$1` THEN
  ABBREV_TAC `q = ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
  STRIP_TAC THEN
  ABBREV_TAC `X = R pow 2 / (&2 * q)` THEN
  SUBGOAL_THEN `R pow 2 = &2 * q * X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN UNDISCH_TAC `inv(&4) < q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (q - inv(&4)) * X /\ &0 < (&4 - q) * X` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns69_Xa c / &2 < R pow 2 /\ R pow 2 < &8 * ns69_Xb c` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `R pow 2 <= min (&1) (ns69_Xa c / &2) * min (&1) (ns69_Xa c / &2)` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `min (&1) (ns69_Xa c / &2) * min (&1) (ns69_Xa c / &2) <= min (&1) (ns69_Xa c / &2)`
    MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&8 * ns69_Xb c + &1) * (&8 * ns69_Xb c + &1) <= R pow 2` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&8 * ns69_Xb c + &1 <= (&8 * ns69_Xb c + &1) * (&8 * ns69_Xb c + &1)`
    MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

(* The derivative sequence of x rpow e (falling factorials).                 *)
let NS_PF_CLASSES_RPOW_SEQ = prove
 (`!e k x. &0 < x
     ==> ((\x. product(1..k) (\j. e - &j + &1) * x rpow (e - &k)) has_real_derivative
          product(1..SUC k) (\j. e - &j + &1) * x rpow (e - &(SUC k))) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `e - &k`] HAS_REAL_DERIVATIVE_RPOW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o SPEC `product(1..k) (\j. e - &j + &1)` o
             MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC k`; GSYM REAL_OF_NUM_SUC] THEN
  REWRITE_TAC[REAL_ARITH `e - &k - &1 = e - (&k + &1)`] THEN CONV_TAC REAL_RING);;

(* Iterated partials of a constant and of a linear map.                      *)
let NS_PF_CLASSES_ITERATED_PARTIAL_CONST = prove
 (`!l (c:real^N). iterated_partial l (\x:real^M. c) = (\x. if l = [] then c else vec 0)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[iterated_partial; NOT_CONS_NIL; ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]);;

let NS_PF_CLASSES_ITERATED_PARTIAL_LINEAR = prove
 (`!l (g:real^M->real^N) i x.
     linear g ==> iterated_partial (APPEND l [i]) g x = if l = [] then g(basis i) else vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC] THEN
  SUBGOAL_THEN `partial_derivative i (g:real^M->real^N) = (\x. g(basis i))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR];
    REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST]]);;

let NS_PF_CLASSES_LINEAR_R = prove
 (`linear (\p:real^(3,2)finite_sum. lift(fstcart p$1))`,
  MP_TAC(ISPECL [`fstcart:real^(3,2)finite_sum->real^3`; `\x:real^3. lift(x$1)`] LINEAR_COMPOSE) THEN
  REWRITE_TAC[LINEAR_FSTCART; LINEAR_LIFT_COMPONENT; o_DEF]);;

let NS_PF_CLASSES_R_JETS = prove
 (`!l p. ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ ~(l = [])
         ==> norm(iterated_partial l (\p:real^(3,2)finite_sum. lift(fstcart p$1)) p) <= &1`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL] THEN STRIP_TAC THEN
  SIMP_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_LINEAR; NS_PF_CLASSES_LINEAR_R] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NORM_0; REAL_POS; NORM_LIFT] THEN
  TRANS_TAC REAL_LE_TRANS `norm(fstcart(basis i:real^(3,2)finite_sum))` THEN
  SIMP_TAC[COMPONENT_LE_NORM; DIMINDEX_3; ARITH] THEN
  TRANS_TAC REAL_LE_TRANS `norm(basis i:real^(3,2)finite_sum)` THEN
  REWRITE_TAC[NORM_FSTCART] THEN ASM_SIMP_TAC[NORM_BASIS; REAL_LE_REFL]);;

(* Bound on the derivative sequence on a compact interval of (0,oo).        *)
let NS_PF_CLASSES_RPOW_BOUND = prove
 (`!a R1 R2 x. &0 < R1 /\ R1 < x /\ x < R2 ==> x rpow a <= R1 rpow a + R2 rpow a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= R1 rpow a /\ &0 <= R2 rpow a` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= a` THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= b /\ &0 <= a ==> x <= a + b`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x <= a /\ &0 <= b ==> x <= a + b`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x rpow a = inv(x rpow (--a)) /\ R1 rpow a = inv(R1 rpow (--a))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM RPOW_NEG; REAL_NEG_NEG]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_CLASSES_SEQ_BOUND = prove
 (`!e m R1 R2 k x.
     &0 < R1 /\ k <= m /\ x IN real_interval(R1,R2)
     ==> abs(product(1..k) (\j. e - &j + &1) * x rpow (e - &k)) <=
         sum(0..m) (\k. abs(product(1..k) (\j. e - &j + &1)) *
                        (R1 rpow (e - &k) + R2 rpow (e - &k)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. &0 <= abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_ARITH `&0 < y ==> abs y = y`] THEN
    MATCH_MP_TAC NS_PF_CLASSES_RPOW_BOUND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\k. abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k))`;
                 `0..m`; `k:num`] SUM_DELETE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= s ==> s = t - a ==> a <= t`) THEN
  MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG]);;

(* All jets of R^e are bounded on a band R1 < R < R2 (R1 > 0).               *)
let NS_PF_CLASSES_RPOW_JETS = prove
 (`!e R1 R2 m. &0 < R1 /\ R1 < R2
     ==> ?J. !l p. ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l /\ LENGTH l <= m /\
                   R1 < fstcart p$1 /\ fstcart p$1 < R2
                   ==> norm(iterated_partial l
                              (\p:real^(3,2)finite_sum. lift(fstcart p$1 rpow e)) p) <= J`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `{p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2}`;
    `real_interval(R1,R2)`; `\p:real^(3,2)finite_sum. lift(fstcart p$1)`;
    `\k x. product(1..k) (\j. e - &j + &1) * x rpow (e - &k)`; `&1`;
    `sum(0..m) (\k. abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k)))`]
   NS_JET_BOUND_COMPOSE_REAL_EXPLICIT) THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; LIFT_DROP; REAL_POS] THEN
  SUBGOAL_THEN `open {p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2}` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2} =
      {p | lift(fstcart p$1) IN ({y:real^1 | y$1 > R1} INTER {y:real^1 | y$1 < R2})}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; NS_PF_CLASSES_LINEAR_R; OPEN_INTER;
             OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
      ASM_REWRITE_TAC[NS_PF_CLASSES_LINEAR_R];
      SIMP_TAC[IN_ELIM_THM; IN_REAL_INTERVAL];
      REPEAT GEN_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_CLASSES_RPOW_SEQ THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_SEQ_BOUND THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_R_JETS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; PRODUCT_CLAUSES_NUMSEG; ARITH_EQ; REAL_SUB_RZERO; REAL_MUL_LID] THEN
  DISCH_TAC THEN EXISTS_TAC
   `&2 pow (m * m) *
    sum(0..m) (\k. abs(product(1..k) (\j. e - &j + &1)) * (R1 rpow (e - &k) + R2 rpow (e - &k))) *
    (&1 + &1) pow m` THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ========================================================================= *)
(* Fragment f5: Proposition 6.6 (6.32), the chart operators on M_alpha:      *)
(* D_r loses kappa, D_z = eps d_Z gains 1, c N keeps the exponent, -eps d_T  *)
(* gains 1 (for n0 >= 4, where the band factors are controlled).             *)
(* ========================================================================= *)

let NS_PF_CLASSES_OPEN_RBAND = prove
 (`!R1 R2. open {p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2} =
    {p | lift(fstcart p$1) IN ({y:real^1 | y$1 > R1} INTER {y:real^1 | y$1 < R2})}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; NS_PF_CLASSES_LINEAR_R; OPEN_INTER;
           OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_PF_CLASSES_SMOOTH_RPOW_R = prove
 (`!s e. open s /\ (!p:real^(3,2)finite_sum. p IN s ==> &0 < fstcart p$1)
         ==> smooth_map_on s (\p. lift(fstcart p$1 rpow e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,2)finite_sum->bool`; `\p:real^(3,2)finite_sum. lift(fstcart p$1)`;
                 `e:real`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_SIMP_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
  ASM_REWRITE_TAC[NS_PF_CLASSES_LINEAR_R]);;

(* The D_r coefficient M d_r R^(d_r - 1): smooth, periodic, and all its      *)
(* jets bounded by C eps^(-kappa) on the shell (weight one).                 *)
let NS_PF_CLASSES_DR_COEFF = prove
 (`!(c:ns69ctx) n0. ns69_fixed c /\ 4 <= n0
    ==> (!n. n0 <= n
             ==> smooth_map_on (ns_ldom (ns69_h c))
                   (\p. lift(ns_Mfac (ns69_h c) n * ns_dr (ns69_h c) *
                             fstcart p$1 rpow (ns_dr (ns69_h c) - &1))) /\
                 ns_zper (\p. lift(ns_Mfac (ns69_h c) n * ns_dr (ns69_h c) *
                                   fstcart p$1 rpow (ns_dr (ns69_h c) - &1)))) /\
        ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                  (\n. ns_shelld c) (\n p. &1) (--ns_kap)
                  (\n p. lift(ns_Mfac (ns69_h c) n * ns_dr (ns69_h c) *
                              fstcart p$1 rpow (ns_dr (ns69_h c) - &1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  ABBREV_TAC `h = ns69_h c` THEN
  SUBGOAL_THEN
   `!n. (\p:real^(3,2)finite_sum. lift(ns_Mfac h n * ns_dr h * fstcart p$1 rpow (ns_dr h - &1))) =
        (\p. (ns_Mfac h n * ns_dr h) % lift(fstcart p$1 rpow (ns_dr h - &1)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL; VECTOR_MUL_ASSOC]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
      SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CLASSES_SMOOTH_RPOW_R THEN
      ASM_REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC NS_PF_CLASSES_ZPER_FST THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `R1 = min (&1) (ns69_Xa c / &2)` THEN
  ABBREV_TAC `R2 = &8 * ns69_Xb c + &1` THEN
  SUBGOAL_THEN `&0 < R1 /\ R1 < R2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["R1"; "R2"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns_dr h - &1`; `R1:real`; `R2:real`; `LENGTH(l:num list)`]
               NS_PF_CLASSES_RPOW_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `J:real`) THEN
  MAP_EVERY EXISTS_TAC [`(&1 + ns_Lg pow (@i:num. F)) * abs(ns_dr h) * J`; `0`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL_R) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (\p:real^(3,2)finite_sum. (ns_Mfac h n * ns_dr h) %
                                                 lift(fstcart p$1 rpow (ns_dr h - &1))) p =
    (ns_Mfac h n * ns_dr h) %
    iterated_partial l (\p:real^(3,2)finite_sum. lift(fstcart p$1 rpow (ns_dr h - &1))) p`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `{p:real^(3,2)finite_sum | R1 < fstcart p$1 /\ fstcart p$1 < R2}`;
                   `ns_Mfac h n * ns_dr h`;
                   `\p:real^(3,2)finite_sum. lift(fstcart p$1 rpow (ns_dr h - &1))`]
            NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
    REWRITE_TAC[NS_PF_CLASSES_OPEN_RBAND] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_SMOOTH_RPOW_R THEN
      REWRITE_TAC[NS_PF_CLASSES_OPEN_RBAND; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_LT_TRANS];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_MUL] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_MFAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(ns_Mfac h n) = ns_Mfac h n` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(((&1 + ns_Lg pow (@i:num. F)) * ns_beps h n rpow (--ns_kap)) * abs(ns_dr h)) * J` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Constant multiples of coordinate derivatives and torus directional        *)
(* derivatives stay in M_alpha.                                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_MCLS_SCALE_PARTIAL = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) a i.
    ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\ 1 <= i /\ i <= 5
    ==> ns_mcls c n0 alpha (\n p. a % partial_derivative i (f n) p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `&0`; `\n:num. (a:real)`; `abs(a:real)`;
                 `\n. partial_derivative i ((f:num->real^(3,2)finite_sum->real^N) n)`]
         NS_PF_CLASSES_MCLS_CMUL) THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_MCLS_PARTIAL; RPOW_0; REAL_MUL_RID; REAL_LE_REFL; REAL_ADD_RID]);;

let NS_PF_CLASSES_MCLS_TDIR = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) (v:real^2).
    ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f
    ==> ns_mcls c n0 alpha (\n p. ns_tdir v (f n) p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tdir] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_MCLS_SCALE_PARTIAL; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Proposition 6.6 (6.32): the chart operators (conjunct 7 of                *)
(* NS_PF_CLASSES_PROP_6_6 below).                                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_MCLS_OPS = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 alpha f
    ==> ns_mcls c n0 (alpha - ns_kap) (\n. ns_cop_r (ns69_h c) n (f n)) /\
        ns_mcls c n0 (alpha + &1) (\n. ns_cop_z (ns69_h c) n (f n)) /\
        ns_mcls c n0 alpha (\n p. ns_cfac (ns69_h c) n % ns_tdir ns_vt (f n) p) /\
        ns_mcls c n0 (alpha + &1) (\n p. --(ns_beps (ns69_h c) n) % partial_derivative 3 (f n) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN
   `!v:real^2. ns_mcls c n0 alpha (\n p. ns_tdir v ((f:num->real^(3,2)finite_sum->real^N) n) p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_MCLS_TDIR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\n. ns_cop_r (ns69_h c) n ((f:num->real^(3,2)finite_sum->real^N) n)) =
      (\n p. partial_derivative 1 (f n) p +
             drop(lift(ns_Mfac (ns69_h c) n * ns_dr (ns69_h c) *
                       fstcart p$1 rpow (ns_dr (ns69_h c) - &1))) %
             ns_tdir ns_vr (f n) p)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_cop_r; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `alpha:real` THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_MCLS_PARTIAL; ETA_AX; ARITH] THEN
      REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `alpha - ns_kap = alpha + --ns_kap` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_MULT THEN
      MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_DR_COEFF) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `(\n. ns_cop_z (ns69_h c) n ((f:num->real^(3,2)finite_sum->real^N) n)) =
      (\n p. ns_beps (ns69_h c) n % partial_derivative 2 (f n) p)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_cop_z]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_CMUL THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_MCLS_PARTIAL; ETA_AX; ARITH] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_MUL_LID] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `&0`; `ns_cfac (ns69_h c)`;
                   `&1 + ns_Tg pow (@i:num. F)`;
                   `\n p. ns_tdir ns_vt ((f:num->real^(3,2)finite_sum->real^N) n) p`]
           NS_PF_CLASSES_MCLS_CMUL) THEN
    ASM_REWRITE_TAC[REAL_ADD_RID; RPOW_0; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_CLASSES_CFAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_CMUL THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_MCLS_PARTIAL; ETA_AX; ARITH] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_MUL_LID] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f6: the labelled wave class W_alpha (ns_wcls): the enlarged      *)
(* label domain E+ is open and contains E when r0 > 0; products M.W and     *)
(* same-label W.W (Proposition 6.6, (6.30) and the first case of (6.31)).   *)
(* ========================================================================= *)

let NS_PF_CLASSES_JPOW_LINEAR = prove
 (`!d. linear (ns_Jpow d)`,
  INDUCT_TAC THENL
   [SUBGOAL_THEN `ns_Jpow 0 = (\y:real^2. y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_Jpow]; REWRITE_TAC[LINEAR_ID]];
    SUBGOAL_THEN `ns_Jpow (SUC d) = ns_Jg o ns_Jpow d` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_Jpow; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; ns_Jg; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC]);;

(* The open parallelogram spanned by vr, vt (orthogonal, |vr| = |vt|).      *)
let NS_PF_CLASSES_VRVT_BOX = prove
 (`!w. {y:real^2 | ?xi et. abs xi < w /\ abs et < w /\ y = xi % ns_vr + et % ns_vt} =
       {y | abs(ns_vr dot y) < w * (&1 + ns_bg pow 2) /\ abs(ns_vt dot y) < w * (&1 + ns_bg pow 2)}`,
  GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN
  SUBGOAL_THEN `&0 < &1 + ns_bg pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ns_vr dot y = xi * (&1 + ns_bg pow 2) /\ ns_vt dot y = et * (&1 + ns_bg pow 2)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_REWRITE_TAC[ns_vr; ns_vt; DOT_2; VECTOR_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_RMUL_EQ];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(ns_vr dot y) / (&1 + ns_bg pow 2)`; `(ns_vt dot y) / (&1 + ns_bg pow 2)`] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_LDIV_EQ] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                ns_vr; ns_vt; DOT_2; VECTOR_2] THEN
    UNDISCH_TAC `&0 < &1 + ns_bg pow 2` THEN CONV_TAC REAL_FIELD]);;

let NS_PF_CLASSES_OPEN_ABS_DOT = prove
 (`!(v:real^N) c. open {y | abs(v dot y) < c}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{y:real^N | abs(v dot y) < c} = {y | v dot y < c} INTER {y | --v dot y < c}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; DOT_LNEG] THEN REAL_ARITH_TAC;
    SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_LT]]);;

let NS_PF_CLASSES_OPEN_ORECT = prove
 (`!(c:ns69ctx) (g:ns69geo) w lab. open (ns_orect c g w lab)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  SUBGOAL_THEN
   `ns_orect c g w lab =
    {H:real^2 | ns_Jpow d H - ns69g_cen g lab IN
                {x + y | x IN {y:real^2 | ?xi et. abs xi < w /\ abs et < w /\
                                                  y = xi % ns_vr + et % ns_vt} /\
                         y IN {k:real^2 | ns_zvec k}}}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_orect; EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `H:real^2` THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`xi:real`; `et:real`; `k:real^2`] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`xi % ns_vr + et % ns_vt:real^2`; `k:real^2`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`] THEN ASM_REWRITE_TAC[]; VECTOR_ARITH_TAC];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:real^2`; `k:real^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real` STRIP_ASSUME_TAC)) ASSUME_TAC)
        ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`; `k:real^2`] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ns_Jpow d H - ns69g_cen g lab = x + k:real^2` THEN ASM_REWRITE_TAC[] THEN
      VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_SUB THEN REWRITE_TAC[CONTINUOUS_CONST] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[NS_PF_CLASSES_JPOW_LINEAR; ETA_AX];
    MATCH_MP_TAC OPEN_SUMS THEN DISJ1_TAC THEN REWRITE_TAC[NS_PF_CLASSES_VRVT_BOX] THEN
    REWRITE_TAC[SET_RULE `!P Q. {y:real^2 | P y /\ Q y} = {y | P y} INTER {y | Q y}`] THEN
    MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[NS_PF_CLASSES_OPEN_ABS_DOT]]);;

let NS_PF_CLASSES_OPEN_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. ns69_fixed c ==> open (ns_Edom c g lab)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN
   `ns_Edom c g lab =
    ns_ldom (ns69_h c) INTER
    {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}`
  SUBST1_TAC THENL [REWRITE_TAC[ns_Edom] THEN SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    REWRITE_TAC[NS_PF_CLASSES_OPEN_ORECT] THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART]]);;

let NS_PF_CLASSES_RECT_ORECT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns69g_r0 g ==> ns_rect c g (ns69g_r0 g) lab SUBSET ns_orect c g (&2 * ns69g_r0 g) lab`,
  REWRITE_TAC[ns_rect; ns_orect; SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`; `k:real^2`] THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_CLASSES_ECL_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. &0 < ns69g_r0 g ==> ns_Ecl c g lab SUBSET ns_Edom c g lab`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Ecl; ns_Edom; SUBSET; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
  ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[]);;

let NS_PF_CLASSES_EDOM_LDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. ns_Edom c g lab SUBSET ns_ldom (ns69_h c)`,
  REWRITE_TAC[ns_Edom; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Specialised product rules (drop-multiplication, complex product, and the  *)
(* real part of a product with a conjugate).                                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_WB_DROPMUL = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w1 w2 alpha beta
    (f:A->real^M->real^1) (g:A->real^M->real^N).
    (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j) /\ smooth_map_on (U j) (g j)) /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w1 j x /\ &0 <= w2 j x) /\ (!j. &0 < E j) /\
    ns_wbound s E S lg w1 alpha f /\ ns_wbound s E S lg w2 beta g
    ==> ns_wbound s E S lg (\j x. w1 j x * w2 j x) (alpha + beta) (\j x. drop(f j x) % g j x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                 `lg:A->real^M->real`; `w1:A->real^M->real`; `w2:A->real^M->real`;
                 `alpha:real`; `beta:real`; `\(u:real^1) (v:real^N). drop u % v`;
                 `f:A->real^M->real^1`; `g:A->real^M->real^N`] NS_PF_CLASSES_WB_BILINEAR) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL]);;

let NS_PF_CLASSES_WB_CMULT = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w1 w2 alpha beta
    (f:A->real^M->complex) (g:A->real^M->complex).
    (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j) /\ smooth_map_on (U j) (g j)) /\
    (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w1 j x /\ &0 <= w2 j x) /\ (!j. &0 < E j) /\
    ns_wbound s E S lg w1 alpha f /\ ns_wbound s E S lg w2 beta g
    ==> ns_wbound s E S lg (\j x. w1 j x * w2 j x) (alpha + beta) (\j x. f j x * g j x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                 `lg:A->real^M->real`; `w1:A->real^M->real`; `w2:A->real^M->real`;
                 `alpha:real`; `beta:real`; `\(u:complex) (v:complex). u * v`;
                 `f:A->real^M->complex`; `g:A->real^M->complex`] NS_PF_CLASSES_WB_BILINEAR) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The W domain: growth >= 1 and weights in [0,1].                           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_SQRTW = prove
 (`!w P. &0 <= w /\ w <= &1 /\ &0 < P /\ P <= &1
         ==> &0 <= sqrt w * P /\ sqrt w * P <= &1 /\ sqrt w <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt w /\ sqrt w <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LE] THEN GEN_REWRITE_TAC RAND_CONV [GSYM SQRT_1] THEN
    MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC]);;

let NS_PF_CLASSES_WDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) (P:num#(int#int#int)#bool->real->real) lab p.
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
    p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
              &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
    ==> lab IN ns_labels c g /\ ns69g_n0 g <= ns_lband lab /\ p IN ns_cshell c /\
        p IN ns_Ecl c g lab /\
        &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
        &0 <= ns_shellw c p /\ ns_shellw c p <= &1 /\
        &0 <= sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p)) /\
        sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p)) <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns69g_n0 g <= ns_lband lab` ASSUME_TAC THENL
   [UNDISCH_TAC `lab IN ns_labels c g` THEN SIMP_TAC[ns_labels; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns_lband lab`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_GROWTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`ns_shellw c p`; `P (lab:num#(int#int#int)#bool) (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))):real`]
               NS_PF_CLASSES_SQRTW) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Proposition 6.6 (6.30): M_alpha W_beta in W_(alpha+beta) (r0 > 0).        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_WCLS_MMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (f:num->real^(3,2)finite_sum->real^1)
   (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ ns_mcls c (ns69g_n0 g) alpha f /\
    ns_wcls c g P beta a /\ (!lab v. &0 < P lab v /\ P lab v <= &1)
    ==> ns_wcls c g P (alpha + beta) (\lab p. drop(f (ns_lband lab) p) % a lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls; ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "f") (LABEL_TAC "wf"))
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "wa")) (LABEL_TAC "P")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_Edom c g lab) ((f:num->real^(3,2)finite_sum->real^1) (ns_lband lab))`
  (LABEL_TAC "fE") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_ldom (ns69_h c)` THEN REWRITE_TAC[NS_PF_CLASSES_EDOM_LDOM] THEN
    USE_THEN "f" (MP_TAC o SPEC `ns_lband (lab:num#(int#int#int)#bool)`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `lab IN ns_labels c g` THEN SIMP_TAC[ns_labels; IN_ELIM_THM]; SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                ns_shellw c p * (sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p)))` THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[]];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_DROPMUL THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; NS_PF_CLASSES_OPEN_EDOM; ETA_AX] THEN
    ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`\n:num. if ns69g_n0 g <= n then ns_cshell c else {}`;
                   `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`; `\n:num. ns_shellw c`;
                   `alpha:real`; `f:num->real^(3,2)finite_sum->real^1`;
                   `\lab:num#(int#int#int)#bool.
                      {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                           p IN ns_cshell c /\ &0 <= ns_vcoord c g lab (sndcart p) /\
                           ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;
                   `ns_lband`] NS_PF_CLASSES_WB_REINDEX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
      BETA_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                     `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Proposition 6.6 (6.31), first case: same-label products W_alpha W_beta   *)
(* in W_(alpha+beta) (complex amplitudes, r0 > 0).                           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_WCLS_WMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b.
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ ns_wcls c g P alpha a /\
    ns_wcls c g P beta b /\ (!lab v. &0 < P lab v /\ P lab v <= &1)
    ==> ns_wcls c g P (alpha + beta) (\lab p. a lab p * b lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "wa"))
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "b") (LABEL_TAC "wb")) (LABEL_TAC "P")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    USE_THEN "b" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_BILINEAR_OPEN THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; BILINEAR_COMPLEX_MUL; ETA_AX];
      ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                (sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) *
                (sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p)))` THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_W2_LE];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_CMULT THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; NS_PF_CLASSES_OPEN_EDOM; ETA_AX] THEN
    ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f7: label geometry for the zero harmonic.  The lattice Z^2 is    *)
(* closed and the closed rectangles R(r0) are closed and Z^2-invariant; a    *)
(* cut-off amplitude vanishes off its closed rectangle and slow support; on  *)
(* E the pulse coordinate v lies in [0, L_s] (slot condition (a)); two       *)
(* labels of one band never share a point of their rectangles and slow       *)
(* supports (slot condition (b)).                                            *)
(* ========================================================================= *)

let NS_PF_CLASSES_ZVEC_ADD = prove
 (`!a b. ns_zvec a /\ ns_zvec b ==> ns_zvec (a + b) /\ ns_zvec (a - b)`,
  SIMP_TAC[ns_zvec; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; INTEGER_ADD; INTEGER_SUB]);;

(* Adapted from NS_ZVEC_JG of ns_sec69_asm.ml.                              *)
let NS_PF_CLASSES_ZVEC_JPOW = prove
 (`!d k. ns_zvec k ==> ns_zvec (ns_Jpow d k)`,
  INDUCT_TAC THEN ASM_SIMP_TAC[ns_Jpow] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:real^2`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_zvec; ns_Jg; VECTOR_2] THEN SIMP_TAC[INTEGER_ADD; INTEGER_MUL; INTEGER_CLOSED]);;

let NS_PF_CLASSES_RECT_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) w lab H a.
     H IN ns_rect c g w lab /\ ns_zvec a
     ==> H + a IN ns_rect c g w lab /\ H - a IN ns_rect c g w lab`,
  REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`] THENL
   [EXISTS_TAC `k + ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                            (a:real^2)`;
    EXISTS_TAC `k - ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                            (a:real^2)`] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD; NS_PF_CLASSES_ZVEC_JPOW; NS_PF_CLASSES_JPOW_LINEAR;
               LINEAR_ADD; LINEAR_SUB] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_CLASSES_CLOSED_ZVEC = prove
 (`closed {k:real^2 | ns_zvec k}`,
  MATCH_MP_TAC DISCRETE_IMP_CLOSED THEN EXISTS_TAC `&1` THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_LT_01] THEN
  MAP_EVERY X_GEN_TAC [`x:real^2`; `y:real^2`] THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SUBGOAL_THEN `!i. i = 1 \/ i = 2 ==> (y:real^2)$i = (x:real^2)$i` (fun th -> SIMP_TAC[th]) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `integer((y:real^2)$i - (x:real^2)$i)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGER_SUB THEN
    UNDISCH_TAC `ns_zvec x` THEN UNDISCH_TAC `ns_zvec y` THEN REWRITE_TAC[ns_zvec] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((y:real^2)$i - (x:real^2)$i) < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `norm(y - x:real^2)` THEN
    ASM_REWRITE_TAC[GSYM VECTOR_SUB_COMPONENT; COMPONENT_LE_NORM];
    ALL_TAC] THEN
  ASM_CASES_TAC `(y:real^2)$i - (x:real^2)$i = &0` THENL
   [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[REAL_ABS_INTEGER_LEMMA; REAL_NOT_LT]]);;

let NS_PF_CLASSES_COMPACT_PAR = prove
 (`!w. compact {y:real^2 | ?xi et. abs xi <= w /\ abs et <= w /\ y = xi % ns_vr + et % ns_vt}`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `{y:real^2 | ?xi et. abs xi <= w /\ abs et <= w /\ y = xi % ns_vr + et % ns_vt} =
    IMAGE (\z:real^2. z$1 % ns_vr + z$2 % ns_vt) (interval[--(w % vec 1),w % vec 1])`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                VECTOR_NEG_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID] THEN
    X_GEN_TAC `y:real^2` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `vector[xi; et]:real^2` THEN ASM_REWRITE_TAC[VECTOR_2] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `z:real^2` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`(z:real^2)$1`; `(z:real^2)$2`] THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN REWRITE_TAC[COMPACT_INTERVAL] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
    REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC]);;

let NS_PF_CLASSES_CLOSED_RECT = prove
 (`!(c:ns69ctx) (g:ns69geo) w lab. closed (ns_rect c g w lab)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  SUBGOAL_THEN
   `ns_rect c g w lab =
    {H:real^2 | ns_Jpow d H - ns69g_cen g lab IN
                {x + y | x IN {k:real^2 | ns_zvec k} /\
                         y IN {y:real^2 | ?xi et. abs xi <= w /\ abs et <= w /\
                                                  y = xi % ns_vr + et % ns_vt}}}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_rect; EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `H:real^2` THEN EQ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`xi:real`; `et:real`; `k:real^2`] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`k:real^2`; `xi % ns_vr + et % ns_vt:real^2`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`] THEN ASM_REWRITE_TAC[]; VECTOR_ARITH_TAC];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`k:real^2`; `y:real^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`; `k:real^2`] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ns_Jpow d H - ns69g_cen g lab = k + y:real^2` THEN ASM_REWRITE_TAC[] THEN
      VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_SUB THEN REWRITE_TAC[CONTINUOUS_CONST] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[NS_PF_CLASSES_JPOW_LINEAR; ETA_AX];
    MATCH_MP_TAC CLOSED_COMPACT_SUMS THEN
    REWRITE_TAC[NS_PF_CLASSES_CLOSED_ZVEC; NS_PF_CLASSES_COMPACT_PAR]]);;

(* ------------------------------------------------------------------------- *)
(* Supports of cut-off amplitudes.                                           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_CUT_SUPPORT = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab q.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\ ~(a lab q = vec 0)
     ==> q IN ns_ldom (ns69_h c) /\ sndcart q IN ns_rect c g (ns69g_r0 g) lab /\
         fstcart q IN ns_Kstar c g lab /\
         ns69_Xa c <= ns_Xc (ns69_h c) (fstcart q) /\ ns_Xc (ns69_h c) (fstcart q) <= ns69_Xb c /\
         ?k. ns_zvec k /\ ns_tshift k q IN ns_Om c g lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cut") (K ALL_TAC)))
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?k. ns_zvec k /\ ns_tshift k q IN ns_Omcut c g lab` MP_TAC THENL
   [REMOVE_THEN "cut" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `q:real^(3,2)finite_sum` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(q:real^(3,2)finite_sum) IN ns_Omcut c g lab` THENL
     [DISCH_TAC THEN EXISTS_TAC `vec 0:real^2` THEN
      ASM_REWRITE_TAC[ns_zvec; VEC_COMPONENT; INTEGER_CLOSED; ns_tshift; VECTOR_ADD_RID;
                      PASTECART_FST_SND];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ns_tshift k q IN ns_Omcut c g lab` THEN
  REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; IN_ELIM_THM; ns_ldom; ns_tshift; FSTCART_PASTECART;
              SNDCART_PASTECART] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns69g_r0 g`; `lab:num#(int#int#int)#bool`;
                   `sndcart(q:real^(3,2)finite_sum) + k`; `k:real^2`] NS_PF_CLASSES_RECT_SHIFT) THEN
    ASM_REWRITE_TAC[VECTOR_ARITH `(x + k) - k:real^N = x`] THEN SIMP_TAC[];
    EXISTS_TAC `k:real^2` THEN
    ASM_REWRITE_TAC[ns_Om; ns_Ecl; IN_ELIM_THM; ns_ldom; ns_tshift; FSTCART_PASTECART;
                    SNDCART_PASTECART]]);;

(* ------------------------------------------------------------------------- *)
(* Slot condition (a): on the closed rectangle the representation is unique *)
(* and the pulse coordinate lies in [0, L_s].                                *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_CBAND_POS = prove
 (`!h n. &0 < ns_cband h n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cband] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[ns_Tg] THEN
    MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_CLASSES_BQ]]);;

let NS_PF_CLASSES_RPAIR = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H.
     (?xi et k. abs xi < &2 * ns69g_r0 g /\ abs et < &2 * ns69g_r0 g /\ ns_zvec k /\
                ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                ns69g_cen g lab + xi % ns_vr + et % ns_vt + k)
     ==> ?k'. abs(FST(ns_rpair c g lab H)) < &2 * ns69g_r0 g /\
              abs(SND(ns_rpair c g lab H)) < &2 * ns69g_r0 g /\ ns_zvec k' /\
              ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
              ns69g_cen g lab + FST(ns_rpair c g lab H) % ns_vr +
              SND(ns_rpair c g lab H) % ns_vt + k'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_rpair] THEN CONV_TAC SELECT_CONV THEN
  REWRITE_TAC[EXISTS_PAIR_THM; FST; SND] THEN ASM_MESON_TAC[]);;

let NS_PF_CLASSES_VCOORD = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H.
     ns_slot_system c g /\ H IN ns_rect c g (ns69g_r0 g) lab
     ==> &0 <= ns_vcoord c g lab H /\ ns_vcoord c g lab H <= ns_Ls c g lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_slot_system] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a") (K ALL_TAC)))
    ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`]
               NS_PF_CLASSES_RPAIR) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `H IN ns_rect c g (ns69g_r0 g) lab` THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k':real^2` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `H IN ns_rect c g (ns69g_r0 g) lab` THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real` (X_CHOOSE_THEN `k:real^2`
    STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `rp = ns_rpair c g lab H` THEN
  SUBGOAL_THEN `(xi - FST(rp:real#real)) % ns_vr + (et - SND rp) % ns_vt = k' - k:real^2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns69g_cen g lab + xi % ns_vr + et % ns_vt + k =
                  ns69g_cen g lab + FST(rp:real#real) % ns_vr + SND rp % ns_vt + k':real^2`
    MP_TAC THENL
     [MATCH_MP_TAC(MESON[] `!a b c:real^2. c = a /\ c = b ==> a = b`) THEN
      EXISTS_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                          (H:real^2)` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "a" (MP_TAC o SPECL [`xi - FST(rp:real#real)`; `et - SND(rp:real#real)`;
                                   `k' - k:real^2`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`k':real^2`; `k:real^2`] NS_PF_CLASSES_ZVEC_ADD) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  SUBGOAL_THEN `SND(rp:real#real) = et` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_vcoord; ns_Ls] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 * ns69g_r0 g / ns_cband (ns69_h c) (ns_lband lab) =
                (&2 * ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Slot condition (b): one band, at most one label per point.               *)
(* ------------------------------------------------------------------------- *)

(* Adapted from NS_JG_JGINV, NS_JPOW_JGINV, NS_JPOW_JIPOW of                 *)
(* ns_sec69_asm.ml.                                                          *)
let NS_PF_CLASSES_JPOW_JIPOW = prove
 (`(!y. ns_Jg (ns_Jginv y) = y /\ ns_Jginv (ns_Jg y) = y) /\
   (!c y. ns_Jpow c (ns_Jginv y) = ns_Jginv (ns_Jpow c y)) /\
   (!c y. ns_Jpow c (ns_Jipow c y) = y)`,
  SUBGOAL_THEN `!y. ns_Jg (ns_Jginv y) = y /\ ns_Jginv (ns_Jg y) = y` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Jg; ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!c y. ns_Jpow c (ns_Jginv y) = ns_Jginv (ns_Jpow c y)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow; ns_Jipow]);;

let NS_PF_CLASSES_JPOW_ADD = prove
 (`!m n y. ns_Jpow (m + n) y = ns_Jpow m (ns_Jpow n y)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; ns_Jpow]);;

let NS_PF_CLASSES_RECT_ARECT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H.
     &0 < ns69g_r0 g /\ H IN ns_rect c g (ns69g_r0 g) lab
     ==> ns_Jipow (ns_ilev (ns69_h c) (ns_lband lab) -
                   (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))) H
         IN ns_arect c g (&2 * ns69g_r0 g) lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rect; ns_arect; IN_ELIM_THM] THEN
  ABBREV_TAC `e = ns_ilev (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `d = e - ns_clev (ns69_h c) (ns_lband lab)` THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`; `k:real^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `e:num = d + (e - d)` SUBST1_TAC THENL [EXPAND_TAC "d" THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_CLASSES_JPOW_ADD] THEN
  SUBGOAL_THEN `(d + (e - d)) - d = e - d:num` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_PF_CLASSES_JPOW_JIPOW]);;

let NS_PF_CLASSES_ONE_LABEL = prove
 (`!(c:ns69ctx) (g:ns69geo) lab lab' (p:real^(3,2)finite_sum).
     ns_slot_system c g /\ lab IN ns_labels c g /\ lab' IN ns_labels c g /\
     ns_lband lab = ns_lband lab' /\
     fstcart p IN ns_Kstar c g lab /\ fstcart p IN ns_Kstar c g lab' /\
     sndcart p IN ns_rect c g (ns69g_r0 g) lab /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab'
     ==> lab = lab'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_Kphys c g lab INTER ns_Kphys c g lab' = {})` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `ns_unchart (ns69_h c) (ns_lband lab) (fstcart(p:real^(3,2)finite_sum))` THEN
    REWRITE_TAC[ns_Kphys; IN_IMAGE] THEN CONJ_TAC THEN
    EXISTS_TAC `fstcart(p:real^(3,2)finite_sum)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_arect c g (&2 * ns69g_r0 g) lab INTER ns_arect c g (&2 * ns69g_r0 g) lab' = {})`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `ns_Jipow (ns_ilev (ns69_h c) (ns_lband lab) -
                   (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)))
                 (sndcart(p:real^(3,2)finite_sum))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_RECT_ARECT THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CLASSES_RECT_ARECT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* Fragment f8: finitely many labels per band (the active region is         *)
(* bounded), and the flat weight beats every inverse power of the edge       *)
(* distance at both shell edges, so amplitudes bounded by the wave weights  *)
(* vanish on the shell edges.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The active region is bounded.                                             *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_RPOW_LE2 = prove
 (`!q a. &0 < q /\ q <= &2 /\ &0 <= a /\ a <= &1 ==> q rpow a <= &2`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `q <= &1` THENL
   [TRANS_TAC REAL_LE_TRANS `&1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS `q rpow &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1]]]);;

let NS_PF_CLASSES_ACTIVE_BOUND = prove
 (`!(c:ns69ctx) x. ns69_fixed c /\ x IN ns_active c
     ==> abs(x$1) <= ns69_Xb c + &1 /\ abs(x$2) <= &2 /\ abs(x$3) <= &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  UNDISCH_TAC `x IN ns_active c` THEN REWRITE_TAC[ns_active; IN_ELIM_THM; ns_qs; ns_Xc] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN
  MP_TAC(SPECL [`ns69_h c`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_LOWER) THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < (x:real^3)$3`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = ns_q (ns69_h c) ((x:real^3)$2) ((x:real^3)$3)` THEN
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `(x:real^3)$1 pow 2 <= (ns69_Xb c + &1) pow 2` MP_TAC THENL
     [SUBGOAL_THEN `(x:real^3)$1 pow 2 <= &2 * q * ns69_Xb c` ASSUME_TAC THENL
       [UNDISCH_TAC `(x:real^3)$1 pow 2 / (&2 * q) <= ns69_Xb c` THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `q * ns69_Xb c <= &2 * ns69_Xb c` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `ns69_Xb c - &1` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `q rpow (&2 * ns69_h c - &1) = inv(q rpow (&1 - &2 * ns69_h c))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RPOW_NEG] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < q rpow (&1 - &2 * ns69_h c) /\ q rpow (&1 - &2 * ns69_h c) <= &2`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC NS_PF_CLASSES_RPOW_LE2 THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:real^3)$2 pow 2 < q rpow (&1 - &2 * ns69_h c)` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:real^3)$2 pow 2 * q rpow (&2 * ns69_h c - &1) < &1` THEN
      ASM_REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs((x:real^3)$2) <= abs(&2)` MP_TAC THENL
     [REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* Finitely many integers of bounded absolute value.                          *)
let NS_PF_CLASSES_FINITE_INT_ABS = prove
 (`!N. FINITE {i:int | abs(real_of_int i) <= N}`,
  GEN_TAC THEN MP_TAC(SPEC `N:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:int | --(&M) <= i /\ i <= &M}` THEN
  REWRITE_TAC[FINITE_INT_SEG; SUBSET; IN_ELIM_THM; int_le; int_neg_th; int_of_num_th] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_CLASSES_LABELS_FINITE = prove
 (`!(c:ns69ctx) (g:ns69geo) n. ns69_fixed c /\ 1 <= ns69g_n0 g
     ==> FINITE {lab | lab IN ns_labels c g /\ ns_lband lab = n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:num#(int#int#int)#bool->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY; ns_labels] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_mesh n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_mesh; ns_bS; REAL_LT_INV_EQ] THEN
    REPEAT(MATCH_MP_TAC REAL_POW_LT) THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `N = (ns69_Xb c + &3) / ns_mesh n + &2` THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\pr:(int#int#int)#bool. ((n:num),FST pr,SND pr))
          (({i:int | abs(real_of_int i) <= N} CROSS
            ({i:int | abs(real_of_int i) <= N} CROSS {i:int | abs(real_of_int i) <= N}))
           CROSS (:bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN REPEAT(MATCH_MP_TAC FINITE_CROSS THEN CONJ_TAC) THEN
    REWRITE_TAC[FINITE_BOOL; NS_PF_CLASSES_FINITE_INT_ABS];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_UNIV] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; ns_lband; ns_labels; IN_ELIM_THM; ns_lbox] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `a1:int`; `a2:int`; `a3:int`; `s:bool`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a1:int`; `a2:int`; `a3:int`; `s:bool`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(ns_sbox (&2) m (a1,a2,a3) INTER ns_active c = {})` THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_CLASSES_ACTIVE_BOUND) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN UNDISCH_TAC `x IN ns_sbox (&2) m (a1,a2,a3)` THEN
  ASM_REWRITE_TAC[ns_sbox; ns_gridpt; IN_ELIM_THM; VECTOR_MUL_COMPONENT; VECTOR_3; FST; SND] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `3` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `1` th)) THEN
  REWRITE_TAC[ARITH; VECTOR_3] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!j t. 1 <= j /\ j <= 3 /\ abs((x:real^3)$j) <= ns69_Xb c + &3 /\
          abs(x$j - ns_mesh n * t) <= &2 * ns_mesh n
          ==> abs t <= N`
  (LABEL_TAC "cb") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "N" THEN
    MATCH_MP_TAC(REAL_ARITH `abs t - &2 <= y ==> abs t <= y + &2`) THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `abs(ns_mesh n * t) = ns_mesh n * abs t` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < x ==> abs x = x`]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN USE_THEN "cb" MATCH_MP_TAC THENL
   [EXISTS_TAC `1`; EXISTS_TAC `2`; EXISTS_TAC `3`] THEN
  ASM_REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The flat weight beats inverse powers of the edge distance.               *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_EXP_DECAY = prove
 (`!a b e. &0 < a /\ &0 < e
     ==> ?eta. &0 < eta /\
               !L. &0 < L /\ L < eta ==> inv(L) pow b * exp(--(a / L pow 2)) < e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = &(b + 1) pow (b + 1) * inv(a) pow (b + 1)` THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  EXISTS_TAC `min (&1) (e / (K + &1))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `L:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `exp(--(a / L pow 2)) <= &(b + 1) pow (b + 1) * (L pow 2 / a) pow (b + 1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `a / L pow 2 = inv(L pow 2 / a)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INV_DIV]; ALL_TAC] THEN
    MATCH_MP_TAC CUTOFF_EXP_NEG_INV_LE THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(L) pow b * &(b + 1) pow (b + 1) * (L pow 2 / a) pow (b + 1) = K * L pow (b + 2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    REWRITE_TAC[REAL_POW_DIV; REAL_POW_POW; real_div; REAL_POW_INV] THEN
    SUBGOAL_THEN `L pow (2 * (b + 1)) = L pow b * L pow (b + 2)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `inv(L pow b) * L pow b = &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_MUL_LINV THEN ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `inv(L) pow b * &(b + 1) pow (b + 1) * (L pow 2 / a) pow (b + 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LET_TRANS `K * L` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `b + 2 = SUC(b + 1)`; real_pow] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `(K + &1) * L < e` MP_TAC THENL
     [UNDISCH_TAC `L < e / (K + &1)` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 <= K ==> &0 < K + &1`] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let NS_PF_CLASSES_SQRT_EXP = prove
 (`!x. sqrt(exp x) = exp(x / &2)`,
  GEN_TAC THEN MATCH_MP_TAC SQRT_UNIQUE THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  REWRITE_TAC[REAL_POW_2; GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_CLASSES_LOG_LE_RATIO = prove
 (`!x y. &0 < y /\ y <= x ==> log(x / y) <= (x - y) / y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x / y = &1 + (x - y) / y` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC LOG_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC);;

let NS_PF_CLASSES_SQRT_FLATW_LE = prove
 (`!a L w. &0 < w /\ w <= exp(--(a / L pow 2)) ==> sqrt w <= exp(--((a / &2) / L pow 2))`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `sqrt(exp(--(a / L pow 2)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[NS_PF_CLASSES_SQRT_EXP] THEN REWRITE_TAC[REAL_EXP_MONO_LE; real_div] THEN
    REAL_ARITH_TAC]);;

let NS_PF_CLASSES_EDGE_LEFT = prove
 (`!aa ab Xa Xb b e e1 X.
     &0 < Xa /\ Xa < X /\ X < Xb /\ &0 <= aa /\ &0 <= ab /\
     X - Xa < Xa * min e1 (min (&1) (log(&2 * Xb / (Xa + Xb)))) /\ X - Xa < (Xb - Xa) / &2 /\
     (!L. &0 < L /\ L < e1 ==> inv(L) pow b * exp(--((aa / &2) / L pow 2)) < e)
     ==> inv(ns_delta Xa Xb X) pow b * sqrt(ns_flatw aa ab Xa Xb X) < e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `L1 = log(X / Xa)` THEN ABBREV_TAC `L2 = log(Xb / X)` THEN
  ABBREV_TAC `l0 = log(&2 * Xb / (Xa + Xb))` THEN
  SUBGOAL_THEN `&0 < L1` ASSUME_TAC THENL
   [EXPAND_TAC "L1" THEN MP_TAC(SPECL [`X:real`; `Xa:real`] NS_PF_CLASSES_LOG_RATIO) THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `L1 < min e1 (min (&1) l0)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `(X - Xa) / Xa` THEN CONJ_TAC THENL
     [EXPAND_TAC "L1" THEN MATCH_MP_TAC NS_PF_CLASSES_LOG_LE_RATIO THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `l0 < L2` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l0"; "L2"] THEN
    SUBGOAL_THEN `&2 * Xb / (Xa + Xb) = Xb * inv((Xa + Xb) / &2) /\ Xb / X = Xb * inv X`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `inv((Xa + Xb) / &2) < inv X /\ &0 < inv((Xa + Xb) / &2)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Xb * inv((Xa + Xb) / &2) /\ &0 < Xb * inv X` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MONO_LT] THEN MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_delta Xa Xb X = L1` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_delta] THEN
    UNDISCH_TAC `L1 < min e1 (min (&1) l0)` THEN UNDISCH_TAC `l0 < L2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`aa:real`; `ab:real`; `Xa:real`; `Xb:real`; `X:real`] NS_PF_CLASSES_FLATW_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LET_TRANS `inv(L1) pow b * exp(--((aa / &2) / L1 pow 2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      MATCH_MP_TAC NS_PF_CLASSES_SQRT_FLATW_LE THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `L1 < min e1 (min (&1) l0)` THEN REAL_ARITH_TAC]);;

let NS_PF_CLASSES_EDGE_RIGHT = prove
 (`!aa ab Xa Xb b e e2 X.
     &0 < Xa /\ Xa < X /\ X < Xb /\ &0 <= aa /\ &0 <= ab /\
     Xb - X < Xa * min e2 (min (&1) (log((Xa + Xb) / (&2 * Xa)))) /\ Xb - X < (Xb - Xa) / &2 /\
     (!L. &0 < L /\ L < e2 ==> inv(L) pow b * exp(--((ab / &2) / L pow 2)) < e)
     ==> inv(ns_delta Xa Xb X) pow b * sqrt(ns_flatw aa ab Xa Xb X) < e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `L1 = log(X / Xa)` THEN ABBREV_TAC `L2 = log(Xb / X)` THEN
  ABBREV_TAC `l1 = log((Xa + Xb) / (&2 * Xa))` THEN
  SUBGOAL_THEN `&0 < L2` ASSUME_TAC THENL
   [EXPAND_TAC "L2" THEN MP_TAC(SPECL [`Xb:real`; `X:real`] NS_PF_CLASSES_LOG_RATIO) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < min e2 (min (&1) l1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < Xa * min e2 (min (&1) l1)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_MUL_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `L2 < min e2 (min (&1) l1)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `(Xb - X) / X` THEN CONJ_TAC THENL
     [EXPAND_TAC "L2" THEN MATCH_MP_TAC NS_PF_CLASSES_LOG_LE_RATIO THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
      SUBGOAL_THEN `Xa * min e2 (min (&1) l1) <= X * min e2 (min (&1) l1)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `l1 < L1` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l1"; "L1"] THEN
    SUBGOAL_THEN `(Xa + Xb) / (&2 * Xa) = ((Xa + Xb) / &2) * inv Xa /\ X / Xa = X * inv Xa`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv Xa` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ((Xa + Xb) / &2) * inv Xa /\ &0 < X * inv Xa` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MONO_LT] THEN MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_delta Xa Xb X = L2` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_delta] THEN
    UNDISCH_TAC `L2 < min e2 (min (&1) l1)` THEN UNDISCH_TAC `l1 < L1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`aa:real`; `ab:real`; `Xa:real`; `Xb:real`; `X:real`] NS_PF_CLASSES_FLATW_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LET_TRANS `inv(L2) pow b * exp(--((ab / &2) / L2 pow 2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      MATCH_MP_TAC NS_PF_CLASSES_SQRT_FLATW_LE THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `L2 < min e2 (min (&1) l1)` THEN REAL_ARITH_TAC]);;

let NS_PF_CLASSES_EDGE_1D = prove
 (`!aa ab Xa Xb b e. &0 < Xa /\ Xa < Xb /\ &0 < aa /\ &0 < ab /\ &0 < e
     ==> ?eta. &0 < eta /\
               !X. Xa < X /\ X < Xb /\ (X < Xa + eta \/ Xb - eta < X)
                   ==> inv(ns_delta Xa Xb X) pow b * sqrt(ns_flatw aa ab Xa Xb X) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`aa / &2`; `b:num`; `e:real`] NS_PF_CLASSES_EXP_DECAY) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`ab / &2`; `b:num`; `e:real`] NS_PF_CLASSES_EXP_DECAY) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `&0 < log(&2 * Xb / (Xa + Xb)) /\ &0 < log((Xa + Xb) / (&2 * Xa))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THENL
     [SUBGOAL_THEN `&0 < Xa + Xb` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `&2 * x / y = (&2 * x) / y`] THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 < &2 * Xa` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `min (Xa * min e1 (min (&1) (log(&2 * Xb / (Xa + Xb)))))
                  (min (Xa * min e2 (min (&1) (log((Xa + Xb) / (&2 * Xa))))) ((Xb - Xa) / &2))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `X:real` THEN STRIP_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_EDGE_LEFT THEN EXISTS_TAC `e1:real` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_CLASSES_EDGE_RIGHT THEN EXISTS_TAC `e2:real` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_CLASSES_EDGE_ARITH = prove
 (`!R s q0 eta D.
     &0 < R /\ &0 < s /\ s <= &1 /\ s <= R / &2 /\ &0 < q0 /\ &0 < eta /\ &0 < D /\
     s * (&2 * R + &1) <= eta * q0 /\ s * (&2 * R + &1) <= D * q0
     ==> &0 < (s * (&2 * R + s)) / (&2 * q0) /\ (s * (&2 * R + s)) / (&2 * q0) < eta /\
         (s * (&2 * R + s)) / (&2 * q0) < D /\
         &0 < (s * (&2 * R - s)) / (&2 * q0) /\ (s * (&2 * R - s)) / (&2 * q0) < eta /\
         (s * (&2 * R - s)) / (&2 * q0) < D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < s * (&2 * R + s) /\ s * (&2 * R + s) <= s * (&2 * R + &1) /\
                &0 < s * (&2 * R - s) /\ s * (&2 * R - s) <= s * (&2 * R + &1)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * q0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ] THEN
  SUBGOAL_THEN `&0 < eta * q0 /\ &0 < D * q0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Points of the shell arbitrarily close to an edge point, along the R line, *)
(* where the wave weight beats a given inverse power of the edge distance.   *)
let NS_PF_CLASSES_EDGE_POINTS = prove
 (`!(c:ns69ctx) p b e d.
     ns69_fixed c /\ p IN ns_ldom (ns69_h c) /\
     (ns_Xc (ns69_h c) (fstcart p) = ns69_Xa c \/ ns_Xc (ns69_h c) (fstcart p) = ns69_Xb c) /\
     &0 < e /\ &0 < d
     ==> ?q. dist(q,p) < d /\ sndcart q = sndcart p /\ q IN ns_cshell c /\
             ns_shelld c q pow b * sqrt(ns_shellw c q) < e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "edge") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(SPECL [`ns69_aa c`; `ns69_ab c`; `ns69_Xa c`; `ns69_Xb c`; `b:num`; `e:real`]
               NS_PF_CLASSES_EDGE_1D) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eta"))) THEN
  SUBGOAL_THEN `&0 < fstcart(p:real^(3,2)finite_sum)$1 /\ &0 < fstcart p$3 /\
                inv(&4) < ns_qs (ns69_h c) (fstcart p) /\ ns_qs (ns69_h c) (fstcart p) < &4`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum)) =
                fstcart p$1 pow 2 / (&2 * ns_qs (ns69_h c) (fstcart p))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Xc]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. ns_Xc (ns69_h c) (fstcart(p + s % pastecart (basis 1:real^3) (vec 0:real^2))) =
        (fstcart(p:real^(3,2)finite_sum)$1 + s) pow 2 / (&2 * ns_qs (ns69_h c) (fstcart p))`
  (LABEL_TAC "X") THENL
   [GEN_TAC THEN REWRITE_TAC[ns_Xc; NS_PF_CLASSES_RSHIFT]; ALL_TAC] THEN
  ABBREV_TAC `R = fstcart(p:real^(3,2)finite_sum)$1` THEN
  ABBREV_TAC `q0 = ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `D = ns69_Xb c - ns69_Xa c` THEN
  SUBGOAL_THEN `&0 < q0 /\ &0 < D /\ &0 < &2 * R + &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (eta * q0) / (&2 * R + &1) /\ &0 < (D * q0) / (&2 * R + &1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  ABBREV_TAC `s0 = min (d / &2) (min (&1) (min (R / &2)
                     (min ((eta * q0) / (&2 * R + &1)) ((D * q0) / (&2 * R + &1)))))` THEN
  SUBGOAL_THEN `&0 < s0 /\ s0 < d /\ s0 <= &1 /\ s0 <= R / &2 /\
                s0 <= (eta * q0) / (&2 * R + &1) /\ s0 <= (D * q0) / (&2 * R + &1)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "s0" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s0 * (&2 * R + &1) <= eta * q0 /\ s0 * (&2 * R + &1) <= D * q0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`R:real`; `s0:real`; `q0:real`; `eta:real`; `D:real`] NS_PF_CLASSES_EDGE_ARITH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "edge" DISJ_CASES_TAC THENL
   [EXISTS_TAC `p + s0 % pastecart (basis 1:real^3) (vec 0:real^2)` THEN
    SUBGOAL_THEN
     `ns_Xc (ns69_h c) (fstcart(p + s0 % pastecart (basis 1:real^3) (vec 0:real^2))) =
      ns69_Xa c + (s0 * (&2 * R + s0)) / (&2 * q0)` ASSUME_TAC THENL
     [USE_THEN "X" (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum)) = ns69_Xa c` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `&0 < q0` THEN CONV_TAC REAL_FIELD;
      ALL_TAC];
    EXISTS_TAC `p + --s0 % pastecart (basis 1:real^3) (vec 0:real^2)` THEN
    SUBGOAL_THEN
     `ns_Xc (ns69_h c) (fstcart(p + --s0 % pastecart (basis 1:real^3) (vec 0:real^2))) =
      ns69_Xb c - (s0 * (&2 * R - s0)) / (&2 * q0)` ASSUME_TAC THENL
     [USE_THEN "X" (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum)) = ns69_Xb c` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `&0 < q0` THEN CONV_TAC REAL_FIELD;
      ALL_TAC]] THEN
  REWRITE_TAC[NS_PF_CLASSES_RSHIFT; ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM;
              ns_shelld; ns_shellw] THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  USE_THEN "eta" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* Cut-off amplitudes vanish on the lifted domain outside the open shell     *)
(* (their supports lie in the closed shell, and on its edges the wave       *)
(* bounds force zero by continuity).                                         *)
let NS_PF_CLASSES_CUT_EDGE_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p.
     ns69_fixed c /\ ns_slot_system c g /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\
     p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c)
     ==> a lab p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum)) = ns69_Xa c \/
                ns_Xc (ns69_h c) (fstcart p) = ns69_Xb c` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p IN ns_cshell c)` THEN REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM] THEN
    UNDISCH_TAC `p IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_ldom (ns69_h c)) ((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab) /\
    ?C b. !x. x IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                        &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
              ==> norm(a lab x) <=
                  C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                  (ns_bS (ns_lband lab) * ns_shelld c x) pow b *
                  sqrt(ns_shellw c x) * P lab (ns_vcoord c g lab (sndcart x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_wcls_cut c g P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)` THEN
    REWRITE_TAC[ns_wcls_cut; ns_wcls; ns_wbound] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list` o check (is_forall o concl)) THEN
      REWRITE_TAC[ALL; iterated_partial] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN X_GEN_TAC `x:real^(3,2)finite_sum` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "wb") THEN
  SUBGOAL_THEN `((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab) continuous (at p)`
  MP_TAC THENL
   [SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`;
                   `ns_ldom (ns69_h c)`] CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(MP_TAC o SPEC `norm((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p) / &2`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_HALF; NORM_POS_LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))) THEN
  USE_THEN "wb" (LABEL_TAC "wb1") THEN
  ABBREV_TAC `Kc = abs C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                   ns_bS (ns_lband lab) pow b` THEN
  SUBGOAL_THEN `&0 <= Kc` ASSUME_TAC THENL
   [EXPAND_TAC "Kc" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN
    TRY(MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE]) THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  ABBREV_TAC `ep = (norm((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p) / &2) / (Kc + &1)` THEN
  SUBGOAL_THEN `&0 < ep` ASSUME_TAC THENL
   [EXPAND_TAC "ep" THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[REAL_HALF; NORM_POS_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`; `b:num`; `ep:real`; `d:real`]
               NS_PF_CLASSES_EDGE_POINTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:real^(3,2)finite_sum` STRIP_ASSUME_TAC) THEN
  USE_THEN "cont" (MP_TAC o C MP (ASSUME `dist(q:real^(3,2)finite_sum,p) < d`) o
                   SPEC `q:real^(3,2)finite_sum`) THEN
  DISCH_TAC THEN
  MP_TAC(MATCH_MP NS_PF_CLASSES_SHELL (CONJ (ASSUME `ns69_fixed c`)
    (ASSUME `(q:real^(3,2)finite_sum) IN ns_cshell c`))) THEN STRIP_TAC THEN
  USE_THEN "wb1" (MP_TAC o SPEC `q:real^(3,2)finite_sum`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[ns_Ecl; IN_ELIM_THM] THEN
    MATCH_MP_TAC NS_PF_CLASSES_VCOORD THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ABBREV_TAC `t = ns_shelld c q pow b * sqrt(ns_shellw c q)` THEN
  SUBGOAL_THEN
   `C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha * (ns_bS (ns_lband lab) * ns_shelld c q) pow b *
    sqrt(ns_shellw c q) * P lab (ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum))) <= Kc * t`
  ASSUME_TAC THENL
   [EXPAND_TAC "Kc" THEN EXPAND_TAC "t" THEN REWRITE_TAC[REAL_POW_MUL] THEN
    SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) (ns_lband lab) rpow alpha /\
                  &0 <= ns_bS (ns_lband lab) pow b /\ &0 <= ns_shelld c q pow b /\
                  &0 <= sqrt(ns_shellw c q) /\
                  &0 < P lab (ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum))) /\
                  P lab (ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum))) <= &1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LE; NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE; SQRT_POS_LE] THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS] THEN
      TRY(MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `Y = ns_beps (ns69_h c) (ns_lband lab) rpow alpha * ns_bS (ns_lband lab) pow b *
                    ns_shelld c q pow b * sqrt(ns_shellw c q)` THEN
    SUBGOAL_THEN `&0 <= Y` ASSUME_TAC THENL
     [EXPAND_TAC "Y" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `abs C * Y * P lab (ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x = C * y /\ C * y <= abs C * y ==> x <= abs C * y`) THEN
      CONJ_TAC THENL
       [EXPAND_TAC "Y" THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]];
      TRANS_TAC REAL_LE_TRANS `abs C * Y * &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "Y" THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Kc * t <= Kc * ep` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Kc * ep < norm((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p) / &2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(Kc + &1) * ep =
                  norm((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p) / &2`
    MP_TAC THENL
     [EXPAND_TAC "ep" THEN MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab q) <
                norm(a lab p) / &2` MP_TAC THENL
   [ABBREV_TAC `B1 = C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                     (ns_bS (ns_lband lab) * ns_shelld c q) pow b *
                     sqrt(ns_shellw c q) * P lab (ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum)))` THEN
    ABBREV_TAC `X1 = Kc * t` THEN ABBREV_TAC `X2 = Kc * ep` THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `dist((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab q,a lab p) <
               norm(a lab p) / &2` THEN
  REWRITE_TAC[dist] THEN CONV_TAC NORM_ARITH);;

(* ========================================================================= *)
(* Fragment f9: Proposition 6.6 (6.31), second case: the zero harmonic of a  *)
(* product of cut-off wave coefficients, summed over the labels of a band,   *)
(* is a mean coefficient (no temporal cutoff needed since P <= 1, as in the  *)
(* Lean).  Per band only finitely many labels exist; on the lifted domain    *)
(* the sum may be taken over all of them; at each point at most one label   *)
(* contributes to any derivative (slot condition (b)); the zero extension    *)
(* across the shell edges comes from the flat weight.                        *)
(* ========================================================================= *)

let NS_PF_CLASSES_RE_CNJ = prove
 (`!u v:complex. Re(u * cnj v) = u dot v`,
  REWRITE_TAC[complex_mul; cnj; RE; IM] THEN REWRITE_TAC[DOT_2; RE_DEF; IM_DEF] THEN
  REAL_ARITH_TAC);;

let NS_PF_CLASSES_RECNJ_BILINEAR = prove
 (`bilinear (\u v:complex. lift(Re(u * cnj v)))`,
  REWRITE_TAC[NS_PF_CLASSES_RE_CNJ; BILINEAR_DOT]);;

let NS_PF_CLASSES_ITERATED_PARTIAL_VSUM = prove
 (`!l (U:real^M->bool) (f:A->real^M->real^N) k.
    open U /\ FINITE k /\ (!i. i IN k ==> smooth_map_on U (f i))
    ==> !x. x IN U
            ==> iterated_partial l (\x. vsum k (\i. f i x)) x = vsum k (\i. iterated_partial l (f i) x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ETA_AX] THEN
  MAP_EVERY X_GEN_TAC [`U:real^M->bool`; `f:A->real^M->real^N`; `k:A->bool`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\y. vsum k (\i. iterated_partial t ((f:A->real^M->real^N) i) y)) (x:real^M)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL [`h:num`; `\i:A. iterated_partial t ((f:A->real^M->real^N) i)`; `k:A->bool`;
                   `x:real^M`] PARTIAL_DERIVATIVE_VSUM) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `U:real^M->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_PF_CLASSES_OPEN_OFFSUPP = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     open {q:real^(3,2)finite_sum | ~(sndcart q IN ns_rect c g (ns69g_r0 g) lab /\
                                      fstcart q IN ns_Kstar c g lab)}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{q:real^(3,2)finite_sum | ~(sndcart q IN ns_rect c g (ns69g_r0 g) lab /\
                                fstcart q IN ns_Kstar c g lab)} =
    (:real^(3,2)finite_sum) DIFF
    ({q | sndcart q IN ns_rect c g (ns69g_r0 g) lab} INTER {q | fstcart q IN ns_Kstar c g lab})`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM closed] THEN MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART; LINEAR_FSTCART; NS_PF_CLASSES_CLOSED_RECT;
           ns_Kstar; CLOSED_CLOSURE]);;

(* Off the closed rectangle and slow support of its label, a product term   *)
(* vanishes near the point, so all its derivatives vanish there.            *)
let NS_PF_CLASSES_TERM_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b lab p l.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\
     ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab /\ fstcart p IN ns_Kstar c g lab)
     ==> iterated_partial l (\x. lift(Re(a lab x * cnj(b lab x)))) p = vec 0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `iterated_partial l (\x:real^(3,2)finite_sum. vec 0:real^1) p` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | ~(sndcart q IN ns_rect c g (ns69g_r0 g) lab /\
                                           fstcart q IN ns_Kstar c g lab)}` THEN
    REWRITE_TAC[NS_PF_CLASSES_OPEN_OFFSUPP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab q = vec 0` THENL
     [ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; RE_CX; LIFT_NUM];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                     `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                     `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]];
    REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID]]);;

let NS_PF_CLASSES_CUT_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p.
     &0 < ns69g_r0 g /\ ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\ ~(p IN ns_Edom c g lab)
     ==> a lab p = vec 0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p = vec 0` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC `~(p IN ns_Edom c g lab)` THEN REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
  ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]);;

(* On the lifted domain the label sum may run over all labels of the band.  *)
let NS_PF_CLASSES_ZH_REP = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b n p.
    &0 < ns69g_r0 g /\ ns_wcls_cut c g P alpha a
    ==> lift(sum {lab | lab IN ns_labels c g /\ ns_lband lab = n /\ p IN ns_Edom c g lab}
                 (\lab. Re(a lab p * cnj(b lab p)))) =
        vsum {lab | lab IN ns_labels c g /\ ns_lband lab = n} (\lab. lift(Re(a lab p * cnj(b lab p))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUM; o_DEF] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_EDOM) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; RE_CX; LIFT_NUM]);;

(* At each point of the shell at most one label of the band contributes.    *)
let NS_PF_CLASSES_ZH_ONE = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b n p l.
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ ns_slot_system c g /\
    ns_wcls_cut c g P alpha a /\ ns_wcls_cut c g P beta b /\ p IN ns_ldom (ns69_h c)
    ==> iterated_partial l
          (\p. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = n}
                    (\lab. lift(Re(a lab p * cnj(b lab p))))) p = vec 0 \/
        ?lab. lab IN ns_labels c g /\ ns_lband lab = n /\
              sndcart p IN ns_rect c g (ns69g_r0 g) lab /\ fstcart p IN ns_Kstar c g lab /\
              iterated_partial l
                (\p. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = n}
                          (\lab. lift(Re(a lab p * cnj(b lab p))))) p =
              iterated_partial l (\x. lift(Re(a lab x * cnj(b lab x)))) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l
      (\p. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = n}
                (\lab. lift(Re((a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p *
                               cnj(b lab p))))) p =
    vsum {lab | lab IN ns_labels c g /\ ns_lband lab = n}
         (\lab. iterated_partial l (\x. lift(Re(a lab x * cnj(b lab x)))) p)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `ns_ldom (ns69_h c)`;
                   `\lab x. lift(Re((a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab x *
                                    cnj(b lab x)))`;
                   `{lab | lab IN ns_labels c g /\ ns_lband lab = n}`]
                  NS_PF_CLASSES_ITERATED_PARTIAL_VSUM) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_LABELS_FINITE] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns_ldom (ns69_h c)`; `\u v:complex. lift(Re(u * cnj v))`;
                   `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                   `(b:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`]
                  SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
    ASM_REWRITE_TAC[NS_PF_CLASSES_RECNJ_BILINEAR] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `ns_wcls_cut c g P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)` THEN
    UNDISCH_TAC `ns_wcls_cut c g P beta (b:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)` THEN
    REWRITE_TAC[ns_wcls_cut] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `S0 = {lab | lab IN ns_labels c g /\ ns_lband lab = n /\
                          sndcart(p:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab /\
                          fstcart p IN ns_Kstar c g lab}` THEN
  SUBGOAL_THEN
   `vsum {lab | lab IN ns_labels c g /\ ns_lband lab = n}
         (\lab. iterated_partial l (\x. lift(Re((a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab x *
                                                  cnj(b lab x)))) p) =
    vsum S0 (\lab. iterated_partial l (\x. lift(Re(a lab x * cnj(b lab x)))) p)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
     [EXPAND_TAC "S0" THEN SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "S0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_CLASSES_TERM_OFF THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(lab IN ns_labels c g /\ ns_lband lab = n /\
                   sndcart(p:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab /\
                   fstcart p IN ns_Kstar c g lab)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `S0:num#(int#int#int)#bool->bool = {}` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[VSUM_CLAUSES]; ALL_TAC] THEN
  DISJ2_TAC THEN FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `lab0:num#(int#int#int)#bool`) THEN
  SUBGOAL_THEN `S0 = {lab0:num#(int#int#int)#bool}` SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s x:num#(int#int#int)#bool. x IN s /\ (!y. y IN s ==> y = x) ==> s = {x}`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab1:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `(lab0:num#(int#int#int)#bool) IN S0` THEN UNDISCH_TAC `(lab1:num#(int#int#int)#bool) IN S0` THEN
    EXPAND_TAC "S0" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_CLASSES_ONE_LABEL THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `p:real^(3,2)finite_sum`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `lab0:num#(int#int#int)#bool` THEN REWRITE_TAC[VSUM_SING] THEN
  UNDISCH_TAC `(lab0:num#(int#int#int)#bool) IN S0` THEN EXPAND_TAC "S0" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

let NS_PF_CLASSES_SQRTW2 = prove
 (`!w P. &0 <= w /\ &0 < P /\ P <= &1
         ==> &0 <= (sqrt w * P) * (sqrt w * P) /\ (sqrt w * P) * (sqrt w * P) <= w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(sqrt w * P) * (sqrt w * P) = w * P pow 2` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM SQRT_POW_2] THEN ASM_SIMP_TAC[SQRT_POW_2] THEN
    REWRITE_TAC[REAL_POW_2] THEN MP_TAC(SPEC `w:real` SQRT_POW_2) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_POW_2] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC]);;

(* The products of the cut-off amplitudes on the W domain, mean weight.     *)
let NS_PF_CLASSES_ZH_WPROD = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b.
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
    ns_wcls_cut c g P alpha a /\ ns_wcls_cut c g P beta b
    ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                              &0 <= ns_vcoord c g lab (sndcart p) /\
                              ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                  (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                  (\lab. ns_shelld c) (\lab p. ns_shellw c p) (alpha + beta)
                  (\lab x. lift(Re(a lab x * cnj(b lab x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_wcls_cut c g P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)` THEN
  UNDISCH_TAC `ns_wcls_cut c g P beta (b:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)` THEN
  REWRITE_TAC[ns_wcls_cut; ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "wb")) (LABEL_TAC "sb")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "wa")) (LABEL_TAC "sa")) THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                (sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) *
                (sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p)))` THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CLASSES_SQRTW2 THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\lab:num#(int#int#int)#bool.
                    {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                         p IN ns_cshell c /\ &0 <= ns_vcoord c g lab (sndcart p) /\
                         ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;
                 `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_ldom (ns69_h c) else {}`;
                 `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))`;
                 `alpha:real`; `beta:real`; `\u v:complex. lift(Re(u * cnj v))`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `b:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_CLASSES_WB_BILINEAR) THEN
  REWRITE_TAC[NS_PF_CLASSES_RECNJ_BILINEAR] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_Ecl] THEN ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Proposition 6.6 (6.31), zero harmonic (conjunct 5 of                      *)
(* NS_PF_CLASSES_PROP_6_6 below).                                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CLASSES_MCLS_ZERO_HARMONIC = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b.
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ ns_slot_system c g /\ ns_wcls_cut c g P alpha a /\
    ns_wcls_cut c g P beta b /\ (!lab v. &0 < P lab v /\ P lab v <= &1)
    ==> ns_mcls c (ns69g_n0 g) (alpha + beta)
          (\n p. lift(sum {lab | lab IN ns_labels c g /\ ns_lband lab = n /\ p IN ns_Edom c g lab}
                          (\lab. Re(a lab p * cnj(b lab p)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_ldom (ns69_h c))
                ((a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab) /\ ns_zper (a lab) /\
              smooth_map_on (ns_ldom (ns69_h c))
                ((b:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab) /\ ns_zper (b lab)`
  (LABEL_TAC "ab") THENL
   [UNDISCH_TAC `ns_wcls_cut c g P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)` THEN
    UNDISCH_TAC `ns_wcls_cut c g P beta (b:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)` THEN
    REWRITE_TAC[ns_wcls_cut] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n p. lift(sum {lab | lab IN ns_labels c g /\ ns_lband lab = n /\ p IN ns_Edom c g lab}
                    (\lab. Re((a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p *
                              cnj(b lab p))))) =
    (\n p. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = n}
                (\lab. lift(Re(a lab p * cnj(b lab p)))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_ZH_REP THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_mcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_LABELS_FINITE] THEN
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ns_ldom (ns69_h c)`; `\u v:complex. lift(Re(u * cnj v))`;
                     `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                     `(b:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`]
                    SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_RECNJ_BILINEAR];
      MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `k:real^2`] THEN
      STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      BETA_TAC THEN
      USE_THEN "ab" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
      REWRITE_TAC[ns_zper] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                     `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                     `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_EDGE_ZERO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; RE_CX; LIFT_NUM]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`; `beta:real`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `b:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`] NS_PF_CLASSES_ZH_WPROD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_wbound] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM NS_PF_CLASSES_DIM5]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `bb:num` (LABEL_TAC "wp"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C`; `bb:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_GROWTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `&0 <= abs C * ns_beps (ns69_h c) n rpow (alpha + beta) *
                       (ns_bS n * ns_shelld c p) pow bb * ns_shellw c p` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_SIMP_TAC[RPOW_POS_LE; NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`; `beta:real`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `b:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `n:num`; `p:real^(3,2)finite_sum`; `l:num list`] NS_PF_CLASSES_ZH_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC MP_TAC) THENL
   [ASM_REWRITE_TAC[NORM_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lab:num#(int#int#int)#bool` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "wp" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[ns_Ecl; IN_ELIM_THM] THEN
    MATCH_MP_TAC NS_PF_CLASSES_VCOORD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment fZ: Proposition 6.6 as the single theorem NS_PF_CLASSES_PROP_6_6 *)
(* (seven conjuncts).  Two of its hypotheses cannot be dropped:              *)
(*  - conjuncts 1 (sums) and 6 (derivatives) assume ns69_fixed c: without    *)
(*    it the chart domain need not be open (q is an @-value for h outside    *)
(*    (0,1/2)) and S lg need not be >= 1 (Xa <= 0), so the junk derivatives  *)
(*    at non-interior points break both rules;                               *)
(*  - conjuncts 3 (M.W) and 4 (W.W) assume &0 < ns69g_r0 g: for a geometry   *)
(*    with r0 = 0 the open label domain E+ is empty while E is not, so W     *)
(*    imposes no smoothness on the bounded points (the hypothesis follows    *)
(*    from ns_slot_system c g, already a hypothesis of conjunct 5).          *)
(* ========================================================================= *)

let NS_PF_CLASSES_PROP_6_6 = prove
 (`(!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) f'.
    ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\ ns_mcls c n0 alpha f'
    ==> ns_mcls c n0 alpha (\n p. f n p + f' n p)) /\
 (!(c:ns69ctx) n0 alpha beta (f:num->real^(3,2)finite_sum->real^1) (f':num->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\ ns_mcls c n0 beta f'
    ==> ns_mcls c n0 (alpha + beta) (\n p. drop(f n p) % f' n p)) /\
 (!(c:ns69ctx) (g:ns69geo) P alpha beta (f:num->real^(3,2)finite_sum->real^1)
   (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ ns_mcls c (ns69g_n0 g) alpha f /\
    ns_wcls c g P beta a /\ (!lab v. &0 < P lab v /\ P lab v <= &1)
    ==> ns_wcls c g P (alpha + beta) (\lab p. drop(f (ns_lband lab) p) % a lab p)) /\
 (!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b.
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ ns_wcls c g P alpha a /\
    ns_wcls c g P beta b /\ (!lab v. &0 < P lab v /\ P lab v <= &1)
    ==> ns_wcls c g P (alpha + beta) (\lab p. a lab p * b lab p)) /\
 (!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b.
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ ns_slot_system c g /\ ns_wcls_cut c g P alpha a /\ ns_wcls_cut c g P beta b /\
    (!lab v. &0 < P lab v /\ P lab v <= &1)
    ==> ns_mcls c (ns69g_n0 g) (alpha + beta)
          (\n p. lift(sum {lab | lab IN ns_labels c g /\ ns_lband lab = n /\ p IN ns_Edom c g lab}
                          (\lab. Re(a lab p * cnj(b lab p)))))) /\
 (!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) i.
    ns69_fixed c /\ ns_mcls c n0 alpha f /\ 1 <= i /\ i <= 5
    ==> ns_mcls c n0 alpha (\n. partial_derivative i (f n))) /\
 (!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 alpha f
    ==> ns_mcls c n0 (alpha - ns_kap) (\n. ns_cop_r (ns69_h c) n (f n)) /\
        ns_mcls c n0 (alpha + &1) (\n. ns_cop_z (ns69_h c) n (f n)) /\
        ns_mcls c n0 alpha (\n p. ns_cfac (ns69_h c) n % ns_tdir ns_vt (f n) p) /\
        ns_mcls c n0 (alpha + &1) (\n p. --(ns_beps (ns69_h c) n) % partial_derivative 3 (f n) p))`,
  REPEAT CONJ_TAC THEN
  FIRST (map MATCH_ACCEPT_TAC
    [NS_PF_CLASSES_MCLS_ADD; NS_PF_CLASSES_MCLS_MUL; NS_PF_CLASSES_WCLS_MMUL;
     NS_PF_CLASSES_WCLS_WMUL; NS_PF_CLASSES_MCLS_ZERO_HARMONIC; NS_PF_CLASSES_MCLS_PARTIAL;
     NS_PF_CLASSES_MCLS_OPS]));;

(* Conjuncts 3 and 4 in slot-system form (ns_slot_system c g, as in the      *)
(* hypotheses of ns69_setup, in place of &0 < ns69g_r0 g), for the files     *)
(* that use Proposition 6.6.                                                 *)
let NS_PF_CLASSES_WCLS_MMUL_SLOT = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (f:num->real^(3,2)finite_sum->real^1)
   (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ ns_slot_system c g /\ ns_mcls c (ns69g_n0 g) alpha f /\
    ns_wcls c g P beta a /\ (!lab v. &0 < P lab v /\ P lab v <= &1)
    ==> ns_wcls c g P (alpha + beta) (\lab p. drop(f (ns_lband lab) p) % a lab p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WCLS_MMUL THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ns_slot_system]);;

let NS_PF_CLASSES_WCLS_WMUL_SLOT = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b.
    ns69_fixed c /\ 1 <= ns69g_n0 g /\ ns_slot_system c g /\ ns_wcls c g P alpha a /\
    ns_wcls c g P beta b /\ (!lab v. &0 < P lab v /\ P lab v <= &1)
    ==> ns_wcls c g P (alpha + beta) (\lab p. a lab p * b lab p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_WCLS_WMUL THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ns_slot_system]);;

