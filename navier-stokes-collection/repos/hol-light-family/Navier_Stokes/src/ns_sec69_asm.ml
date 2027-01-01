(* ========================================================================= *)
(* Unit ns_sec69_asm: the assembly of Sections 6-9 (fragments fA1-fA3):      *)
(* Prop 9.9 and NS_SEC69_THEOREM_3_1 from the component theorems of the      *)
(* ns_pf_ files.                                                             *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
(* Only the files whose theorems the assembly uses directly are loaded here; *)
(* the other ns_pf_ files enter as dependencies of ns_pf_cycle_run.ml and    *)
(* ns_pf_stagebounds.ml.                                                     *)
needs "src/ns_pf_sum.ml";;
needs "src/ns_pf_leadext.ml";;
needs "src/ns_pf_cycle_run.ml";;
needs "src/ns_pf_stagebounds.ml";;

prioritize_real();;

type_invention_error := true;;


(* ========================================================================= *)
(* Fragment fA1 (assembly): the exponent ledger, the used form of            *)
(* Lemma 6.1, and generic lemmas: runs of a step relation, difference        *)
(* sequences and their telescoping, linearity facts.                         *)
(* ========================================================================= *)

(* The exponent ledger (Lean ExponentLedger.all_stage_arithmetic) and the   *)
(* cumulative checks of (9.9): pure rational arithmetic.                     *)
let NS_LEDGER = prove
 (`(!j. ns_Bexp (SUC j) < ns_Bexp j + ns_gain_part (ns_sig j) /\
      ns_Bexp (SUC j) < ns_Bexp j + ns_gain_sign (ns_sig j) /\
      ns_Bexp (SUC j) < ns_Hexp j /\
      ns_Cexp (SUC j) < ns_Cexp j + min (&17 / &100) (&1 - &4 * ns_kap) /\
      ns_Cexp (SUC j) < ns_Cexp j + &9 / &10 - &4 * ns_kap) /\
  (!j. &17 / &25 < ns_Bexp j - ns_kap /\ &9 / &10 < ns_Hexp j /\ &19 / &10 < ns_Hexp j + &1 /\
      &17 / &100 < ns_gain_bar (ns_sig j) /\ ns_Bexp 0 = &7 / &10 /\ ns_Cexp 0 = &6 / &5 /\
      &(SUC j) / &10 <= ns_Bexp j + &1 / &2 - ns_kap /\ &(SUC j) / &10 <= ns_Hexp j)`,
  REWRITE_TAC[ns_Bexp; ns_Cexp; ns_Hexp; ns_sig; ns_gain_part; ns_gain_sign; ns_gain_bar; ns_kap;
              GSYM REAL_OF_NUM_SUC] THEN
  CONJ_TAC THEN GEN_TAC THEN MP_TAC(SPEC `j:num` REAL_POS) THEN REAL_ARITH_TAC);;

(* Lemma 6.1, used form (Lean SlotSystem.cross_product_zero): lifted fields  *)
(* supported in distinct overlapping labels have zero product.               *)
let NS_LEMMA_6_1_USE = prove
 (`!(c:ns69ctx) (g:ns69geo) lab lab' (F1:real^(3,1)finite_sum->real^2->real^1)
    (F2:real^(3,1)finite_sum->real^2->real^1).
    ns_slot_system c g /\ lab IN ns_labels c g /\ lab' IN ns_labels c g /\ ~(lab = lab') /\
    (!z y. ~(F1 z y = vec 0)
           ==> ns_mer z IN ns_Kphys c g lab /\ y IN ns_arect c g (&2 * ns69g_r0 g) lab) /\
    (!z y. ~(F2 z y = vec 0)
           ==> ns_mer z IN ns_Kphys c g lab' /\ y IN ns_arect c g (&2 * ns69g_r0 g) lab')
    ==> !z y. drop(F1 z y) * drop(F2 z y) = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_slot_system] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`z:real^(3,1)finite_sum`; `y:real^2`] THEN
  ASM_CASES_TAC `(F1:real^(3,1)finite_sum->real^2->real^1) z y = vec 0` THEN
  ASM_REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO] THEN
  ASM_CASES_TAC `(F2:real^(3,1)finite_sum->real^2->real^1) z y = vec 0` THEN
  ASM_REWRITE_TAC[DROP_VEC; REAL_MUL_RZERO] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* Lattice algebra of the covering matrix Jg and Lemma 6.2, descent part.    *)
let NS_ZVEC_JG = prove
 (`!y. ns_zvec y ==> ns_zvec (ns_Jg y)`,
  REWRITE_TAC[ns_zvec; ns_Jg; VECTOR_2] THEN SIMP_TAC[INTEGER_ADD; INTEGER_MUL; INTEGER_CLOSED]);;

let NS_ZVEC_JPOW_ADD = prove
 (`!i d (a:real^2). ns_zvec (ns_Jpow i a) ==> ns_zvec (ns_Jpow (i + d) a)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ADD_CLAUSES; ns_Jpow; NS_ZVEC_JG]);;

let NS_JGINV_ADD = prove
 (`!y y'. ns_Jginv (y + y') = ns_Jginv y + ns_Jginv y'`,
  REWRITE_TAC[ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_JIPOW_ADD = prove
 (`!c y y'. ns_Jipow c (y + y') = ns_Jipow c y + ns_Jipow c y'`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jipow; NS_JGINV_ADD]);;

let NS_JG_JGINV = prove
 (`!y. ns_Jg (ns_Jginv y) = y /\ ns_Jginv (ns_Jg y) = y`,
  REWRITE_TAC[ns_Jg; ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN REAL_ARITH_TAC);;

let NS_JPOW_JGINV = prove
 (`!c y. ns_Jpow c (ns_Jginv y) = ns_Jginv (ns_Jpow c y)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow; NS_JG_JGINV]);;

let NS_JPOW_JIPOW = prove
 (`!c y. ns_Jpow c (ns_Jipow c y) = y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow; ns_Jipow; NS_JPOW_JGINV; NS_JG_JGINV]);;

(* Lemma 6.2, descent part: descent passes to coarser levels,                *)
(* and descent to the common level gives Z^2-periodic chart views.          *)
let NS_LEMMA_6_2_DESCENT = prove
 (`(!i i' s (G:real^(3,2)finite_sum->real^N). i <= i' /\ ns_descends i' s G ==> ns_descends i s G) /\
   (!h n a (G:real^(3,2)finite_sum->real^N).
      ns_descends (ns_clev h n) (IMAGE (ns_unchart h n) (ns_cdom h)) G
      ==> ns_zper (\p. if fstcart p IN ns_cdom h then ns_view h n a G p else vec 0))`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ns_descends; LE_EXISTS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `d:num`) ASSUME_TAC) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_ZVEC_JPOW_ADD];
    REPEAT GEN_TAC THEN REWRITE_TAC[ns_descends; ns_zper] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `k:real^2`] THEN DISCH_TAC THEN
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART; NS_JIPOW_ADD] THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`pastecart (ns_unchart h n (fstcart(p:real^(3,2)finite_sum)))
                  (ns_Jipow (ns_clev h n) (sndcart p)):real^(3,2)finite_sum`;
       `ns_Jipow (ns_clev h n) (k:real^2)`]) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; ns_tshift; NS_JPOW_JIPOW] THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]; SIMP_TAC[]]]);;

(* Proposition 6.6, angular selection: the integral of e^(i N theta) over    *)
(* a period vanishes for an integer N /= 0.                                  *)
let NS_PROP_6_6_ANGULAR = prove
 (`!N. integer N /\ ~(N = &0)
        ==> integral (interval[lift(&0),lift(&2 * pi)]) (\s:real^1. cexp(ii * Cx(N * drop s))) = Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  SUBGOAL_THEN `~(ii * Cx N = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE; II_NZ; CX_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&0) = (\s:real^1. cexp(ii * Cx(N * drop s)) / (ii * Cx N)) (lift(&2 * pi)) -
             (\s:real^1. cexp(ii * Cx(N * drop s)) / (ii * Cx N)) (lift(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP; REAL_MUL_RZERO; COMPLEX_MUL_RZERO; CEXP_0] THEN
    SUBGOAL_THEN `ii * Cx(N * &2 * pi) = Cx(&2 * N * pi) * ii` SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SIMP_TAC[CEXP_INTEGER_2PI] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
  REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  MP_TAC(INST [`\w. cexp(ii * Cx N * w) / (ii * Cx N)`,`f:complex->complex`;
               `cexp(ii * Cx N * Cx(drop x))`,`f':complex`; `x:real^1`,`a:real^1`]
         HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
  REWRITE_TAC[CX_MUL; COMPLEX_MUL_ASSOC] THEN ANTS_TAC THENL
   [COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(ii * Cx N = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[]]);;

(* Lemma 8.6, generic torus part (from ns_torus_inv.ml): the Diophantine     *)
(* bound (6.7) and the torus inverse (8.19) with a loss of four derivatives. *)
let NS_LEMMA_8_6_TORUS = prove
 (`(!k:real^2. ns_zvec k /\ ~(k = vec 0)
            ==> &1 / &6 / (&1 + norm k) <= abs(ns_vt dot k) /\
                &1 / &6 / (&1 + norm k) <= abs(ns_vr dot k)) /\
  (!l. ALL (\i. 1 <= i /\ i <= 5) l
      ==> ?C. !(F0:real^(3,2)finite_sum->real^N) B p.
                smooth_map_on (:real^(3,2)finite_sum) F0 /\ ns_zper F0 /\ (!x. ns_ymean F0 x = vec 0) /\
                (!l' q. ALL (\i. 1 <= i /\ i <= 5) l' /\ LENGTH l' <= LENGTH l + 4 /\ fstcart q = fstcart p
                        ==> norm(iterated_partial l' F0 q) <= B)
                ==> smooth_map_on (:real^(3,2)finite_sum) (ns_tinv F0) /\ ns_zper (ns_tinv F0) /\
                    (!x. ns_ymean (ns_tinv F0) x = vec 0) /\ (!q. ns_tdir ns_vt (ns_tinv F0) q = F0 q) /\
                    norm(iterated_partial l (ns_tinv F0) p) <= C * B)`,
  REWRITE_TAC[NS_TI_DIOPHANTINE; NS_TI_INVERSE]);;

(* Purely algebraic parts of Corollary 7.8, Proposition 7.6 (the Cramer      *)
(* reconstruction, Lean SignedCovariance.cross_reconstruct) and Lemma 7.7    *)
(* (the principal symbol, Lean CurlGeometry.principal_symbol_realizes).      *)
let NS_COR_7_8 = prove
 (`!(A:real^3) (B:real^3) (A':real^3) (B':real^3).
    ns_rtcov (A + A') (B + B') =
    ns_rtcov A B + ns_rtcov A' B' +
    (&1 / &2) % vector[A$1 * A'$2 + A'$1 * A$2 + B$1 * B'$2 + B'$1 * B$2;
                       A$1 * A'$3 + A'$1 * A$3 + B$1 * B'$3 + B'$1 * B$3]`,
  REWRITE_TAC[ns_rtcov; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PROP_7_6_CRAMER = prove
 (`!(H:real^2^2) (Tv:real^2) (S:real^2).
    ns_strict_cone H Tv
    ==> H ** vector[&2 * ns_ampl H Tv$1 * ns_incr H Tv S$1; &2 * ns_ampl H Tv$2 * ns_incr H Tv S$2] = S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_strict_cone; ns_ampl; ns_incr; VECTOR_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ns_det2 (H:real^2^2) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&0 < ns_cramer (H:real^2^2) Tv$1` THEN
    ASM_REWRITE_TAC[ns_cramer; VECTOR_2; real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_cramer (H:real^2^2) Tv$1) /\ &0 < sqrt(ns_cramer H Tv$2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. &0 < y ==> &2 * y * x / (&2 * y) = x` (fun th -> ASM_SIMP_TAC[th]) THENL
   [CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_vector_mul; LAMBDA_BETA; ARITH; SUM_2;
              ns_cramer; VECTOR_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2] THEN
  UNDISCH_TAC `~(ns_det2 (H:real^2^2) = &0)` THEN REWRITE_TAC[ns_det2] THEN CONV_TAC REAL_FIELD);;
let NS_LEMMA_7_7_SYMBOL = prove
 (`!(n:real^3) (t:num->complex) kk i.
    ~(kk = &0) /\ ~(n = vec 0) /\ ns_cdot n t = Cx(&0) /\ 1 <= i /\ i <= 3
    ==> ii * Cx kk * ns_ccross n (\k. ns_curlpot kk n t k) i = t i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cdot] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((n:real^3) dot n = &0)` ASSUME_TAC THENL [ASM_REWRITE_TAC[DOT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(kk * ((n:real^3) dot n)) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_ENTIRE]; ALL_TAC] THEN
  UNDISCH_TAC `vsum (1..3) (\k. Cx((n:real^3)$k) * t k) = Cx(&0)` THEN
  REWRITE_TAC[VSUM_3] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Cx(kk * ((n:real^3) dot n)) = Cx kk * (Cx(n$1) * Cx(n$1) + Cx(n$2) * Cx(n$2) + Cx(n$3) * Cx(n$3))`
  ASSUME_TAC THENL
   [REWRITE_TAC[DOT_3; CX_MUL; CX_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx kk * (Cx ((n:real^3)$1) * Cx (n$1) + Cx (n$2) * Cx (n$2) + Cx (n$3) * Cx (n$3)) =
                  Cx(&0))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_ccross; ns_curlpot; ARITH_EQ] THEN
  UNDISCH_TAC `~(Cx kk * (Cx ((n:real^3)$1) * Cx (n$1) + Cx (n$2) * Cx (n$2) + Cx (n$3) * Cx (n$3)) =
                 Cx(&0))` THEN
  UNDISCH_TAC `Cx ((n:real^3)$1) * t 1 + Cx (n$2) * t 2 + Cx (n$3) * t 3 = Cx (&0)` THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* Runs: a step relation that can always be continued gives a sequence.      *)
let NS_RUN_EXISTS = prove
 (`!(S:num->A->bool) (R:num->A->A->bool) a0.
     S 0 a0 /\ (!j a. S j a ==> ?b. S (SUC j) b /\ R j a b)
     ==> ?f. f 0 = a0 /\ (!j. S j (f j)) /\ (!j. R j (f j) (f (SUC j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_TAC `nx:num->A->A`) THEN
  MP_TAC(ISPECL [`a0:A`; `\(b:A) (j:num). (nx:num->A->A) j b`] num_RECURSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:num->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!j. (S:num->A->bool) j (f j)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

(* Difference sequences telescope.                                           *)
let NS_DSEQ_VSUM = prove
 (`!(Fs:num->real^(3,1)finite_sum->real^N) J z. vsum(0..J) (\j. ns_dseq Fs j z) = Fs J z`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ns_dseq]; ALL_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_dseq; NOT_SUC; SUC_SUB1] THEN VECTOR_ARITH_TAC);;

let NS_DSEQ_VSUM_FUN = prove
 (`!(Fs:num->real^(3,1)finite_sum->real^N) J. (\w. vsum(0..J) (\j. ns_dseq Fs j w)) = Fs J`,
  REWRITE_TAC[FUN_EQ_THM; NS_DSEQ_VSUM]);;

let NS_DSEQ_0 = prove
 (`!(Fs:num->real^(3,1)finite_sum->real^N). ns_dseq Fs 0 = Fs 0`,
  REWRITE_TAC[ns_dseq]);;

let NS_DSEQ_SUC = prove
 (`!(Fs:num->real^(3,1)finite_sum->real^N) j.
     ns_dseq Fs (SUC j) = \z. Fs (SUC j) z - Fs j z`,
  REWRITE_TAC[ns_dseq; NOT_SUC; SUC_SUB1]);;

let NS_DIV_SUB_AT = prove
 (`!(f:real^(3,1)finite_sum->real^3) g z.
     f differentiable at z /\ g differentiable at z
     ==> ns_div (\z. f z - g z) z = ns_div f z - ns_div g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_SUB; VECTOR_SUB_COMPONENT; SUM_SUB_NUMSEG]);;

let NS_DSEQ_SMOOTH = prove
 (`!s (Fs:num->real^(3,1)finite_sum->real^N) j.
     open s /\ (!i. smooth_map_on s (Fs i)) ==> smooth_map_on s (ns_dseq Fs j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[NS_DSEQ_0; NS_DSEQ_SUC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX]);;

let NS_PREFIX_DSEQ = prove
 (`!(Fpot:num->real^(3,1)finite_sum->real^3) (Fdir:num->real^(3,1)finite_sum->real^3)
    (Fpr:num->real^(3,1)finite_sum->real^1) J.
     ns_prefix_vel (ns_dseq Fpot) (ns_dseq Fdir) J = (\z. ns_curl (Fpot J) z + Fdir J z) /\
     ns_prefix_pr (ns_dseq Fpr) J = Fpr J`,
  REWRITE_TAC[ns_prefix_vel; ns_prefix_pr; NS_DSEQ_VSUM_FUN; NS_DSEQ_VSUM; ETA_AX]);;

let NS_PGAIN_PROPS = prove
 (`!h. &0 < h
       ==> (!j. 1 <= j ==> &0 < ns_pgain h j) /\
           (!i j. 1 <= i /\ i <= j ==> ns_pgain h i <= ns_pgain h j) /\
           (!M. ?j. M <= ns_pgain h j) /\
           (!M. ?J. M <= ns_pres h J)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pgain; ns_pres; ns_sig] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV2_EQ; REAL_OF_NUM_LT; REAL_OF_NUM_LE; ARITH];
    X_GEN_TAC `M:real` THEN MP_TAC(SPEC `(&10 * M) / h` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    X_GEN_TAC `M:real` THEN MP_TAC(SPEC `(&10 * M) / h` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC]);;

let NS_SF_INCR = prove
 (`!h qb (Fpot:num->real^(3,1)finite_sum->real^3) (Fdir:num->real^(3,1)finite_sum->real^3)
    (Fpr:num->real^(3,1)finite_sum->real^1).
    (!j l. ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C b. !z. z IN ns_local_domain h qb
                 ==> norm(iterated_partial l (\z. Fpot (SUC j) z - Fpot j z) z) +
                     norm(iterated_partial l (\z. Fdir (SUC j) z - Fdir j z) z) +
                     norm(iterated_partial l (\z. Fpr (SUC j) z - Fpr j z) z)
                     <= C * ns_qlog h z pow b * ns_qq h z rpow (ns_pgain h (SUC j) - ns_ell h (LENGTH l)))
    ==> (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
               ==> ?C b. !z. z IN ns_local_domain h qb
                     ==> norm(iterated_partial l (ns_dseq Fpot j) z) +
                         norm(iterated_partial l (ns_dseq Fdir j) z) +
                         norm(iterated_partial l (ns_dseq Fpr j) z)
                         <= C * ns_qlog h z pow b * ns_qq h z rpow (ns_pgain h j - ns_ell h (LENGTH l)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_DSEQ_SUC] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let NS_SF_U0 = prove
 (`!h qb (Fpot:num->real^(3,1)finite_sum->real^3) (Fdir:num->real^(3,1)finite_sum->real^3)
    (Fvel:num->real^(3,1)finite_sum->real^3).
    open (ns_local_domain h qb) /\
    (!z. z IN ns_local_domain h qb ==> Fvel 0 z = ns_curl (Fpot 0) z + Fdir 0 z) /\
    (!X1 X2. &0 < X1
             ==> ?K. !l. ALL (\i. 1 <= i /\ i <= 4) l
                         ==> ?C b. !z. z IN ns_local_domain h qb /\ X1 <= ns_XX h z /\ ns_XX h z <= X2
                                       ==> norm(iterated_partial l (Fvel 0) z)
                                           <= C * ns_qlog h z pow b * ns_qq h z rpow (--(K (LENGTH l))))
    ==> (!X1 X2. &0 < X1
             ==> ?K. !l. ALL (\i. 1 <= i /\ i <= 4) l
                         ==> ?C b. !z. z IN ns_local_domain h qb /\ X1 <= ns_XX h z /\ ns_XX h z <= X2
                                       ==> norm(iterated_partial l
                                                  (\z. ns_curl (ns_dseq Fpot 0) z + ns_dseq Fdir 0 z) z)
                                           <= C * ns_qlog h z pow b * ns_qq h z rpow (--(K (LENGTH l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_DSEQ_0] THEN
  MAP_EVERY X_GEN_TAC [`X1:real`; `X2:real`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X1:real`; `X2:real`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `K:num->real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `l:num list` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
  EXISTS_TAC `ns_local_domain h qb` THEN ASM_SIMP_TAC[]);;

let NS_SF_RESID = prove
 (`!h qb (Fpot:num->real^(3,1)finite_sum->real^3) (Fdir:num->real^(3,1)finite_sum->real^3)
    (Fpr:num->real^(3,1)finite_sum->real^1) (Fvel:num->real^(3,1)finite_sum->real^3).
    &0 < h /\ open (ns_local_domain h qb) /\
    (!J z. z IN ns_local_domain h qb ==> Fvel J z = ns_curl (Fpot J) z + Fdir J z) /\
    (?Kr. !J l. ALL (\i. 1 <= i /\ i <= 4) l
                ==> ?C b. !N. ?C'. !z. z IN ns_local_domain h qb
                      ==> norm(iterated_partial l (\z. ns_residual (&1) (Fvel J) (Fpr J) z) z)
                          <= C * ns_qlog h z pow b * ns_qq h z rpow (ns_pres h J - Kr (LENGTH l)) +
                             C' * ns_qq h z pow N)
    ==> ?rho Kr.
          (!M. ?J. M <= rho J) /\
          (!J l. ALL (\i. 1 <= i /\ i <= 4) l
                 ==> ?C b. !N. ?C'.
                       !z. z IN ns_local_domain h qb
                           ==> norm(iterated_partial l
                                      (\z. ns_residual (&1) (ns_prefix_vel (ns_dseq Fpot) (ns_dseq Fdir) J)
                                                       (ns_prefix_pr (ns_dseq Fpr) J) z) z)
                               <= C * ns_qlog h z pow b * ns_qq h z rpow (rho J - Kr (LENGTH l)) +
                                  C' * ns_qq h z pow N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `Kr:num->real`)))) THEN
  MAP_EVERY EXISTS_TAC [`ns_pres h`; `Kr:num->real`] THEN
  ASM_SIMP_TAC[NS_PGAIN_PROPS; NS_PREFIX_DSEQ] THEN
  MAP_EVERY X_GEN_TAC [`J:num`; `l:num list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`J:num`; `l:num list`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C':real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
  EXISTS_TAC `ns_local_domain h qb` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`&1`; `Fvel (J:num):real^(3,1)finite_sum->real^3`;
                 `Fpr (J:num):real^(3,1)finite_sum->real^1`;
                 `\z. ns_curl ((Fpot:num->real^(3,1)finite_sum->real^3) J) z + Fdir J z`;
                 `Fpr (J:num):real^(3,1)finite_sum->real^1`;
                 `ns_local_domain h qb`; `y:real^(3,1)finite_sum`] NS_RESIDUAL_LOCAL) THEN
  ASM_SIMP_TAC[]);;

let NS_SF_STRUCT = prove
 (`!h qb Xa Xb (AB:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
    (pB:real^(3,1)finite_sum->real^1) (Fpot:num->real^(3,1)finite_sum->real^3)
    (Fdir:num->real^(3,1)finite_sum->real^3) (Fpr:num->real^(3,1)finite_sum->real^1).
    &0 < Xa /\ open (ns_local_domain h qb) /\
    (!j. smooth_map_on (ns_local_domain h qb) (Fdir j)) /\
    (!j z. z IN ns_local_domain h qb
           ==> Fdir j z$3 = &0 /\ fstcart z$1 * Fdir j z$1 + fstcart z$2 * Fdir j z$2 = &0 /\
               ns_div (Fdir j) z = &0) /\
    (!j z. z IN ns_local_domain h qb /\ (ns_XX h z < Xa \/ Xb < ns_XX h z)
           ==> Fpot j z = AB z /\ Fdir j z = BB z /\ Fpr j z = pB z)
    ==> ns_stage_structure h qb (Xa / &2) (Xb + &1) (ns_dseq Fpot) (ns_dseq Fdir) (ns_dseq Fpr) /\
        (!z. z IN ns_local_domain h qb /\ (ns_XX h z <= Xa / &2 \/ Xb + &1 <= ns_XX h z)
             ==> ns_dseq Fpot 0 z = AB z /\ ns_dseq Fdir 0 z = BB z /\ ns_dseq Fpr 0 z = pB z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2 (LABEL_TAC "az") (LABEL_TAC "sp"))))) THEN
  SUBGOAL_THEN `!X. X <= Xa / &2 \/ Xb + &1 <= X ==> X < Xa \/ Xb < X` (LABEL_TAC "xx") THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_stage_structure; NS_DSEQ_0] THEN REPEAT CONJ_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[NS_DSEQ_0; NS_DSEQ_SUC] THENL
     [USE_THEN "az" (MATCH_MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(Fdir:num->real^(3,1)finite_sum->real^3) (SUC j)`;
                   `(Fdir:num->real^(3,1)finite_sum->real^3) j`; `z:real^(3,1)finite_sum`]
                  NS_DIV_SUB_AT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_local_domain h qb` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[VECTOR_SUB_COMPONENT] THEN
    USE_THEN "az" (fun th ->
      MP_TAC(MP (SPECL [`SUC j`; `z:real^(3,1)finite_sum`] th) (ASSUME `z IN ns_local_domain h qb`)) THEN
      MP_TAC(MP (SPECL [`j:num`; `z:real^(3,1)finite_sum`] th) (ASSUME `z IN ns_local_domain h qb`))) THEN
    REAL_ARITH_TAC;
    INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; NS_DSEQ_SUC] THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `ns_XX h z < Xa \/ Xb < ns_XX h z` ASSUME_TAC THENL
     [USE_THEN "xx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "sp" (fun th ->
      MP_TAC(MP (SPECL [`SUC j`; `z:real^(3,1)finite_sum`] th)
                (CONJ (ASSUME `z IN ns_local_domain h qb`)
                      (ASSUME `ns_XX h z < Xa \/ Xb < ns_XX h z`))) THEN
      MP_TAC(MP (SPECL [`j:num`; `z:real^(3,1)finite_sum`] th)
                (CONJ (ASSUME `z IN ns_local_domain h qb`)
                      (ASSUME `ns_XX h z < Xa \/ Xb < ns_XX h z`)))) THEN
    SIMP_TAC[VECTOR_SUB_REFL];
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    USE_THEN "sp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "xx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_SF_ONESIDED = prove
 (`!h qb (X:num->real^(3,1)finite_sum->real^N).
    open (ns_local_domain h qb) /\ (!j. smooth_map_on (ns_local_domain h qb) (X j)) /\
    (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qb /\ ALL (\i. 1 <= i /\ i <= 4) l
                    ==> ?M. !z. z IN ns_local_domain h qb /\ fstcart z IN K0 /\
                                c1 <= ns_qq h z /\ ns_qq h z <= c2
                                ==> norm(iterated_partial l (X j) z) <= M)
    ==> (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qb /\ ALL (\i. 1 <= i /\ i <= 4) l
                    ==> ?M. !z. z IN ns_local_domain h qb /\ fstcart z IN K0 /\
                                c1 <= ns_qq h z /\ ns_qq h z <= c2
                                ==> norm(iterated_partial l (ns_dseq X j) z) <= M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b"))) THEN
  INDUCT_TAC THEN REWRITE_TAC[NS_DSEQ_0; NS_DSEQ_SUC] THEN
  MAP_EVERY X_GEN_TAC [`K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN
  STRIP_TAC THENL [USE_THEN "b" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "b" (fun th ->
    MP_TAC(SPECL [`SUC j`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M1:real`)] THEN
  USE_THEN "b" (fun th ->
    MP_TAC(SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M2:real`)] THEN
  EXISTS_TAC `M1 + M2:real` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qb`;
                 `(X:num->real^(3,1)finite_sum->real^N) (SUC j)`;
                 `(X:num->real^(3,1)finite_sum->real^N) j`] TEXT_ITERATED_PARTIAL_SUB_OPEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `z IN ns_local_domain h qb`)]) THEN
  MATCH_MP_TAC(NORM_ARITH `norm(a:real^N) <= x /\ norm(b:real^N) <= y ==> norm(a - b) <= x + y`) THEN
  ASM_SIMP_TAC[]);;

let NS_SF_ONESIDED3 = prove
 (`!h qb (Fpot:num->real^(3,1)finite_sum->real^3) (Fdir:num->real^(3,1)finite_sum->real^3)
    (Fpr:num->real^(3,1)finite_sum->real^1).
    open (ns_local_domain h qb) /\
    (!j. smooth_map_on (ns_local_domain h qb) (Fpot j) /\
         smooth_map_on (ns_local_domain h qb) (Fdir j) /\
         smooth_map_on (ns_local_domain h qb) (Fpr j)) /\
    (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qb /\ ALL (\i. 1 <= i /\ i <= 4) l
                    ==> ?M. !z. z IN ns_local_domain h qb /\ fstcart z IN K0 /\
                                c1 <= ns_qq h z /\ ns_qq h z <= c2
                                ==> norm(iterated_partial l (Fpot j) z) <= M /\
                                    norm(iterated_partial l (Fdir j) z) <= M /\
                                    norm(iterated_partial l (Fpr j) z) <= M)
    ==> (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qb /\ ALL (\i. 1 <= i /\ i <= 4) l
                        ==> ?M. !z. z IN ns_local_domain h qb /\ fstcart z IN K0 /\
                                    c1 <= ns_qq h z /\ ns_qq h z <= c2
                                    ==> norm(iterated_partial l (ns_dseq Fpot j) z) <= M /\
                                        norm(iterated_partial l (ns_dseq Fdir j) z) <= M /\
                                        norm(iterated_partial l (ns_dseq Fpr j) z) <= M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one"))) THEN
  SUBGOAL_THEN
   `!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qb /\ ALL (\i. 1 <= i /\ i <= 4) l
                   ==> ?M. !z. z IN ns_local_domain h qb /\ fstcart z IN K0 /\
                               c1 <= ns_qq h z /\ ns_qq h z <= c2
                               ==> norm(iterated_partial l (ns_dseq (Fpot:num->real^(3,1)finite_sum->real^3) j) z) <= M`
  (LABEL_TAC "p1") THENL
   [MATCH_MP_TAC NS_SF_ONESIDED THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN
    STRIP_TAC THEN
    USE_THEN "one" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qb /\ ALL (\i. 1 <= i /\ i <= 4) l
                   ==> ?M. !z. z IN ns_local_domain h qb /\ fstcart z IN K0 /\
                               c1 <= ns_qq h z /\ ns_qq h z <= c2
                               ==> norm(iterated_partial l (ns_dseq (Fdir:num->real^(3,1)finite_sum->real^3) j) z) <= M`
  (LABEL_TAC "p2") THENL
   [MATCH_MP_TAC NS_SF_ONESIDED THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN
    STRIP_TAC THEN
    USE_THEN "one" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qb /\ ALL (\i. 1 <= i /\ i <= 4) l
                   ==> ?M. !z. z IN ns_local_domain h qb /\ fstcart z IN K0 /\
                               c1 <= ns_qq h z /\ ns_qq h z <= c2
                               ==> norm(iterated_partial l (ns_dseq (Fpr:num->real^(3,1)finite_sum->real^1) j) z) <= M`
  (LABEL_TAC "p3") THENL
   [MATCH_MP_TAC NS_SF_ONESIDED THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN
    STRIP_TAC THEN
    USE_THEN "one" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN
  STRIP_TAC THEN
  USE_THEN "p1" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M1:real`)] THEN
  USE_THEN "p2" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M2:real`)] THEN
  USE_THEN "p3" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M3:real`)] THEN
  EXISTS_TAC `abs M1 + abs M2 + abs M3:real` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `z IN ns_local_domain h qb /\ fstcart z IN K0 /\ c1 <= ns_qq h z /\ ns_qq h z <= c2`))) THEN
  REAL_ARITH_TAC);;

let NS_STAGE_FIELDS = prove
 (`!h qb Xa Xb (AB:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
    (pB:real^(3,1)finite_sum->real^1) (Fpot:num->real^(3,1)finite_sum->real^3)
    (Fdir:num->real^(3,1)finite_sum->real^3) (Fpr:num->real^(3,1)finite_sum->real^1)
    (Fvel:num->real^(3,1)finite_sum->real^3).
    &0 < h /\ h < &1 / &2 /\ &0 < qb /\ qb <= &1 /\ &0 < Xa /\
    (!j. smooth_map_on (ns_local_domain h qb) (Fpot j) /\
         smooth_map_on (ns_local_domain h qb) (Fdir j) /\
         smooth_map_on (ns_local_domain h qb) (Fpr j)) /\
    (!j z. z IN ns_local_domain h qb ==> Fvel j z = ns_curl (Fpot j) z + Fdir j z) /\
    (!j z. z IN ns_local_domain h qb
           ==> Fdir j z$3 = &0 /\ fstcart z$1 * Fdir j z$1 + fstcart z$2 * Fdir j z$2 = &0 /\
               ns_div (Fdir j) z = &0) /\
    (!j z. z IN ns_local_domain h qb /\ (ns_XX h z < Xa \/ Xb < ns_XX h z)
           ==> Fpot j z = AB z /\ Fdir j z = BB z /\ Fpr j z = pB z) /\
    (!j l. ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C b. !z. z IN ns_local_domain h qb
                 ==> norm(iterated_partial l (\z. Fpot (SUC j) z - Fpot j z) z) +
                     norm(iterated_partial l (\z. Fdir (SUC j) z - Fdir j z) z) +
                     norm(iterated_partial l (\z. Fpr (SUC j) z - Fpr j z) z)
                     <= C * ns_qlog h z pow b * ns_qq h z rpow (ns_pgain h (SUC j) - ns_ell h (LENGTH l))) /\
    (!j X1 X2. &0 < X1
               ==> ?K. !l. ALL (\i. 1 <= i /\ i <= 4) l
                           ==> ?C b. !z. z IN ns_local_domain h qb /\
                                         X1 <= ns_XX h z /\ ns_XX h z <= X2
                                         ==> norm(iterated_partial l (Fvel j) z)
                                             <= C * ns_qlog h z pow b * ns_qq h z rpow (--(K (LENGTH l)))) /\
    (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qb /\ ALL (\i. 1 <= i /\ i <= 4) l
                    ==> ?M. !z. z IN ns_local_domain h qb /\ fstcart z IN K0 /\
                                c1 <= ns_qq h z /\ ns_qq h z <= c2
                                ==> norm(iterated_partial l (Fpot j) z) <= M /\
                                    norm(iterated_partial l (Fdir j) z) <= M /\
                                    norm(iterated_partial l (Fpr j) z) <= M) /\
    (?Kr. !J l. ALL (\i. 1 <= i /\ i <= 4) l
                ==> ?C b. !N. ?C'. !z. z IN ns_local_domain h qb
                      ==> norm(iterated_partial l (\z. ns_residual (&1) (Fvel J) (Fpr J) z) z)
                          <= C * ns_qlog h z pow b * ns_qq h z rpow (ns_pres h J - Kr (LENGTH l)) +
                             C' * ns_qq h z pow N)
    ==> ns_stage_estimates h qb (ns_dseq Fpot) (ns_dseq Fdir) (ns_dseq Fpr) /\
        ns_stage_structure h qb (Xa / &2) (Xb + &1) (ns_dseq Fpot) (ns_dseq Fdir) (ns_dseq Fpr) /\
        (!z. z IN ns_local_domain h qb /\ (ns_XX h z <= Xa / &2 \/ Xb + &1 <= ns_XX h z)
             ==> ns_dseq Fpot 0 z = AB z /\ ns_dseq Fdir 0 z = BB z /\ ns_dseq Fpr 0 z = pB z) /\
        (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qb /\ ALL (\i. 1 <= i /\ i <= 4) l
                        ==> ?M. !z. z IN ns_local_domain h qb /\ fstcart z IN K0 /\
                                    c1 <= ns_qq h z /\ ns_qq h z <= c2
                                    ==> norm(iterated_partial l (ns_dseq Fpot j) z) <= M /\
                                        norm(iterated_partial l (ns_dseq Fdir j) z) <= M /\
                                        norm(iterated_partial l (ns_dseq Fpr j) z) <= M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2 (LABEL_TAC "vel")
    (CONJUNCTS_THEN2 (LABEL_TAC "az") (CONJUNCTS_THEN2 (LABEL_TAC "sp")
    (CONJUNCTS_THEN2 (LABEL_TAC "inc") (CONJUNCTS_THEN2 (LABEL_TAC "win")
    (CONJUNCTS_THEN2 (LABEL_TAC "one") (LABEL_TAC "res"))))))))))))) THEN
  SUBGOAL_THEN `open (ns_local_domain h qb)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `qb:real`; `Xa:real`; `Xb:real`; `AB:real^(3,1)finite_sum->real^3`;
                 `BB:real^(3,1)finite_sum->real^3`; `pB:real^(3,1)finite_sum->real^1`;
                 `Fpot:num->real^(3,1)finite_sum->real^3`; `Fdir:num->real^(3,1)finite_sum->real^3`;
                 `Fpr:num->real^(3,1)finite_sum->real^1`] NS_SF_STRUCT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC NS_SF_ONESIDED3 THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[ns_stage_estimates] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_DSEQ_SMOOTH THEN ASM_MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`ns_pgain h`; `ns_ell h`] THEN ASM_SIMP_TAC[NS_PGAIN_PROPS] THEN
    MATCH_MP_TAC NS_SF_INCR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SF_U0 THEN EXISTS_TAC `Fvel:num->real^(3,1)finite_sum->real^3` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_SF_RESID THEN EXISTS_TAC `Fvel:num->real^(3,1)finite_sum->real^3` THEN
    ASM_REWRITE_TAC[]]);;

print_string "NS_BP_SEC69_FA1_LOADED\n";;

(* ========================================================================= *)
(* Fragment fA2 (assembly): the run of correction states (Props 9.5 and 9.6, *)
(* by recursion on cycles) and Proposition 9.9 in the form used by           *)
(* Lemma 5.4 and Theorem 3.1: the stage fields of the run satisfy the        *)
(* hypotheses of Lemma 5.4 (stage estimates) and the structure needed for    *)
(* Theorem 3.1.                                                              *)
(* ========================================================================= *)

new_type_abbrev("ns69st",
 `:(int->bool)#(num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)#
   (num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)#
   (real^(3,2)finite_sum->real^1)#(real^(3,2)finite_sum->real^1)#(real^(3,2)finite_sum->real^1)`);;

let NS69_FIXED_BASICS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `ns69_Xan c` THEN ASM_REWRITE_TAC[]);;

(* The run of correction states (Props 9.5 and 9.6) is NS_PROP_9_5_RUN of    *)
(* ns_pf_cycle_run.ml.                                                       *)

let NS69_QBIG_BOUNDS = prove
 (`!g:ns69geo. &0 < ns69_qbig g /\ ns69_qbig g <= &1`,
  GEN_TAC THEN REWRITE_TAC[ns69_qbig; ns_bQ] THEN
  MP_TAC(SPECL [`ns69g_n0 g`; `&2`] REAL_POW_LE_1) THEN
  MP_TAC(SPECL [`&2`; `ns69g_n0 g`] REAL_POW_LT) THEN REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; ARITH] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> x / &2 <= &1`) THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]]);;

let NS_PROP_9_9 = prove
 (`!c:ns69ctx. ns69_fixed c
    ==> ?qbig Xin Xext (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3)
         (P:num->real^(3,1)finite_sum->real^1).
          &0 < Xin /\ Xin < ns69_Xa c /\ ns69_Xb c < Xext /\
          ns_stage_estimates (ns69_h c) qbig A B P /\
          ns_stage_structure (ns69_h c) qbig Xin Xext A B P /\
          (!z. z IN ns_local_domain (ns69_h c) qbig /\
               (ns_XX (ns69_h c) z <= Xin \/ Xext <= ns_XX (ns69_h c) z)
               ==> A 0 z = ns69_AB c z /\ B 0 z = ns69_BB c z /\ P 0 z = ns69_pB c z) /\
          (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qbig /\
                          ALL (\i. 1 <= i /\ i <= 4) l
                ==> ?M. !z. z IN ns_local_domain (ns69_h c) qbig /\ fstcart z IN K0 /\
                            c1 <= ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z <= c2
                            ==> norm(iterated_partial l (A j) z) <= M /\
                                norm(iterated_partial l (B j) z) <= M /\
                                norm(iterated_partial l (P j) z) <= M)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS69_FIXED_BASICS) THEN
  MP_TAC(SPEC `c:ns69ctx` NS_PROP_9_5_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:ns69geo` (X_CHOOSE_THEN `us:real`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN REWRITE_TAC[LE_REFL] THEN
  ABBREV_TAC `g = ns69g_with_n0 g0 N` THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `Hs:num->int->bool`
   (X_CHOOSE_THEN `wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
   (X_CHOOSE_THEN `wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`
   (X_CHOOSE_THEN `Psi:num->real^(3,2)finite_sum->real^1`
   (X_CHOOSE_THEN `vth:num->real^(3,2)finite_sum->real^1`
   (X_CHOOSE_THEN `pm:num->real^(3,2)finite_sum->real^1` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `!j. smooth_map_on (ns69_dom c g)
          (ns_st_ppot c g us ((Hs:num->int->bool) j)
             ((wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) j)
             ((Psi:num->real^(3,2)finite_sum->real^1) j)) /\
        smooth_map_on (ns69_dom c g) (ns_st_dir c ((vth:num->real^(3,2)finite_sum->real^1) j)) /\
        smooth_map_on (ns69_dom c g)
          (ns_st_ppr c g us (Hs j) ((wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) j)
             ((pm:num->real^(3,2)finite_sum->real^1) j)) /\
        (!z. z IN ns69_dom c g
             ==> ns_st_pvel c g us (Hs j) (wpot j) (Psi j) (vth j) z =
                 ns_curl (ns_st_ppot c g us (Hs j) (wpot j) (Psi j)) z + ns_st_dir c (vth j) z) /\
        (!z. z IN ns69_dom c g
             ==> ns_st_dir c (vth j) z$3 = &0 /\
                 fstcart z$1 * ns_st_dir c (vth j) z$1 + fstcart z$2 * ns_st_dir c (vth j) z$2 = &0 /\
                 ns_div (ns_st_dir c (vth j)) z = &0) /\
        (!z. z IN ns69_dom c g /\
             (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
             ==> ns_st_ppot c g us (Hs j) (wpot j) (Psi j) z = ns69_AB c z /\
                 ns_st_dir c (vth j) z = ns69_BB c z /\
                 ns_st_ppr c g us (Hs j) (wpr j) (pm j) z = ns69_pB c z)`
  (LABEL_TAC "l97") THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_LEMMA_9_7 THEN MAP_EVERY EXISTS_TAC
     [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                 `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `Hs:num->int->bool`;
                 `wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:num->real^(3,2)finite_sum->real^1`; `vth:num->real^(3,2)finite_sum->real^1`;
                 `pm:num->real^(3,2)finite_sum->real^1`] NS_LEMMA_9_8) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ns69_h c`; `ns69_qbig g`; `ns69_Xa c`; `ns69_Xb c`; `ns69_AB c`; `ns69_BB c`; `ns69_pB c`;
    `\j. ns_st_ppot c g us ((Hs:num->int->bool) j)
           ((wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) j)
           ((Psi:num->real^(3,2)finite_sum->real^1) j)`;
    `\j. ns_st_dir c ((vth:num->real^(3,2)finite_sum->real^1) j)`;
    `\j. ns_st_ppr c g us ((Hs:num->int->bool) j)
           ((wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) j)
           ((pm:num->real^(3,2)finite_sum->real^1) j)`;
    `\j. ns_st_pvel c g us ((Hs:num->int->bool) j)
           ((wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) j)
           ((Psi:num->real^(3,2)finite_sum->real^1) j) ((vth:num->real^(3,2)finite_sum->real^1) j)`]
   NS_STAGE_FIELDS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "l97" (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns69_dom]) THEN
    ASM_REWRITE_TAC[NS69_QBIG_BOUNDS] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(EXISTS_TAC `Kr:num->real` THEN FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `ns69_h c < &1 / &100` THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ns69_qbig g`; `ns69_Xa c / &2`; `ns69_Xb c + &1`;
    `ns_dseq (\j. ns_st_ppot c g us ((Hs:num->int->bool) j)
           ((wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) j)
           ((Psi:num->real^(3,2)finite_sum->real^1) j))`;
    `ns_dseq (\j. ns_st_dir c ((vth:num->real^(3,2)finite_sum->real^1) j))`;
    `ns_dseq (\j. ns_st_ppr c g us ((Hs:num->int->bool) j)
           ((wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) j)
           ((pm:num->real^(3,2)finite_sum->real^1) j))`] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < ns69_Xa c` THEN REAL_ARITH_TAC);;

print_string "NS_BP_SEC69_FA2_LOADED\n";;

(* ========================================================================= *)
(* Fragment fA3 (assembly): Theorem 3.1 from Proposition 9.9 and the         *)
(* summation Lemma 5.4: NS_SEC69_FIXED_SPLIT (the definitional split of      *)
(* ns69_fixed), NS_SEC69_FIXED_EXISTS (the fixed data from Theorems 4.6W     *)
(* and 5.5) and the headline NS_SEC69_THEOREM_3_1, with the clauses (ii),    *)
(* (iii) exterior, (iv) as separate lemmas, and the exterior heat formula of *)
(* the leading velocity (NS_LEAD_EXT_VELOCITY, proved here).                 *)
(* ========================================================================= *)

let NS_SEC69_FIXED_SPLIT = prove
 (`!c:ns69ctx. ns69_fixed c <=>
    ns69_prof_ok c /\
    ns_base_field (ns69_h c) (ns69_lam c) (ns69_Xa c) (ns69_Xb c) (ns69_Xan c)
      (ns69_Xv c) (ns69_cinf c) (ns69_cpatch c) (ns69_p1 c) (ns69_p2 c) (ns69_m1 c)
      (ns69_m2 c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (ns69_Xplus c) (ns69_j0 c)
      (ns69_AB c) (ns69_BB c) (ns69_pB c) (ns69_Tth c) (ns69_Tz c) (ns69_EB c)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns69_prof_ok] THEN CONV_TAC TAUT);;

let NS_SEC69_FIXED_EXISTS = prove
 (`NS_THEOREM_4_6W_STATEMENT /\ NS_PROPOSITION_5_5_STATEMENT ==>
    ?c:ns69ctx. ns69_fixed c`,
  REWRITE_TAC[NS_THEOREM_4_6W_STATEMENT; NS_PROPOSITION_5_5_STATEMENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:ns69ctx`) ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ns69_h c`; `ns69_lam c`; `ns69_Xa c`; `ns69_Xb c`; `ns69_Xan c`; `ns69_Xv c`; `ns69_cinf c`;
    `ns69_cpatch c`; `ns69_p1 c`; `ns69_p2 c`; `ns69_m1 c`; `ns69_m2 c`; `ns69_Fp c`; `ns69_U c`;
    `ns69_Pi c`]) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ns69_prof_ok c` THEN REWRITE_TAC[ns69_prof_ok] THEN STRIP_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xplus:real` (X_CHOOSE_THEN `j0:real`
   (X_CHOOSE_THEN `AB:real^(3,1)finite_sum->real^3` (X_CHOOSE_THEN `BB:real^(3,1)finite_sum->real^3`
   (X_CHOOSE_THEN `pB:real^(3,1)finite_sum->real^1` (X_CHOOSE_THEN `Tth:real^(3,1)finite_sum->real^1`
   (X_CHOOSE_THEN `Tz:real^(3,1)finite_sum->real^1` (X_CHOOSE_TAC `EB:real^(3,1)finite_sum->real^3`)))))))) THEN
  EXISTS_TAC
   `(ns69_h c,ns69_lam c,ns69_Xa c,ns69_Xb c,ns69_Xan c,ns69_Xv c,ns69_cinf c,ns69_cpatch c,
     ns69_p1 c,ns69_p2 c,ns69_m1 c,ns69_m2 c,ns69_Fp c,ns69_U c,ns69_Pi c,ns69_aa c,ns69_ab c,
     Xplus,j0,AB,BB,pB,Tth,Tz,EB):ns69ctx` THEN
  REWRITE_TAC[NS_SEC69_FIXED_SPLIT] THEN REWRITE_TAC ns69ctx_accessors THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ns69_prof_ok c` THEN
  REWRITE_TAC[ns69_prof_ok] THEN REWRITE_TAC ns69ctx_accessors);;
let NS_HEXT_DERIVS = prove
 (`!h cinf. &0 < h /\ h < &1 / &2
    ==> ?Hd:num->real->real.
          Hd 0 = (\s. &2 rpow (&1 / &2 + h) * cinf * ns_heat_H h (&4 * s)) /\
          (!n x. &0 <= x
                 ==> (Hd n has_real_derivative Hd (SUC n) x) (atreal x within {s | &0 <= s})) /\
          (!n. ?M. !x. &0 <= x ==> abs(Hd n x) <= M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_HEAT_H_DERIVATIVES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H0:num->real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n s. (&2 rpow (&1 / &2 + h) * cinf * &4 pow n) * (H0:num->real->real) n (&4 * s)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; real_pow; REAL_MUL_RID] THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `x:real`] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `((\s. (H0:num->real->real) n (&4 * s)) has_real_derivative H0 (SUC n) (&4 * x) * &4)
      (atreal x within {s | &0 <= s})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\s:real. &4 * s`; `(H0:num->real->real) n`; `&4`; `(H0:num->real->real) (SUC n) (&4 * x)`;
                     `x:real`; `{s:real | &0 <= s}`] REAL_DIFF_CHAIN_WITHIN) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\s:real. s`; `&1`; `&4`; `x:real`; `{s:real | &0 <= s}`]
          HAS_REAL_DERIVATIVE_LMUL_WITHIN) THEN
        REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_RID];
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN EXISTS_TAC `{s:real | &0 <= s}` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&2 rpow (&1 / &2 + h) * cinf * &4 pow n` o
                  MATCH_MP HAS_REAL_DERIVATIVE_LMUL_WITHIN) THEN
    REWRITE_TAC[real_pow] THEN
    MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net ==> (f has_real_derivative b) net`) THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `n:num` THEN
    EXISTS_TAC `abs(&2 rpow (&1 / &2 + h) * cinf * &4 pow n) *
                (product {k | k < n} (\k. h + &k) * product {k | k < n} (\k. &1 + h + &k))` THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS; GSYM REAL_ABS_MUL] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;
let NS69_FIXED_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
   ==> ns_leading_profiles (ns69_h c) (ns69_lam c) (ns69_Xa c) (ns69_Xb c) (ns69_Xan c)
         (ns69_Xv c) (ns69_cinf c) (ns69_cpatch c) (ns69_p1 c) (ns69_p2 c) (ns69_m1 c)
         (ns69_m2 c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) /\
       &0 < ns69_cinf c /\
       (!X eta. &0 <= X /\ abs eta < &1 ==> &0 < ns_pv (ns69_Fp c) X eta) /\
       ns69_Xplus c < ns69_Xb c /\
       (!z. drop(sndcart z) < &1 /\
            (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
            ==> ns69_Tth c z = vec 0 /\ ns69_Tz c z = vec 0) /\
       (!z. drop(sndcart z) < &1 /\ &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
            ==> ns_residual (&1) (\z. ns_curl (ns69_AB c) z + ns69_BB c z) (ns69_pB c) z =
                ns_stress_div (ns69_Tth c) (ns69_Tz c) z + ns69_EB c z) /\
       (!z. drop(sndcart z) < &1 /\ ns69_Xb c <= ns_XX (ns69_h c) z ==> ns69_EB c z = vec 0) /\
       (!z. drop(sndcart z) < &1 /\ ns69_Xplus c <= ns_XX (ns69_h c) z
            ==> ns_curl (ns69_AB c) z + ns69_BB c z = ns_lead_velocity (ns69_h c) (ns69_Fp c) (ns69_U c) z /\
                ns69_pB c z = ns_lead_pressure (ns69_h c) (ns69_Pi c) z) /\
       (!Xlo Xhi l. &0 < Xlo /\ Xlo < ns69_Xa c /\ ns69_Xb c < Xhi /\ ALL (\i. 1 <= i /\ i <= 3) l
        ==> ?C q1. &0 < q1 /\
              !w. &0 < w$1 /\ w$1 <= q1 /\ Xlo <= w$2 /\ w$2 <= Xhi /\ abs(w$3) < &1
                  ==> abs(drop(iterated_partial l
                         (\w. lift(w$1 rpow (&1 / &2 + ns69_h c) *
                                   (ns_curl (ns69_AB c) (ns_sim_point (ns69_h c) w) +
                                    ns69_BB c (ns_sim_point (ns69_h c) w))$2 -
                                   ns_profE (ns69_Fp c) (w$2) (w$3))) w))
                      <= C * w$1 rpow (&2 * ns69_h c - &(ns_qcount l)))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ns69_fixed]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[ns69_fixed]) THEN
  REWRITE_TAC[ns_base_field] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ns_leading_profiles (ns69_h c) (ns69_lam c) (ns69_Xa c) (ns69_Xb c) (ns69_Xan c)
         (ns69_Xv c) (ns69_cinf c) (ns69_cpatch c) (ns69_p1 c) (ns69_p2 c) (ns69_m1 c)
         (ns69_m2 c) (ns69_Fp c) (ns69_U c) (ns69_Pi c)` THEN
    REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ns_leading_profiles (ns69_h c) (ns69_lam c) (ns69_Xa c) (ns69_Xb c) (ns69_Xan c)
         (ns69_Xv c) (ns69_cinf c) (ns69_cpatch c) (ns69_p1 c) (ns69_p2 c) (ns69_m1 c)
         (ns69_m2 c) (ns69_Fp c) (ns69_U c) (ns69_Pi c)` THEN
    REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let NS_CUTSUM_REDUCE = prove
 (`!h qb Xin Xext (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) z.
     (!j z. 1 <= j /\ z IN ns_local_domain h qb /\ (ns_XX h z <= Xin \/ Xext <= ns_XX h z)
            ==> X j z = vec 0) /\
     z IN ns_local_domain h qb /\ (ns_XX h z <= Xin \/ Xext <= ns_XX h z)
     ==> ns_cutsum h chi a X z = X 0 z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[ns_cutsum; VECTOR_ARITH `x + y:real^N = x <=> y = vec 0`] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(X:num->real^(3,1)finite_sum->real^N) j z = vec 0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[VECTOR_MUL_RZERO]]);;

let NS_XX_CONTINUOUS_LOCAL = prove
 (`!h qstar. &0 < h /\ h < &1 / &2
     ==> (\z. lift(ns_XX h z)) continuous_on ns_local_domain h qstar`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[ns_XX] THEN
    MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                   `\z:real^(3,1)finite_sum. lift(ns_rr2 z)`;
                   `\z:real^(3,1)finite_sum. lift(&2 * ns_qq h z)`] SMOOTH_MAP_ON_LIFT_DIV) THEN
    REWRITE_TAC[LIFT_DROP; NS_TIME_LT_OPEN; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
      REWRITE_TAC[SUBSET_UNIV; NS_FL_RR2_SMOOTH];
      MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `&2`;
                     `\z:real^(3,1)finite_sum. lift(ns_qq h z)`] SMOOTH_MAP_ON_LIFT_CMUL) THEN
      ASM_SIMP_TAC[NS_TIME_LT_OPEN; NS_QQ_SMOOTH; LIFT_DROP];
      X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_FL_QQ_BOUNDS) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[SUBSET; ns_local_domain; IN_ELIM_THM] THEN SIMP_TAC[]]);;

let NS_OPEN_INNER_REGION = prove
 (`!h qstar Xin. &0 < h /\ h < &1 / &2
     ==> open {z:real^(3,1)finite_sum | z IN ns_local_domain h qstar /\ ns_XX h z < Xin}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_local_domain h qstar`; `\z:real^(3,1)finite_sum. lift(ns_XX h z)`;
                 `Xin:real`] NS_LOC_OPEN_LT) THEN
  ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; LIFT_DROP; NS_XX_CONTINUOUS_LOCAL]);;

let NS_STRESS_DIV_ZERO_LOCAL = prove
 (`!(Tth:real^(3,1)finite_sum->real^1) Tz s z.
     open s /\ z IN s /\ (!y. y IN s ==> Tth y = vec 0 /\ Tz y = vec 0)
     ==> ns_stress_div Tth Tz z = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (Tth:real^(3,1)finite_sum->real^1) z = vec 0 /\
                    partial_derivative i (Tz:real^(3,1)finite_sum->real^1) z = vec 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`i:num`; `Tth:real^(3,1)finite_sum->real^1`;
                     `\y:real^(3,1)finite_sum. vec 0:real^1`; `s:real^(3,1)finite_sum->bool`;
                     `z:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_LOCAL_OPEN);
      MP_TAC(ISPECL [`i:num`; `Tz:real^(3,1)finite_sum->real^1`;
                     `\y:real^(3,1)finite_sum. vec 0:real^1`; `s:real^(3,1)finite_sum->bool`;
                     `z:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_LOCAL_OPEN)] THEN
    ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Tth:real^(3,1)finite_sum->real^1) z = vec 0 /\ (Tz:real^(3,1)finite_sum->real^1) z = vec 0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_stress_div; ns_radial_d; DROP_VEC] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; real_div; REAL_MUL_LZERO; REAL_NEG_0;
              VECTOR_MUL_LZERO; VECTOR_SUB_RZERO]);;
let NS_EXT_ALG = prove
 (`!h q r. &0 < q /\ &0 < r
     ==> q rpow (--(&1 + h)) *
         ((r pow 2 / (&2 * q)) rpow (--(&1 / &2 + h)) / sqrt(&2 * (r pow 2 / (&2 * q)))) =
         &2 rpow (&1 / &2 + h) * r rpow (--(&1 + &2 * h)) / r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r pow 2 / (&2 * q)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * (r pow 2 / (&2 * q))` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(SPECL [lhand w; rand w] LOG_INJ)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; RPOW_POS_LT; SQRT_POS_LT; REAL_ARITH `&0 < &2`];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[LOG_MUL; LOG_DIV; LOG_RPOW; LOG_SQRT; RPOW_POS_LT; SQRT_POS_LT; REAL_LT_DIV;
               REAL_LT_MUL; REAL_POW_LT; REAL_ARITH `&0 < &2`; LOG_POW] THEN
  REAL_ARITH_TAC);;
let NS_LP_EXT_FACTS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1).
    ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
    ==> &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xb /\ Xv < Xb /\ &0 < cinf /\
        (!X eta. Xv <= X /\ abs eta < &1 ==> ns_pv U X eta = &0 /\ ns_profV0 h U X eta = &0) /\
        (!X eta. Xb <= X /\ abs eta < &1
                 ==> ns_profE Fp X eta = cinf * X rpow --(&1 / &2 + h) * ns_heat_H h (&2 * ns_dd eta / X))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;
let NS_LEAD_EXT_VELOCITY = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) (z:real^(3,1)finite_sum).
    ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
    drop(sndcart z) < &1 /\ Xb <= ns_XX h z
    ==> ns_lead_velocity h Fp U z =
        ns_swirl (ns_heat_swirl h (\s. &2 rpow (&1 / &2 + h) * cinf * ns_heat_H h (&4 * s))
                   (sqrt(ns_rr2 z)) (&1 - drop(sndcart z))) (fstcart z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_LP_EXT_FACTS) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < ns_qq h z /\
                ns_qq h z - fstcart(z:real^(3,1)finite_sum)$3 pow 2 * ns_qq h z rpow (&2 * h) =
                &1 - drop(sndcart z) /\
                fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1) < &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_qq] THEN
    MP_TAC(ISPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`;
                   `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_Q_ROOT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`;
                   `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_Q_LOWER) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_rr2 z` ASSUME_TAC THENL
   [UNDISCH_TAC `Xb <= ns_XX h z` THEN REWRITE_TAC[ns_XX] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < a * b ==> a * b <= c ==> &0 < c`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_lead_velocity; ns_axisym_field; ns_lead_al; ns_lead_be; ns_lead_ga; ns_w_prof;
              ns_w_X; ns_w_eta; ns_w_q; ns_cyl_map; VECTOR_3; LIFT_DROP] THEN
  REWRITE_TAC[GSYM ns_qq; GSYM ns_rr2] THEN REWRITE_TAC[GSYM ns_XX; GSYM ns_pv] THEN
  ABBREV_TAC `X = ns_XX h z` THEN ABBREV_TAC `q = ns_qq h z` THEN
  ABBREV_TAC `eta = fstcart(z:real^(3,1)finite_sum)$3 * q rpow --(&1 / &2 - h)` THEN
  ABBREV_TAC `tau = &1 - drop(sndcart(z:real^(3,1)finite_sum))` THEN
  SUBGOAL_THEN `eta pow 2 = fstcart(z:real^(3,1)finite_sum)$3 pow 2 * q rpow (&2 * h - &1)` ASSUME_TAC THENL
   [EXPAND_TAC "eta" THEN REWRITE_TAC[REAL_POW_MUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_POW_2] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs eta < &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_ABS_1] THEN REWRITE_TAC[REAL_LT_SQUARE_ABS] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ABS_1] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[REAL_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (is_forall o concl) o
    check (fun th -> free_in `ns_profV0:real->(real^2->real^1)->real->real->real` (concl th))) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_profV0X h U X eta = &0` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_profV0 h U X eta = X * ns_profV0X h U X eta` MP_TAC THENL
     [REWRITE_TAC[ns_profV0; ns_profV0X; real_div; REAL_MUL_AC]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pv Fp X eta =
                cinf * X rpow --(&1 / &2 + h) * ns_heat_H h (&2 * ns_dd eta / X) / sqrt(&2 * X)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[ns_profE] THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * X)` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `r = sqrt(ns_rr2 z)` THEN
  SUBGOAL_THEN `&0 < r /\ r pow 2 = ns_rr2 z` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `X = r pow 2 / (&2 * q)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[ns_XX] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `q * q rpow (&2 * h - &1) = q rpow (&2 * h)` ASSUME_TAC THENL
   [SUBGOAL_THEN `q rpow (&2 * h) = q rpow &1 * q rpow (&2 * h - &1)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * ns_dd eta / X = &4 * (tau / r pow 2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_dd] THEN UNDISCH_TAC `q - fstcart(z:real^(3,1)finite_sum)$3 pow 2 * q rpow (&2 * h) = tau` THEN
    UNDISCH_TAC `q * q rpow (&2 * h - &1) = q rpow (&2 * h)` THEN
    SUBGOAL_THEN `&0 < r pow 2` MP_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `q rpow --(&1 + h) * ns_pv Fp X eta =
                ns_heat_swirl h (\s. &2 rpow (&1 / &2 + h) * cinf * ns_heat_H h (&4 * s)) r tau / r`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `q:real`; `r:real`] NS_EXT_ALG) THEN
    ASM_REWRITE_TAC[ns_heat_swirl] THEN
    SUBGOAL_THEN `~(sqrt(&2 * ns_rr2 z / (&2 * q)) = &0) /\ ~(r = &0)` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
                      MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
                      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
                      ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[ns_swirl; GSYM ns_rr2] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_T31_EXTERIOR = prove
 (`!(c:ns69ctx) qbig Xin Xext (A:num->real^(3,1)finite_sum->real^3)
    (B:num->real^(3,1)finite_sum->real^3) (P:num->real^(3,1)finite_sum->real^1)
    (chi:real->real) (a:num->real) Xe z.
    ns69_fixed c /\ ns69_Xb c <= Xe /\
    (!z. drop(sndcart z) < &1 /\ Xe <= ns_XX (ns69_h c) z ==> ns69_AB c z = vec 0) /\
    ns69_Xb c < Xext /\
    ns_stage_structure (ns69_h c) qbig Xin Xext A B P /\
    (!z. z IN ns_local_domain (ns69_h c) qbig /\
         (ns_XX (ns69_h c) z <= Xin \/ Xext <= ns_XX (ns69_h c) z)
         ==> A 0 z = ns69_AB c z /\ B 0 z = ns69_BB c z /\ P 0 z = ns69_pB c z) /\
    z IN ns_local_domain (ns69_h c) qbig /\ max Xext Xe + &1 <= ns_XX (ns69_h c) z
    ==> ns_residual (&1) (\z. ns_curl (ns_cutsum (ns69_h c) chi a A) z + ns_cutsum (ns69_h c) chi a B z)
                    (ns_cutsum (ns69_h c) chi a P) z = vec 0 /\
        ns_cutsum (ns69_h c) chi a A z = vec 0 /\
        ns_cutsum (ns69_h c) chi a B z =
        ns_swirl (ns_heat_swirl (ns69_h c)
                    (\s. &2 rpow (&1 / &2 + ns69_h c) * ns69_cinf c * ns_heat_H (ns69_h c) (&4 * s))
                    (sqrt(ns_rr2 z)) (&1 - drop(sndcart z))) (fstcart z) /\
        (\rho. ns_heat_swirl (ns69_h c)
                 (\s. &2 rpow (&1 / &2 + ns69_h c) * ns69_cinf c * ns_heat_H (ns69_h c) (&4 * s)) rho
                 (&1 - drop(sndcart z)) pow 2 / rho)
          real_integrable_on {rho | sqrt(ns_rr2 z) <= rho} /\
        ns_cutsum (ns69_h c) chi a P z =
        lift(--(real_integral {rho | sqrt(ns_rr2 z) <= rho}
                  (\rho. ns_heat_swirl (ns69_h c)
                           (\s. &2 rpow (&1 / &2 + ns69_h c) * ns69_cinf c * ns_heat_H (ns69_h c) (&4 * s))
                           rho (&1 - drop(sndcart z)) pow 2 / rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS69_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS69_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_stage_structure]) THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `O = {y:real^(3,1)finite_sum | y IN ns_local_domain (ns69_h c) qbig /\
                                            max Xext Xe < ns_XX (ns69_h c) y}` THEN
  SUBGOAL_THEN `open (O:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN MATCH_MP_TAC NS_FL_OPEN_EXT_REGION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN O` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN O
        ==> drop(sndcart y) < &1 /\ ns69_Xb c < ns_XX (ns69_h c) y /\ Xe <= ns_XX (ns69_h c) y /\
            y IN ns_local_domain (ns69_h c) qbig /\ Xext <= ns_XX (ns69_h c) y`
  (LABEL_TAC "inO") THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN O
        ==> ns_cutsum (ns69_h c) (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3) y = vec 0 /\
            ns_cutsum (ns69_h c) chi a (B:num->real^(3,1)finite_sum->real^3) y = ns69_BB c y /\
            ns_cutsum (ns69_h c) chi a (P:num->real^(3,1)finite_sum->real^1) y = ns69_pB c y /\
            ns69_AB c y = vec 0`
  (LABEL_TAC "eqO") THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "inO" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `y:real^(3,1)finite_sum` th) (ASSUME `(y:real^(3,1)finite_sum) IN O`))) THEN
    SUBGOAL_THEN `ns69_AB c y = vec 0` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns69_h c`; `qbig:real`; `Xin:real`; `Xext:real`; `chi:real->real`;
                     `a:num->real`; `A:num->real^(3,1)finite_sum->real^3`; `y:real^(3,1)finite_sum`]
                    NS_CUTSUM_REDUCE);
      MP_TAC(ISPECL [`ns69_h c`; `qbig:real`; `Xin:real`; `Xext:real`; `chi:real->real`;
                     `a:num->real`; `B:num->real^(3,1)finite_sum->real^3`; `y:real^(3,1)finite_sum`]
                    NS_CUTSUM_REDUCE);
      MP_TAC(ISPECL [`ns69_h c`; `qbig:real`; `Xin:real`; `Xext:real`; `chi:real->real`;
                     `a:num->real`; `P:num->real^(3,1)finite_sum->real^1`; `y:real^(3,1)finite_sum`]
                    NS_CUTSUM_REDUCE)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN O
        ==> ns_curl (ns_cutsum (ns69_h c) (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3)) y +
            ns_cutsum (ns69_h c) chi a (B:num->real^(3,1)finite_sum->real^3) y =
            ns_curl (ns69_AB c) y + ns69_BB c y`
  (LABEL_TAC "velO") THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_cutsum (ns69_h c) chi a (A:num->real^(3,1)finite_sum->real^3)`;
                   `O:real^(3,1)finite_sum->bool`; `y:real^(3,1)finite_sum`] NS_CURL_ZERO_LOCAL) THEN
    MP_TAC(ISPECL [`ns69_AB c`; `O:real^(3,1)finite_sum->bool`; `y:real^(3,1)finite_sum`]
                  NS_CURL_ZERO_LOCAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN ns_local_domain (ns69_h c) qbig` THEN SIMP_TAC[ns_local_domain; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`; `z:real^(3,1)finite_sum`] NS_FL_QQ_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `drop(sndcart(z:real^(3,1)finite_sum)) < &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ns_rr2] THEN
    UNDISCH_TAC `max Xext Xe + &1 <= ns_XX (ns69_h c) z` THEN REWRITE_TAC[ns_XX] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < a ==> a <= c ==> &0 < c`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "inO" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `z:real^(3,1)finite_sum` th) (ASSUME `(z:real^(3,1)finite_sum) IN O`))) THEN
  USE_THEN "eqO" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `z:real^(3,1)finite_sum` th) (ASSUME `(z:real^(3,1)finite_sum) IN O`))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns69_Xb c <= ns_XX (ns69_h c) z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_curl (ns69_AB c) z = vec 0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_CURL_ZERO_LOCAL THEN EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_curl (ns69_AB c) z + ns69_BB c z =
                ns_lead_velocity (ns69_h c) (ns69_Fp c) (ns69_U c) z /\
                ns69_pB c z = ns_lead_pressure (ns69_h c) (ns69_Pi c) z` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`&1`; `\z. ns_curl (ns_cutsum (ns69_h c) chi a (A:num->real^(3,1)finite_sum->real^3)) z +
                              ns_cutsum (ns69_h c) chi a B z`;
                   `ns_cutsum (ns69_h c) chi a (P:num->real^(3,1)finite_sum->real^1)`;
                   `\z. ns_curl (ns69_AB c) z + ns69_BB c z`; `ns69_pB c`;
                   `O:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`] NS_RESIDUAL_LOCAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    ASM_SIMP_TAC[VECTOR_ADD_RID] THEN
    MATCH_MP_TAC NS_STRESS_DIV_ZERO_LOCAL THEN EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "inO" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `y:real^(3,1)finite_sum` th) (ASSUME `(y:real^(3,1)finite_sum) IN O`))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_LEAD_EXT_VELOCITY THEN
    MAP_EVERY EXISTS_TAC [`ns69_lam c`; `ns69_Xa c`; `ns69_Xb c`; `ns69_Xan c`; `ns69_Xv c`;
                          `ns69_cpatch c`; `ns69_p1 c`; `ns69_p2 c`; `ns69_m1 c`; `ns69_m2 c`; `ns69_Pi c`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`ns69_h c`; `ns69_lam c`; `ns69_Xa c`; `ns69_Xb c`; `ns69_Xan c`; `ns69_Xv c`;
                   `ns69_cinf c`; `ns69_cpatch c`; `ns69_p1 c`; `ns69_p2 c`; `ns69_m1 c`; `ns69_m2 c`;
                   `ns69_Fp c`; `ns69_U c`; `ns69_Pi c`; `z:real^(3,1)finite_sum`] NS_LEAD_EXT_PRESSURE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    MP_TAC(ISPECL [`ns69_h c`; `ns69_lam c`; `ns69_Xa c`; `ns69_Xb c`; `ns69_Xan c`; `ns69_Xv c`;
                   `ns69_cinf c`; `ns69_cpatch c`; `ns69_p1 c`; `ns69_p2 c`; `ns69_m1 c`; `ns69_m2 c`;
                   `ns69_Fp c`; `ns69_U c`; `ns69_Pi c`; `z:real^(3,1)finite_sum`] NS_LEAD_EXT_PRESSURE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]]);;

let NS_T31_INNER = prove
 (`!(c:ns69ctx) qbig Xin Xext (A:num->real^(3,1)finite_sum->real^3)
    (B:num->real^(3,1)finite_sum->real^3) (P:num->real^(3,1)finite_sum->real^1)
    (chi:real->real) (a:num->real).
    ns69_fixed c /\ &0 < Xin /\ Xin < ns69_Xa c /\ &0 < qbig /\
    ns_stage_structure (ns69_h c) qbig Xin Xext A B P /\
    (!z. z IN ns_local_domain (ns69_h c) qbig /\
         (ns_XX (ns69_h c) z <= Xin \/ Xext <= ns_XX (ns69_h c) z)
         ==> A 0 z = ns69_AB c z /\ B 0 z = ns69_BB c z /\ P 0 z = ns69_pB c z)
    ==> ?C tau1.
          &0 < tau1 /\
          !tau. &0 < tau /\ tau < tau1
                ==> abs(tau rpow (&1 / &2 + ns69_h c) *
                        (ns_curl (ns_cutsum (ns69_h c) chi a A)
                           (pastecart (vector[sqrt(&2 * (Xin / &2) * tau); &0; &0]) (lift(&1 - tau))) +
                         ns_cutsum (ns69_h c) chi a B
                           (pastecart (vector[sqrt(&2 * (Xin / &2) * tau); &0; &0]) (lift(&1 - tau))))$2 -
                        ns_profE (ns69_Fp c) (Xin / &2) (&0))
                    <= C * tau rpow (&2 * ns69_h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS69_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS69_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns_stage_structure]) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Xin / &2`; `ns69_Xb c + &1`; `[]:num list`] o
    check (fun th -> can (find_term ((=) `ns_qcount`)) (concl th))) THEN
  ANTS_TAC THENL [REWRITE_TAC[ALL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[iterated_partial; LIFT_DROP; ns_qcount; FILTER; LENGTH; REAL_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `q1:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `min q1 qbig`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `tau:real` THEN STRIP_TAC THEN
  ABBREV_TAC `z = pastecart (vector[sqrt(&2 * (Xin / &2) * tau); &0; &0]) (lift(&1 - tau)):real^(3,1)finite_sum` THEN
  SUBGOAL_THEN `ns_qq (ns69_h c) z = tau` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[ns_qq; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP] THEN
    REWRITE_TAC[REAL_ARITH `&1 - (&1 - t) = t`] THEN MATCH_MP_TAC NS_Q_ZERO THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_XX (ns69_h c) z = Xin / &2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_XX; ns_rr2] THEN EXPAND_TAC "z" THEN
    REWRITE_TAC[FSTCART_PASTECART; VECTOR_3] THEN
    SUBGOAL_THEN `sqrt(&2 * (Xin / &2) * tau) pow 2 = &2 * (Xin / &2) * tau` SUBST1_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < tau` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `z IN ns_local_domain (ns69_h c) qbig` ASSUME_TAC THENL
   [REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "z" THEN REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `O = {y:real^(3,1)finite_sum | y IN ns_local_domain (ns69_h c) qbig /\
                                            ns_XX (ns69_h c) y < Xin}` THEN
  SUBGOAL_THEN `open (O:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN MATCH_MP_TAC NS_OPEN_INNER_REGION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN O` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN O
        ==> ns_cutsum (ns69_h c) (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3) y =
            ns69_AB c y /\
            ns_cutsum (ns69_h c) chi a (B:num->real^(3,1)finite_sum->real^3) y = ns69_BB c y`
  (LABEL_TAC "eqO") THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ns_XX (ns69_h c) y <= Xin \/ Xext <= ns_XX (ns69_h c) y` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns69_h c`; `qbig:real`; `Xin:real`; `Xext:real`; `chi:real->real`;
                     `a:num->real`; `A:num->real^(3,1)finite_sum->real^3`; `y:real^(3,1)finite_sum`]
                    NS_CUTSUM_REDUCE);
      MP_TAC(ISPECL [`ns69_h c`; `qbig:real`; `Xin:real`; `Xext:real`; `chi:real->real`;
                     `a:num->real`; `B:num->real^(3,1)finite_sum->real^3`; `y:real^(3,1)finite_sum`]
                    NS_CUTSUM_REDUCE)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_curl (ns_cutsum (ns69_h c) (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3)) z =
    ns_curl (ns69_AB c) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_CURL_LOCAL THEN EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "eqO" (fun th -> REWRITE_TAC[MP (SPEC `z:real^(3,1)finite_sum` th)
                                           (ASSUME `(z:real^(3,1)finite_sum) IN O`)]) THEN
  SUBGOAL_THEN `ns_sim_point (ns69_h c) (vector[tau; Xin / &2; &0]) = z` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[ns_sim_point; VECTOR_3] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_POW_ZERO; ARITH_EQ; REAL_SUB_RZERO; REAL_MUL_RID] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CONS_11] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[tau; Xin / &2; &0]:real^3`) THEN
  ASM_REWRITE_TAC[VECTOR_3; REAL_ABS_0] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[]]);;

let NS_T31_ONESIDED = prove
 (`!h qbig (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3)
    (P:num->real^(3,1)finite_sum->real^1) (chi:real->real) (a:num->real).
    &0 < h /\ h < &1 / &2 /\ &0 < qbig /\
    (!j. smooth_map_on (ns_local_domain h qbig) (A j) /\
         smooth_map_on (ns_local_domain h qbig) (B j) /\
         smooth_map_on (ns_local_domain h qbig) (P j)) /\
    (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qbig /\ ALL (\i. 1 <= i /\ i <= 4) l
                    ==> ?M. !z. z IN ns_local_domain h qbig /\ fstcart z IN K0 /\
                                c1 <= ns_qq h z /\ ns_qq h z <= c2
                                ==> norm(iterated_partial l (A j) z) <= M /\
                                    norm(iterated_partial l (B j) z) <= M /\
                                    norm(iterated_partial l (P j) z) <= M) /\
    smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
    &0 < a 1 /\ (!j. &2 * a j <= a (SUC j))
    ==> !K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qbig /\ ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?M. !z. z IN ns_local_domain h qbig /\ fstcart z IN K0 /\
                       c1 <= ns_qq h z /\ ns_qq h z <= c2
                       ==> norm(iterated_partial l (ns_cutsum h chi a A) z) <= M /\
                           norm(iterated_partial l (ns_cutsum h chi a B) z) <= M /\
                           norm(iterated_partial l (ns_cutsum h chi a P) z) <= M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "one") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qbig /\ ALL (\i. 1 <= i /\ i <= 4) l
                 ==> ?M. !z. z IN ns_local_domain h qbig /\ fstcart z IN K0 /\
                             c1 <= ns_qq h z /\ ns_qq h z <= c2
                             ==> norm(iterated_partial l (ns_cutsum h (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3)) z) <= M`
  (LABEL_TAC "p1") THENL
   [MATCH_MP_TAC NS_CUTSUM_ONESIDED THEN ASM_REWRITE_TAC[] THEN
    TRY(CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    (MAP_EVERY X_GEN_TAC [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN
      STRIP_TAC THEN
      USE_THEN "one" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qbig /\ ALL (\i. 1 <= i /\ i <= 4) l
                 ==> ?M. !z. z IN ns_local_domain h qbig /\ fstcart z IN K0 /\
                             c1 <= ns_qq h z /\ ns_qq h z <= c2
                             ==> norm(iterated_partial l (ns_cutsum h (chi:real->real) (a:num->real) (B:num->real^(3,1)finite_sum->real^3)) z) <= M`
  (LABEL_TAC "p2") THENL
   [MATCH_MP_TAC NS_CUTSUM_ONESIDED THEN ASM_REWRITE_TAC[] THEN
    TRY(CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    (MAP_EVERY X_GEN_TAC [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN
      STRIP_TAC THEN
      USE_THEN "one" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qbig /\ ALL (\i. 1 <= i /\ i <= 4) l
                 ==> ?M. !z. z IN ns_local_domain h qbig /\ fstcart z IN K0 /\
                             c1 <= ns_qq h z /\ ns_qq h z <= c2
                             ==> norm(iterated_partial l (ns_cutsum h (chi:real->real) (a:num->real) (P:num->real^(3,1)finite_sum->real^1)) z) <= M`
  (LABEL_TAC "p3") THENL
   [MATCH_MP_TAC NS_CUTSUM_ONESIDED THEN ASM_REWRITE_TAC[] THEN
    TRY(CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    (MAP_EVERY X_GEN_TAC [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN
      STRIP_TAC THEN
      USE_THEN "one" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN
  STRIP_TAC THEN
  USE_THEN "p1" (MP_TAC o SPECL [`K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M1:real`)] THEN
  USE_THEN "p2" (MP_TAC o SPECL [`K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M2:real`)] THEN
  USE_THEN "p3" (MP_TAC o SPECL [`K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `M3:real`)] THEN
  EXISTS_TAC `abs M1 + abs M2 + abs M3:real` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `z IN ns_local_domain h qbig /\ fstcart z IN K0 /\ c1 <= ns_qq h z /\ ns_qq h z <= c2`))) THEN
  REAL_ARITH_TAC);;


let NS_STAGE_ESTIMATES_BASIC = prove
 (`!h qbig (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3)
    (P:num->real^(3,1)finite_sum->real^1).
    ns_stage_estimates h qbig A B P
    ==> &0 < qbig /\ qbig <= &1 /\
        (!j. smooth_map_on (ns_local_domain h qbig) (A j) /\
             smooth_map_on (ns_local_domain h qbig) (B j) /\
             smooth_map_on (ns_local_domain h qbig) (P j))`,
  REWRITE_TAC[ns_stage_estimates] THEN MESON_TAC[]);;

let NS_SEC69_THEOREM_3_1 = prove
 (`(?c:ns69ctx. ns69_fixed c /\ ns_base_ext_gauge c) ==> NS_THEOREM_3_1_STATEMENT`,
  DISCH_THEN(X_CHOOSE_THEN `cx:ns69ctx` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS69_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69_cinf cx /\
                (!X eta. &0 <= X /\ abs eta < &1 ==> &0 < ns_pv (ns69_Fp cx) X eta)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NS69_FIXED_FACTS) THEN SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_base_ext_gauge cx` THEN REWRITE_TAC[ns_base_ext_gauge] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xe:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `cx:ns69ctx` NS_PROP_9_9) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `qbig:real` (X_CHOOSE_THEN `Xin:real` (X_CHOOSE_THEN `Xext:real`
    (X_CHOOSE_THEN `A:num->real^(3,1)finite_sum->real^3`
    (X_CHOOSE_THEN `B:num->real^(3,1)finite_sum->real^3`
    (X_CHOOSE_THEN `P:num->real^(3,1)finite_sum->real^1` STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_STAGE_ESTIMATES_BASIC) THEN
  MP_TAC(ISPECL [`ns69_h cx`; `qbig:real`; `Xin:real`; `Xext:real`;
                 `A:num->real^(3,1)finite_sum->real^3`; `B:num->real^(3,1)finite_sum->real^3`;
                 `P:num->real^(3,1)finite_sum->real^1`] NS_LEMMA_5_4_NS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:real->real` (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`ns69_h cx`; `ns69_cinf cx`] NS_HEXT_DERIVS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hd:num->real->real` STRIP_ASSUME_TAC) THEN
  (* clause (ii) *)
  MP_TAC(ISPECL [`ns69_h cx`; `qbig:real`; `A:num->real^(3,1)finite_sum->real^3`;
                 `B:num->real^(3,1)finite_sum->real^3`; `P:num->real^(3,1)finite_sum->real^1`;
                 `chi:real->real`; `a:num->real`] NS_T31_ONESIDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  (* clause (iv) *)
  MP_TAC(ISPECL [`cx:ns69ctx`; `qbig:real`; `Xin:real`; `Xext:real`;
                 `A:num->real^(3,1)finite_sum->real^3`; `B:num->real^(3,1)finite_sum->real^3`;
                 `P:num->real^(3,1)finite_sum->real^1`; `chi:real->real`; `a:num->real`] NS_T31_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* clause (iii), exterior *)
  SUBGOAL_THEN
   `!z. z IN ns_local_domain (ns69_h cx) qbig /\ max Xext Xe + &1 <= ns_XX (ns69_h cx) z
        ==> ns_residual (&1)
              (\z. ns_curl (ns_cutsum (ns69_h cx) chi a (A:num->real^(3,1)finite_sum->real^3)) z +
                   ns_cutsum (ns69_h cx) chi a (B:num->real^(3,1)finite_sum->real^3) z)
              (ns_cutsum (ns69_h cx) chi a (P:num->real^(3,1)finite_sum->real^1)) z = vec 0 /\
            ns_cutsum (ns69_h cx) chi a A z = vec 0 /\
            ns_cutsum (ns69_h cx) chi a B z =
            ns_swirl (ns_heat_swirl (ns69_h cx) (Hd 0) (sqrt(ns_rr2 z)) (&1 - drop(sndcart z)))
                     (fstcart z) /\
            (\rho. ns_heat_swirl (ns69_h cx) (Hd 0) rho (&1 - drop(sndcart z)) pow 2 / rho)
              real_integrable_on {rho | sqrt(ns_rr2 z) <= rho} /\
            ns_cutsum (ns69_h cx) chi a P z =
            lift(--(real_integral {rho | sqrt(ns_rr2 z) <= rho}
                      (\rho. ns_heat_swirl (ns69_h cx) (Hd 0) rho (&1 - drop(sndcart z)) pow 2 / rho)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T31_EXTERIOR THEN
    MAP_EVERY EXISTS_TAC [`qbig:real`; `Xin:real`; `Xext:real`; `Xe:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the positivity of e0 *)
  SUBGOAL_THEN `&0 < ns_profE (ns69_Fp cx) (Xin / &2) (&0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profE] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_ABS_0] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NS_THEOREM_3_1_STATEMENT] THEN
  MAP_EVERY EXISTS_TAC
   [`ns69_h cx`; `qbig:real`; `ns69_Xa cx`; `max Xext Xe + &1`; `Xin / &2`;
    `ns_profE (ns69_Fp cx) (Xin / &2) (&0)`; `Hd:num->real->real`;
    `ns_cutsum (ns69_h cx) chi a (A:num->real^(3,1)finite_sum->real^3)`;
    `ns_cutsum (ns69_h cx) chi a (B:num->real^(3,1)finite_sum->real^3)`;
    `ns_cutsum (ns69_h cx) chi a (P:num->real^(3,1)finite_sum->real^1)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `N:num`] o
    check (fun th -> can (find_term ((=) `ns_residual`)) (concl th) &&
                     not (can (find_term ((=) `real_integral`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q1:real` THEN SIMP_TAC[]);;

print_string "NS_BP_SEC69_FA3_LOADED\n";;

