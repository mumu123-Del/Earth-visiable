(* ========================================================================= *)
(* Unit ns_pf_bstress_cov: the primary covariance cancellation (7.35)/(9.11) *)
(* of the initialization pre-state.                                          *)
(*   NS_PF_BSTRESS_COV_LEAD: eventually in the first band, for a good cycle  *)
(*   pulse w0 and k = 1, 2, the torus mean of the pre-state covariance       *)
(*   W_(1,k+1) minus eps_n T0star_k is in the mean class M_(3/2 - 2 kap).    *)
(* Route: COV_IDENTITY; vamp = w0 + curlrem (ns_pf_si_pre.ml); the           *)
(* w0-w0 part is the primary label sum, whose torus mean is exactly          *)
(* eps_n T0star_k for n >= n0 + 2 (near labels, cross-band transfer, the     *)
(* per-box identity of ns_primary, T0star band scaling, the slow partition  *)
(* and dyadic sums); the cross parts are in M_(3/2 - kap) by                 *)
(* COVCLASS_BILINEAR; the bands n0 and n0 + 1 by a finite-band lemma.        *)
(* Needs ns_pf_bstress.ml (NS_PF_BSTRESS_CLASSES).                           *)
(*                                                                           *)
(* Fragments: f0 header; f1 band changes; f2 the per-label term; f3 torus   *)
(* means across bands; f4 near labels; f5 onwards the lead identity, the     *)
(* cross classes and the assembly.                                           *)
(* ========================================================================= *)

needs "src/ns_pf_bstress.ml";;
needs "src/ns_pf_covclass.ml";;
needs "src/ns_pf_state_covid.ml";;
needs "src/ns_pf_cycle.ml";;
needs "src/ns_pf_si_pre.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: the change of band chart at a fixed physical                 *)
(* point.  For x in a band-n chart and x_l = chart_l(unchart_n x), with      *)
(* lam = Q_n / Q_l:                                                           *)
(*   qs(x_l) = lam qs(x),  Xc(x_l) = Xc(x),  ceta(x_l) = ceta(x),             *)
(*   T0star(x_l) = lam^-(1+h) T0star(x),                                       *)
(* so the normalized order-zero stress is band independent:                  *)
(*   (Q_n^A Q_l^-A)^2 eps_l T0star(x_l) = eps_n T0star(x).                    *)
(* ========================================================================= *)

let NS_PF_BST_CHART_CHANGE = prove
 (`!h n l (x:real^3).
     ns_chart h l (ns_unchart h n x) =
     vector[sqrt(ns_bQ n / ns_bQ l) * x$1; (ns_bQ n / ns_bQ l) rpow ns_dexp h * x$2;
            (ns_bQ n / ns_bQ l) * x$3]:real^3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_chart; ns_unchart; VECTOR_3; CART_EQ; DIMINDEX_3; FORALL_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN MP_TAC(SPEC `l:num` NS_PF_LABELS_BQ_POS) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ l) /\ &0 < ns_bQ l rpow ns_dexp h` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; RPOW_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[RPOW_DIV] THEN ASM_SIMP_TAC[SQRT_DIV; REAL_LT_IMP_LE] THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let NS_PF_BST_QS_CHANGE = prove
 (`!h n l (x:real^3).
     &0 < h /\ h < &1 / &2 /\ &0 < x$3
     ==> ns_qs h (ns_chart h l (ns_unchart h n x)) = (ns_bQ n / ns_bQ l) * ns_qs h x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_qs; NS_PF_BST_CHART_CHANGE; VECTOR_3; ns_dexp] THEN
  MATCH_MP_TAC NS_PF_MEANFIX_Q_SIM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]);;

let NS_PF_BST_XC_CETA_CHANGE = prove
 (`!h n l (x:real^3).
     &0 < h /\ h < &1 / &2 /\ &0 < x$1 /\ &0 < x$3
     ==> ns_Xc h (ns_chart h l (ns_unchart h n x)) = ns_Xc h x /\
         ns_ceta h (ns_chart h l (ns_unchart h n x)) = ns_ceta h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ns_Xc; ns_ceta; NS_PF_BST_QS_CHANGE] THEN
  REWRITE_TAC[NS_PF_BST_CHART_CHANGE; VECTOR_3] THEN
  ABBREV_TAC `lam = ns_bQ n / ns_bQ l` THEN
  SUBGOAL_THEN `&0 < lam` ASSUME_TAC THENL
   [EXPAND_TAC "lam" THEN MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qs h x` ASSUME_TAC THENL
   [REWRITE_TAC[ns_qs] THEN ASM_SIMP_TAC[NS_Q_ROOT]; ALL_TAC] THEN
  REWRITE_TAC[RPOW_MUL] THEN
  SUBGOAL_THEN `&0 < lam rpow ns_dexp h /\ &0 < ns_qs h x rpow ns_dexp h` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; REAL_LT_IMP_LE] THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let NS_PF_BST_T0STAR_CHANGE = prove
 (`!(c:ns69ctx) n l (x:real^3).
     ns69_fixed c /\ &0 < x$1 /\ &0 < x$3
     ==> ns_T0star c (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x)) =
         inv(ns_bQ n / ns_bQ l) rpow (&1 + ns69_h c) % ns_T0star c x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ns_T0star; NS_PF_BST_QS_CHANGE; NS_PF_BST_XC_CETA_CHANGE] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; REAL_INV_MUL; RPOW_MUL; ns_aexp] THEN
  REWRITE_TAC[REAL_ARITH `(&1 / &2 + h) + &1 / &2 = &1 + h`]);;

let NS_PF_BST_RPOW_ID = prove
 (`!Qn Ql h. &0 < Qn /\ &0 < Ql
     ==> (Qn rpow (&1 / &2 + h) * Ql rpow (--(&1 / &2 + h))) pow 2 * Ql rpow h * inv(Qn / Ql) rpow (&1 + h) =
         Qn rpow h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < inv(Qn / Ql)` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LT_DIV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rpow; REAL_POW_2] THEN REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[LOG_INV; LOG_DIV; REAL_LT_DIV] THEN CONV_TAC REAL_RING);;

(* The normalized order-zero stress is band independent.                     *)
let NS_PF_BST_T0STAR_BAND = prove
 (`!(c:ns69ctx) n l (x:real^3) k.
     ns69_fixed c /\ &0 < x$1 /\ &0 < x$3
     ==> (ns_bQ n rpow ns_aexp (ns69_h c) * ns_bQ l rpow (--(ns_aexp (ns69_h c)))) pow 2 *
         ns_beps (ns69_h c) l * ns_T0star c (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x))$k =
         ns_beps (ns69_h c) n * ns_T0star c x$k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_BST_T0STAR_CHANGE; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_beps; ns_aexp] THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC NS_PF_BST_RPOW_ID THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]);;

print_string "NS_PF_BSTRESS_COV_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the per-label primary covariance term.                       *)
(*   lt w0 lab k q = rtcov(2 Re w0(lab,1)(q), 2 Im w0(lab,1)(q))_k            *)
(* is the harmonic sum over Hs0 = {1,-1,2,-2} of Re(w0_1 cnj w0_(k+1)), and   *)
(* inherits smoothness on ldom, Z^2-periodicity, descent and the supports of *)
(* the cut primary amplitudes.                                                *)
(* ========================================================================= *)

let ns_pf_bst_lt = new_definition
 `ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
               (lab:num#(int#int#int)#bool) k (q:real^(3,2)finite_sum) =
    ns_rtcov (&2 % ns_revec (w0 lab (&1)) q) (&2 % ns_imvec (w0 lab (&1)) q)$k`;;

let NS_PF_BST_HS0_SUM = prove
 (`!f:int->real. sum {&1:int, --(&1), &2, --(&2)} f = f(&1) + f(--(&1)) + f(&2) + f(--(&2))`,
  GEN_TAC THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REWRITE_TAC[INT_ARITH `~(&1:int = --(&1)) /\ ~(&1:int = &2) /\ ~(&1:int = --(&2)) /\
                         ~(--(&1):int = &2) /\ ~(--(&1):int = --(&2)) /\ ~(&2:int = --(&2))`] THEN
  REAL_ARITH_TAC);;

let NS_PF_BST_LT_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 lab k q.
     ns_primary c g us w0 /\ (k = 1 \/ k = 2)
     ==> sum {&1:int, --(&1), &2, --(&2)} (\m. Re(w0 lab m 1 q * cnj(w0 lab m (k + 1) q))) =
         ns_pf_bst_lt w0 lab k q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_primary] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[NS_PF_BST_HS0_SUM] THEN
  SUBGOAL_THEN `!i. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                      (lab:num#(int#int#int)#bool) (&2:int) i (q:real^(3,2)finite_sum) = Cx(&0) /\
                    w0 lab (--(&2):int) i q = Cx(&0)` ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`lab:num#(int#int#int)#bool`; `&2:int`; `i:num`] th) THEN
                            MP_TAC(SPECL [`lab:num#(int#int#int)#bool`; `--(&2):int`; `i:num`] th)) THEN
    REWRITE_TAC[INT_ARITH `~(&2:int = &1) /\ ~(&2:int = --(&1)) /\ ~(--(&2):int = &1) /\
                           ~(--(&2):int = --(&1))`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; RE_CX; REAL_ADD_RID] THEN
  REWRITE_TAC[ns_pf_bst_lt; ns_rtcov; ns_revec; ns_imvec] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_2; VECTOR_3; ARITH] THEN
  REWRITE_TAC[complex_mul; RE; IM; RE_CNJ; IM_CNJ; CNJ_CNJ] THEN REAL_ARITH_TAC);;

let NS_PF_BST_LT_FORM = prove
 (`!(w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab k q.
     k = 1 \/ k = 2
     ==> ns_pf_bst_lt w0 lab k q =
         &2 * (Re(w0 lab (&1) 1 q) * Re(w0 lab (&1) (k + 1) q) + Im(w0 lab (&1) 1 q) * Im(w0 lab (&1) (k + 1) q))`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ns_pf_bst_lt; ns_rtcov; ns_revec; ns_imvec; VECTOR_MUL_COMPONENT; VECTOR_2; VECTOR_3; ARITH] THEN
  REAL_ARITH_TAC);;

(* The per-label term of a cut primary amplitude: smooth on ldom, periodic,   *)
(* descending, and zero where the amplitude vanishes.                          *)
let NS_PF_BST_LT_PROPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 lab k.
     ns69_fixed c /\ ns_primary c g us w0 /\ lab IN ns_labels c g /\ (k = 1 \/ k = 2)
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_pf_bst_lt w0 lab k q)) /\
         ns_zper (\q. lift(ns_pf_bst_lt w0 lab k q)) /\
         ns_cdesc c lab (\q. lift(ns_pf_bst_lt w0 lab k q)) /\
         (!q. (!i. 1 <= i /\ i <= 3 ==> w0 lab (&1) i q = Cx(&0)) ==> ns_pf_bst_lt w0 lab k q = &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> smooth_map_on (ns_ldom (ns69_h c)) ((w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (lab:num#(int#int#int)#bool) (&1) i) /\ ns_zper (w0 lab (&1) i) /\
            ns_cdesc c lab (w0 lab (&1) i)`
  (LABEL_TAC "w") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `ns_primary c g us w0` THEN REWRITE_TAC[ns_primary] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_wcls_cut] THEN DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= k + 1 /\ k + 1 <= 3` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_zper ((w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (&1) 1) /\
    ns_zper (w0 lab (&1) (k + 1)) /\ ns_cdesc c lab (w0 lab (&1) 1) /\ ns_cdesc c lab (w0 lab (&1) (k + 1))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "w" (fun th -> MP_TAC(MP (SPEC `1` th) (ARITH_RULE `1 <= 1 /\ 1 <= 3`)) THEN
                            MP_TAC(MP (SPEC `k + 1` th) (CONJ (ASSUME `1 <= k + 1`) (ASSUME `k + 1 <= 3`)))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_BST_LT_FORM] THEN REPEAT CONJ_TAC THENL
   [(* smoothness *)
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 3
          ==> smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(Re((w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (lab:num#(int#int#int)#bool) (&1) i q))) /\
              smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(Im(w0 lab (&1) i q)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_RE_SMOOTH THEN ASM_SIMP_TAC[ETA_AX];
        REWRITE_TAC[IM_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[ETA_AX]];
      ALL_TAC] THEN
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_COV_SM_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_SIMP_TAC[ARITH_RULE `1 <= 1 /\ 1 <= 3`];
    (* periodicity *)
    RULE_ASSUM_TAC(REWRITE_RULE[ns_zper]) THEN REWRITE_TAC[ns_zper] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    (* descent *)
    RULE_ASSUM_TAC(REWRITE_RULE[ns_cdesc]) THEN REWRITE_TAC[ns_cdesc] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    (* zero *)
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (lab:num#(int#int#int)#bool) (&1) 1 (q:real^(3,2)finite_sum) = Cx(&0) /\ w0 lab (&1) (k + 1) q = Cx(&0)`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[RE_CX; IM_CX] THEN REAL_ARITH_TAC]);;

print_string "NS_PF_BSTRESS_COV_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: torus means across neighbouring bands.  A field              *)
(* of a band-l label, smooth on ldom, zero off ldom, Z^2-periodic in its own *)
(* torus and descending to the band-n torus (ns_cdesc, |l - n| <= 2), has    *)
(* the same torus mean in the band-n chart as in its own chart:              *)
(*   <F(lpt2_l(z0(p), y0(p)))>_Y(x) = <F>_Y(chart_l(unchart_n x)).            *)
(* One Haar step (NS_PF_TORUS_JPOW_HAAR): for clev l >= clev n with the       *)
(* periodicity of F, for clev l < clev n with its descent.                    *)
(* ========================================================================= *)

let NS_PF_BST_LPT2_CPOINT = prove
 (`!h n l (p:real^(3,2)finite_sum).
     &0 <= (fstcart p)$1
     ==> ns_lpt2 h l (ns_cpoint h n p (&0)) (ns_Jipow (ns_clev h n) (sndcart p)) =
         pastecart (ns_chart h l (ns_unchart h n (fstcart p)))
                   (ns_Jpow (ns_clev h l) (ns_Jipow (ns_clev h n) (sndcart p)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lpt2] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_mer; ns_cpoint; ns_rr2; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP;
              COS_0; SIN_0; REAL_MUL_RID; REAL_MUL_RZERO] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REWRITE_TAC[REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  MATCH_MP_TAC SQRT_UNIQUE THEN REWRITE_TAC[ns_unchart; VECTOR_3] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE; NS_PF_LABELS_BQ_POS];
                  REWRITE_TAC[REAL_POW_2]]);;

let NS_PF_BST_FIBRE_CONT = prove
 (`!(Fb:real^(3,2)finite_sum->real^N) s x (L:real^2->real^2).
     open s /\ smooth_map_on s Fb /\ (!y. pastecart x y IN s) /\ linear L
     ==> (\y. Fb(pastecart x (L y))) continuous_on (:real^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. (Fb:real^(3,2)finite_sum->real^N) (pastecart x ((L:real^2->real^2) y))) =
                Fb o (\y. pastecart x (L y))` SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN ASM_REWRITE_TAC[]]);;

let NS_PF_BST_YMEAN_TRANSFER = prove
 (`!(c:ns69ctx) lab n (Fb:real^(3,2)finite_sum->real^1) (x:real^3).
     ns69_fixed c /\ ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\
     smooth_map_on (ns_ldom (ns69_h c)) Fb /\ ns_zper Fb /\ ns_cdesc c lab Fb /\
     (!q. ~(q IN ns_ldom (ns69_h c)) ==> Fb q = vec 0) /\ x IN ns_cdom (ns69_h c)
     ==> ns_ymean (\p. Fb(ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                 (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))) x =
         ns_ymean Fb (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (x:real^3)$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_ymean] THEN
  ASM_SIMP_TAC[NS_PF_BST_LPT2_CPOINT; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ABBREV_TAC `xl = ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)` THEN
  ABBREV_TAC `cl = ns_clev (ns69_h c) (ns_lband lab)` THEN ABBREV_TAC `cn = ns_clev (ns69_h c) n` THEN
  ASM_CASES_TAC `(xl:real^3) IN ns_cdom (ns69_h c)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!y. (Fb:real^(3,2)finite_sum->real^1) (pastecart xl y) = vec 0` ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
      ASM_REWRITE_TAC[]]] THEN
  SUBGOAL_THEN `!y. pastecart (xl:real^3) y IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `!y a. ns_zvec a ==> (Fb:real^(3,2)finite_sum->real^1) (pastecart xl (y + a)) = Fb(pastecart xl y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC `ns_zper (Fb:real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_zper] THEN DISCH_THEN(MP_TAC o SPECL [`pastecart (xl:real^3) (y:real^2)`; `a:real^2`]) THEN
    ASM_REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE `cn <= cl \/ cl < cn:num`) THENL
   [(* the label's torus is a covering of the band-n torus *)
    ASM_SIMP_TAC[NS_PF_COVCLASS_JPOW_JIPOW_GE] THEN
    MP_TAC(ISPECL [`cl - cn:num`; `\y. (Fb:real^(3,2)finite_sum->real^1) (pastecart xl y)`] NS_PF_TORUS_JPOW_HAAR) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`Fb:real^(3,2)finite_sum->real^1`; `ns_ldom (ns69_h c)`; `xl:real^3`; `\y:real^2. y`]
           NS_PF_BST_FIBRE_CONT) THEN
    ASM_REWRITE_TAC[LINEAR_ID];
    (* the band-n torus is a covering of the label's torus: descent *)
    ASM_SIMP_TAC[NS_PF_COVCLASS_JPOW_JIPOW_LE; LT_IMP_LE] THEN
    MP_TAC(ISPECL [`cn - cl:num`; `\y. (Fb:real^(3,2)finite_sum->real^1) (pastecart xl (ns_Jipow (cn - cl) y))`]
           NS_PF_TORUS_JPOW_HAAR) THEN
    REWRITE_TAC[NS_PF_SB_JIPOW_JPOW] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_BST_FIBRE_CONT THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
        ASM_REWRITE_TAC[NS_PF_POLAR_JIPOW_LINEAR; ETA_AX];
        REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_RANKUPD_JIPOW_ADD] THEN
        UNDISCH_TAC `ns_cdesc c lab (Fb:real^(3,2)finite_sum->real^1)` THEN REWRITE_TAC[ns_cdesc] THEN
        DISCH_THEN(MP_TAC o SPECL [`n:num`; `pastecart (xl:real^3) (ns_Jipow (cn - cl) y)`; `a:real^2`]) THEN
        ASM_REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
        ANTS_TAC THENL
         [EXPAND_TAC "xl" THEN REWRITE_TAC[NS_PF_RANKUPD_UNCHART_CHART; NS_PF_SB_CHART_UNCHART] THEN
          ASM_REWRITE_TAC[];
          SIMP_TAC[]]];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]]);;

print_string "NS_PF_BSTRESS_COV_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the primary label sum at a band-n point, and                 *)
(* its reduction to the finite set of labels of the bands n-2 .. n+2.  A     *)
(* label of band l with a nonzero cut amplitude at the point has its chart   *)
(* point in Kstar, so 1/2 <= qs(x_l) = 2^(l-n) qs(x) <= 2 and |l - n| <= 2;  *)
(* a label whose domain misses the point has a zero amplitude there.         *)
(* ========================================================================= *)

let ns_pf_bst_fac = new_definition
 `ns_pf_bst_fac h n l = (ns_bQ n rpow ns_aexp h * ns_bQ l rpow (--(ns_aexp h))) pow 2`;;

(* The w0 part of the covariance identity at a band-n lifted point.          *)
let ns_pf_bst_ps = new_definition
 `ns_pf_bst_ps (c:ns69ctx) (g:ns69geo) (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
               n k (p:real^(3,2)finite_sum) =
    sum (ns_labs_at c g (ns_cpoint (ns69_h c) n p (&0)) (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))
        (\lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) *
               ns_pf_bst_lt w0 lab k (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                              (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))))`;;

let ns_pf_bst_near = new_definition
 `ns_pf_bst_near (c:ns69ctx) (g:ns69geo) n =
    {lab | lab IN ns_labels c g /\ n <= ns_lband lab + 2 /\ ns_lband lab <= n + 2}`;;

let NS_PF_BST_BQ_RATIO = prove
 (`!n l. ns_bQ n / ns_bQ l = &2 pow l / &2 pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bQ; real_div; REAL_INV_INV] THEN REAL_ARITH_TAC);;

let NS_PF_BST_POW2_RATIO = prove
 (`!l n q. inv(&4) < q /\ q < &4 /\ &1 / &2 <= (&2 pow l / &2 pow n) * q /\ (&2 pow l / &2 pow n) * q <= &2
           ==> n <= l + 2 /\ l <= n + 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:num. &0 < &2 pow a` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!d:num. &8 <= &2 pow (d + 3)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow 3` THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [REAL_ARITH_TAC; ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THENL
   [SUBGOAL_THEN `?d:num. n = (d + 3) + l` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `n - (l + 3)` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `n = (d + 3) + l` THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&1 / &2 <= (&2 pow l / &2 pow ((d + 3) + l)) * q` THEN
    REWRITE_TAC[SPECL [`&2`; `d + 3`; `l:num`] REAL_POW_ADD] THEN
    MP_TAC(SPEC `l:num` (ASSUME `!a:num. &0 < &2 pow a`)) THEN
    MP_TAC(SPEC `d:num` (ASSUME `!d:num. &8 <= &2 pow (d + 3)`)) THEN
    SPEC_TAC(`&2 pow l`,`a:real`) THEN SPEC_TAC(`&2 pow (d + 3)`,`b:real`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(a / (b * a)) * q = q / b` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `&8 <= b` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 / &2 * b <= q` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ]; ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `?d:num. l = (d + 3) + n` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `l - (n + 3)` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `l = (d + 3) + n` THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(&2 pow ((d + 3) + n) / &2 pow n) * q <= &2` THEN
    REWRITE_TAC[SPECL [`&2`; `d + 3`; `n:num`] REAL_POW_ADD] THEN
    MP_TAC(SPEC `n:num` (ASSUME `!a:num. &0 < &2 pow a`)) THEN
    MP_TAC(SPEC `d:num` (ASSUME `!d:num. &8 <= &2 pow (d + 3)`)) THEN
    SPEC_TAC(`&2 pow n`,`a:real`) THEN SPEC_TAC(`&2 pow (d + 3)`,`b:real`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `((b * a) / a) * q = b * q` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&8 * q <= b * q` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

(* A label whose closed slow support contains the chart point is near.       *)
let NS_PF_BST_BAND_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab n (x:real^3).
     ns69_setup c g us /\ x IN ns_cdom (ns69_h c) /\
     ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x) IN ns_Kstar c g lab
     ==> n <= ns_lband lab + 2 /\ ns_lband lab <= n + 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x))$3` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_BST_CHART_CHANGE; VECTOR_3] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)`] NS_PF_SB_KSTAR_QS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_BST_QS_CHANGE; NS_PF_BST_BQ_RATIO] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_BST_POW2_RATIO THEN EXISTS_TAC `ns_qs (ns69_h c) x` THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_BSTRESS_COV_F4A_LOADED\n";;

(* The near labels of a band form a finite set.                               *)
let NS_PF_BST_NEAR_FINITE = prove
 (`!(c:ns69ctx) (g:ns69geo) n. ns69_fixed c /\ 1 <= ns69g_n0 g ==> FINITE (ns_pf_bst_near c g n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\l. {lab | lab IN ns_labels c g /\ ns_lband lab = l}) ((n - 2)..(n + 2)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS] THEN SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_CLASSES_LABELS_FINITE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; ns_pf_bst_near; IN_UNIONS; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN STRIP_TAC THEN
    EXISTS_TAC `{lab' | lab' IN ns_labels c g /\ ns_lband lab' = ns_lband lab}` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ns_lband lab` THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]]);;

(* Support of the per-label term of a cut primary amplitude.                  *)
let NS_PF_BST_LT_SUPP = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (lab:num#(int#int#int)#bool) k (q:real^(3,2)finite_sum).
     ns69_setup c g us /\ ns_primary c g us w0 /\ lab IN ns_labels c g /\ (k = 1 \/ k = 2) /\
     ~(ns_pf_bst_lt w0 lab k q = &0)
     ==> q IN ns_ldom (ns69_h c) /\ q IN ns_Edom c g lab /\ fstcart q IN ns_Kstar c g lab`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i. 1 <= i /\ i <= 3 /\ ~((w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (&1) i q = Cx(&0))` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `lab:num#(int#int#int)#bool`; `k:num`] NS_PF_BST_LT_PROPS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `q:real^(3,2)finite_sum` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (&1) i)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_primary c g us w0` THEN REWRITE_TAC[ns_primary] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `&1 / &2`; `\lab. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (&1) i`;
                 `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `&1 / &2`; `\lab. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (&1) i`;
                 `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_EDOM) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
  UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN MESON_TAC[]);;

(* The per-label term vanishes off the open shell (edge vanishing).           *)
let NS_PF_BST_LT_EDGE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (lab:num#(int#int#int)#bool) k (q:real^(3,2)finite_sum).
     ns69_setup c g us /\ ns_primary c g us w0 /\ lab IN ns_labels c g /\ (k = 1 \/ k = 2) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     q IN ns_ldom (ns69_h c) /\ ~(q IN ns_cshell c)
     ==> ns_pf_bst_lt w0 lab k q = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `lab:num#(int#int#int)#bool`; `k:num`] NS_PF_BST_LT_PROPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] (INST_TYPE [`:2`,`:N`] NS_PF_CORE_PTR)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_pf_core_ptr c g (ns_lenv c g us)`; `&1 / &2`;
                 `\lab. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (&1) i`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_EDGE_ZERO) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `ns_primary c g us w0` THEN REWRITE_TAC[ns_primary] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN ASM_SIMP_TAC[]);;

(* A label whose term is nonzero at the transferred point is active there     *)
(* and near the band.                                                         *)
let NS_PF_BST_LT_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n k (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
     ns69_setup c g us /\ ns_primary c g us w0 /\ (k = 1 \/ k = 2) /\ fstcart p IN ns_cdom (ns69_h c) /\
     lab IN ns_labels c g /\
     ~(ns_pf_bst_lt w0 lab k (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                      (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))) = &0)
     ==> lab IN ns_labs_at c g (ns_cpoint (ns69_h c) n p (&0)) (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)) /\
         lab IN ns_pf_bst_near c g n`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `lab:num#(int#int#int)#bool`; `k:num`;
                `ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                         (ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum)))`] NS_PF_BST_LT_SUPP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_labs_at; ns_pf_bst_near; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_BST_BAND_NEAR THEN
  MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `us:real`; `fstcart (p:real^(3,2)finite_sum)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= (fstcart (p:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [UNDISCH_TAC `fstcart (p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` THEN
    REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `fstcart (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                 (ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum)))) IN ns_Kstar c g lab` THEN
  ASM_SIMP_TAC[NS_PF_BST_LPT2_CPOINT; FSTCART_PASTECART]);;

(* The primary sum runs over the near labels only.                            *)
let NS_PF_BST_PS_REDUCE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n k (p:real^(3,2)finite_sum).
     ns69_setup c g us /\ ns_primary c g us w0 /\ (k = 1 \/ k = 2) /\ fstcart p IN ns_cdom (ns69_h c)
     ==> ns_pf_bst_ps c g w0 n k p =
         sum (ns_pf_bst_near c g n)
             (\lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) *
                    ns_pf_bst_lt w0 lab k (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                                   (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ns_pf_bst_ps] THEN
  ABBREV_TAC `f = \lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) *
                        ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab k (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                                   (ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum))))` THEN
  ABBREV_TAC `A = ns_labs_at c g (ns_cpoint (ns69_h c) n p (&0))
                             (ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum)))` THEN
  SUBGOAL_THEN `!(lab:num#(int#int#int)#bool). ~((f:num#(int#int#int)#bool->real) lab = &0) /\ (lab IN A \/ lab IN ns_pf_bst_near c g n)
                       ==> lab IN A INTER ns_pf_bst_near c g n` ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    REWRITE_TAC[IN_INTER] THEN EXPAND_TAC "A" THEN MATCH_MP_TAC NS_PF_BST_LT_NEAR THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `k:num`] THEN
    (* note: the ASSUME list holds A's definition and f's definition *)
    UNDISCH_TAC `~((f:num#(int#int#int)#bool->real) lab = &0)` THEN EXPAND_TAC "f" THEN
    REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN A \/ lab IN ns_pf_bst_near c g n` THEN
    EXPAND_TAC "A" THEN REWRITE_TAC[ns_labs_at; ns_pf_bst_near; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `sum (A INTER ns_pf_bst_near c g n) (f:num#(int#int#int)#bool->real)` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC SUM_SUPERSET THEN REWRITE_TAC[INTER_SUBSET] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o check (is_forall o concl)) THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_BSTRESS_COV_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: linearity of the torus mean, integrability of                *)
(* transferred fibres, the geometry facts used for the partition sums, the  *)
(* pairing of the two signs of a box, and the per-box identity of           *)
(* ns_primary extended to every point of positive radius and height.        *)
(* ========================================================================= *)

let NS_PF_BST_YMEAN_ZERO = prove
 (`!(f:real^(3,2)finite_sum->real^N) x. (!y. f(pastecart x y) = vec 0) ==> ns_ymean f x = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN ASM_REWRITE_TAC[INTEGRAL_0]);;

let NS_PF_BST_YMEAN_ADD = prove
 (`!(f:real^(3,2)finite_sum->real^N) g x.
     (\y. f(pastecart x y)) integrable_on interval[vec 0,vec 1] /\
     (\y. g(pastecart x y)) integrable_on interval[vec 0,vec 1]
     ==> ns_ymean (\p. f p + g p) x = ns_ymean f x + ns_ymean g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MP_TAC(ISPECL [`\y. (f:real^(3,2)finite_sum->real^N) (pastecart x y)`;
                 `\y. (g:real^(3,2)finite_sum->real^N) (pastecart x y)`;
                 `interval[vec 0:real^2,vec 1]`] INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_BST_YMEAN_CMUL = prove
 (`!(f:real^(3,2)finite_sum->real^N) a x.
     (\y. f(pastecart x y)) integrable_on interval[vec 0,vec 1]
     ==> ns_ymean (\p. a % f p) x = a % ns_ymean f x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MP_TAC(ISPECL [`\y. (f:real^(3,2)finite_sum->real^N) (pastecart x y)`; `a:real`;
                 `interval[vec 0:real^2,vec 1]`] INTEGRAL_CMUL) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_BST_YMEAN_VSUM = prove
 (`!(f:A->real^(3,2)finite_sum->real^N) s x.
     FINITE s /\ (!a. a IN s ==> (\y. f a (pastecart x y)) integrable_on interval[vec 0,vec 1])
     ==> ns_ymean (\p. vsum s (\a. f a p)) x = vsum s (\a. ns_ymean (f a) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MP_TAC(ISPECL [`\a y. (f:A->real^(3,2)finite_sum->real^N) a (pastecart x y)`;
                 `interval[vec 0:real^2,vec 1]`; `s:A->bool`] INTEGRAL_VSUM) THEN
  ASM_REWRITE_TAC[]);;

(* The fibre of a transferred field is integrable.                           *)
let NS_PF_BST_TR_INTEGRABLE = prove
 (`!(c:ns69ctx) l n (Fb:real^(3,2)finite_sum->real^N) (x:real^3).
     ns69_fixed c /\ smooth_map_on (ns_ldom (ns69_h c)) Fb /\
     (!q. ~(q IN ns_ldom (ns69_h c)) ==> Fb q = vec 0) /\ x IN ns_cdom (ns69_h c)
     ==> (\y. Fb(ns_lpt2 (ns69_h c) l (ns_cpoint (ns69_h c) n (pastecart x y) (&0))
                         (ns_Jipow (ns_clev (ns69_h c) n) y))) integrable_on interval[vec 0,vec 1]`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (x:real^3)$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. ns_lpt2 (ns69_h c) l (ns_cpoint (ns69_h c) n (pastecart x y) (&0)) (ns_Jipow (ns_clev (ns69_h c) n) y) =
        pastecart (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x))
                  ((ns_Jpow (ns_clev (ns69_h c) l) o ns_Jipow (ns_clev (ns69_h c) n)) y)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `l:num`; `pastecart (x:real^3) (y:real^2)`] NS_PF_BST_LPT2_CPOINT) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  ASM_CASES_TAC `ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x) IN ns_cdom (ns69_h c)` THENL
   [MATCH_MP_TAC NS_PF_BST_FIBRE_CONT THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; ETA_AX] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN
    REWRITE_TAC[NS_PF_CLASSES_JPOW_LINEAR; NS_PF_POLAR_JIPOW_LINEAR];
    SUBGOAL_THEN
     `(\y. (Fb:real^(3,2)finite_sum->real^N)
             (pastecart (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x))
                        ((ns_Jpow (ns_clev (ns69_h c) l) o ns_Jipow (ns_clev (ns69_h c) n)) y))) =
      (\y:real^2. vec 0:real^N)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
      REWRITE_TAC[CONTINUOUS_ON_CONST]]]);;

(* The geometry facts used below.                                            *)
let NS_PF_BST_GEO_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo). ns_geo_base c g
     ==> 4 <= ns69g_n0 g /\
         (!s. ~(ns69g_chi g s = &0) ==> &1 / &2 <= s /\ s <= &2) /\
         (!q. &0 < q /\ q <= &1 / &2
              ==> ((\n. ns69g_chi g (q * &2 pow n) pow 2) real_sums &1) (from 0)) /\
         (!n a x. ~(ns69g_sm g n a x = &0) ==> x IN ns_sbox (&2) n a) /\
         (!n x. 1 <= n ==> FINITE {a | ~(ns69g_sm g n a x = &0)} /\
                           sum {a | ~(ns69g_sm g n a x = &0)} (\a. ns69g_sm g n a x pow 2) = &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_geo_base; ns_dyadic_profile; ns_slow_partition] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Labels do not depend on the sign.                                         *)
let NS_PF_BST_LABEL_SIGN = prove
 (`!(c:ns69ctx) (g:ns69geo) l (a:int#int#int) s s'.
     (l,a,s) IN ns_labels c g ==> (l,a,s') IN ns_labels c g`,
  REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; ns_lbox]);;

(* Pairing the two signs of a box in a finite sign-closed set of labels.     *)
let NS_PF_BST_SUM_SIGNS = prove
 (`!(s:num#(int#int#int)#bool->bool) (H:num#(int#int#int)#bool->real).
     FINITE s /\ (!l a b b'. (l,a,b) IN s ==> (l,a,b') IN s)
     ==> sum s H = sum {lab | lab IN s /\ SND(SND lab)} (\lab. H lab + H (FST lab,FST(SND lab),F))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = {lab:num#(int#int#int)#bool | lab IN s /\ SND(SND lab)}` THEN
  SUBGOAL_THEN `FINITE (t:num#(int#int#int)#bool->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:num#(int#int#int)#bool->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s = t UNION IMAGE (\lab:num#(int#int#int)#bool. (FST lab,FST(SND lab),F)) t` SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `a1:int`; `a2:int`; `a3:int`; `b:bool`] THEN
    BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[FST; SND] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM; NOT_IN_EMPTY; FORALL_PAIR_THM;
                EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o lhand o snd) THEN ANTS_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[o_THM]);;

print_string "NS_PF_BSTRESS_COV_F5A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the per-box identity of ns_primary, extended                 *)
(* to every point X of positive radius and height: the two signs of a box   *)
(* of a label give eps_l lcut(X)^2 T0star(X)_k (both sides vanish off the   *)
(* chart domain, where chi(qs X) = 0, and off the open shell, where         *)
(* T0star(X) = 0 and the cut amplitudes vanish).                             *)
(* ========================================================================= *)

let NS_PF_BST_BOX = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    l (a:int#int#int) k (X:real^3).
     ns69_setup c g us /\ ns_primary c g us w0 /\ (k = 1 \/ k = 2) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     (l,a,T) IN ns_labels c g /\ &0 < X$1 /\ &0 < X$3
     ==> drop(ns_ymean (\q. lift(ns_pf_bst_lt w0 (l,a,T) k q)) X) +
         drop(ns_ymean (\q. lift(ns_pf_bst_lt w0 (l,a,F) k q)) X) =
         ns_beps (ns69_h c) l * ns_lcut c g (l,a,T) X pow 2 * ns_T0star c X$k`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_BST_GEO_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `!s. (l,a,s) IN ns_labels c g` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_BST_LABEL_SIGN THEN EXISTS_TAC `T` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(X:real^3) IN ns_cdom (ns69_h c)` THENL
   [ALL_TAC;
    (* off the chart domain *)
    SUBGOAL_THEN `!s y. ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                     (l,a,s) k (pastecart X y) = &0` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                    `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                    `(l,a,s):num#(int#int#int)#bool`; `k:num`; `pastecart (X:real^3) (y:real^2)`]
                   NS_PF_BST_LT_SUPP) THEN
      ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
      ALL_TAC] THEN
    SUBGOAL_THEN `ns69g_chi g (ns_qs (ns69_h c) X) = &0` ASSUME_TAC THENL
     [UNDISCH_TAC `~((X:real^3) IN ns_cdom (ns69_h c))` THEN
      ASM_REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN
      ASM_MESON_TAC[REAL_ARITH `&1 / &2 <= s /\ s <= &2 ==> inv(&4) < s /\ s < &4`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_PF_BST_YMEAN_ZERO; LIFT_NUM; DROP_VEC] THEN
    REWRITE_TAC[ns_lcut; ns_lband; ns_lbox; FST; SND] THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING] THEN
  SUBGOAL_THEN `!s. (\y. lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                            (l,a,s) k (pastecart X y))) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`;
                   `\q. lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                          (l,a,s) k q)`; `X:real^3`] NS_PF_RADIAL_FIBRE_INTEGRABLE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `(l,a,s):num#(int#int#int)#bool`; `k:num`] NS_PF_BST_LT_PROPS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ns69_Xa c < ns_Xc (ns69_h c) X /\ ns_Xc (ns69_h c) X < ns69_Xb c` THENL
   [(* the per-box identity *)
    MP_TAC(SPECL [`l:num`; `a:int#int#int`; `X:real^3`; `k:num`]
             (CONJUNCT2(CONJUNCT2(CONJUNCT2(GEN_REWRITE_RULE I [ns_primary]
                (ASSUME `ns_primary c g us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`)))))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(l,a,T) IN ns_labels c g` THEN
      REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; FST] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. sum {T, F} (\s. ns_rtcov (&2 % ns_revec ((w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                                     (l,a,s) (&1)) p)
                                   (&2 % ns_imvec (w0 (l,a,s) (&1)) p)$k) =
          ns_pf_bst_lt w0 (l,a,T) k p + ns_pf_bst_lt w0 (l,a,F) k p`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[ns_pf_bst_lt] THEN SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; REAL_ADD_RID];
      ALL_TAC] THEN
    REWRITE_TAC[LIFT_ADD] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\q. lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (l,a,T) k q)`;
       `\q. lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (l,a,F) k q)`;
       `X:real^3`] NS_PF_BST_YMEAN_ADD)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_ADD];
    (* off the open shell *)
    SUBGOAL_THEN `!s y. ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                     (l,a,s) k (pastecart X y) = &0` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_BST_LT_EDGE THEN
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `us:real`] THEN
      ASM_REWRITE_TAC[ns_ldom; ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART];
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_T0star c X = vec 0` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_BST_T0STAR_OFF THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_PF_BST_YMEAN_ZERO; LIFT_NUM; DROP_VEC; VEC_COMPONENT] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID]]);;

print_string "NS_PF_BSTRESS_COV_F6A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the partitions of unity.  At a band-n point x                *)
(* of the open shell, n >= n0 + 2, the squared cutoffs of the near labels    *)
(* of sign T, read at their own chart points x_l, sum to 1: for each band l  *)
(* of the window the boxes give chi(qs x_l)^2 (slow partition, every box     *)
(* meeting the active region is a label), and the window gives the full     *)
(* dyadic sum, qs(x_l) = 2^l (qs x / 2^n).                                   *)
(* ========================================================================= *)

let NS_PF_BST_DYADIC_WINDOW = prove
 (`!(c:ns69ctx) (g:ns69geo) n (x:real^3).
     ns69_fixed c /\ ns_geo_base c g /\ 3 <= n /\ x IN ns_cdom (ns69_h c)
     ==> sum ((n - 2)..(n + 2))
             (\l. ns69g_chi g (ns_qs (ns69_h c) (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x))) pow 2) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_BST_GEO_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 pow n` ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = ns_qs (ns69_h c) x / &2 pow n` THEN
  SUBGOAL_THEN `!l. ns_qs (ns69_h c) (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x)) = q * &2 pow l`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_BST_QS_CHANGE; NS_PF_BST_BQ_RATIO] THEN EXPAND_TAC "q" THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < q /\ q <= &1 / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    SUBGOAL_THEN `&8 <= &2 pow n` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow 3` THEN CONJ_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV;
        MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_ARITH `inv(&4) < x ==> &0 < x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\l. ns69g_chi g (q * &2 pow l) pow 2`; `(n - 2)..(n + 2)`; `from 0`]
                REAL_SERIES_FINITE_SUPPORT) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `((n - 2)..(n + 2)) INTER from 0 = (n - 2)..(n + 2)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_FROM; LE_0]; ALL_TAC] THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 / &2 <= (&2 pow l / &2 pow n) * ns_qs (ns69_h c) x /\
                  (&2 pow l / &2 pow n) * ns_qs (ns69_h c) x <= &2` MP_TAC THENL
     [SUBGOAL_THEN `(&2 pow l / &2 pow n) * ns_qs (ns69_h c) x = q * &2 pow l` SUBST1_TAC THENL
       [EXPAND_TAC "q" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ASM_MESON_TAC[]];
      DISCH_TAC THEN
      MP_TAC(SPECL [`l:num`; `n:num`; `ns_qs (ns69_h c) x`] NS_PF_BST_POW2_RATIO) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    DISCH_TAC THEN MATCH_MP_TAC REAL_SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\l. ns69g_chi g (q * &2 pow l) pow 2`; `from 0`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

(* One band of the window: the boxes of the labels give chi(qs x_l)^2.       *)
let NS_PF_BST_BAND_PART = prove
 (`!(c:ns69ctx) (g:ns69geo) n l (x:real^3).
     ns69_fixed c /\ ns_geo_base c g /\ ns69g_n0 g + 2 <= n /\ n - 2 <= l /\ l <= n + 2 /\
     x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c
     ==> sum {lab | lab IN {lab | lab IN ns_pf_bst_near c g n /\ SND(SND lab)} /\ ns_lband lab = l}
             (\lab. ns_lcut c g lab (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)) pow 2) =
         ns69g_chi g (ns_qs (ns69_h c) (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x))) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_BST_GEO_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `n <= l + 2 /\ 1 <= l /\ ns69g_n0 g <= l` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x))$3 /\
                ns_Xc (ns69_h c) (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x)) = ns_Xc (ns69_h c) x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[NS_PF_BST_CHART_CHANGE; VECTOR_3] THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS];
      ASM_SIMP_TAC[NS_PF_BST_XC_CETA_CHANGE]];
    ALL_TAC] THEN
  ABBREV_TAC `X = ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x)` THEN
  SUBGOAL_THEN `{lab | (lab IN ns_pf_bst_near c g n /\ SND(SND lab)) /\ ns_lband lab = l} =
                IMAGE (\a:int#int#int. (l,a,T)) {a | (l,a,T) IN ns_labels c g}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; ns_pf_bst_near] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    MP_TAC(ISPEC `lab:num#(int#int#int)#bool` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `l1:num` (X_CHOOSE_THEN `r:(int#int#int)#bool` SUBST1_TAC)) THEN
    MP_TAC(ISPEC `r:(int#int#int)#bool` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:int#int#int` (X_CHOOSE_THEN `b1:bool` SUBST1_TAC)) THEN
    REWRITE_TAC[ns_lband; FST; SND; PAIR_EQ] THEN
    BOOL_CASES_TAC `b1:bool` THEN REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THENL
     [EXISTS_TAC `a1:int#int#int` THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN ANTS_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; ns_lcut; ns_lband; ns_lbox; FST; SND] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_POW_MUL; SUM_LMUL] THEN
  ASM_CASES_TAC `ns69g_chi g (ns_qs (ns69_h c) X) = &0` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_RING `s = &1 ==> a * s = a`) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `sum {a | ~(ns69g_sm g l a X = &0)} (\a. ns69g_sm g l a X pow 2)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:int#int#int` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; ns_lbox; FST; SND] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN EXISTS_TAC `X:real^3` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_active; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 / &2 <= ns_qs (ns69_h c) X /\ ns_qs (ns69_h c) X <= &2` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* The full partition: the near labels of sign T sum to one.                 *)
let NS_PF_BST_PART_ONE = prove
 (`!(c:ns69ctx) (g:ns69geo) n (x:real^3).
     ns69_fixed c /\ ns_geo_base c g /\ ns69g_n0 g + 2 <= n /\ x IN ns_cdom (ns69_h c) /\
     ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c
     ==> sum {lab | lab IN ns_pf_bst_near c g n /\ SND(SND lab)}
             (\lab. ns_lcut c g lab (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)) pow 2) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_BST_GEO_FACTS) THEN
  MP_TAC(ISPECL [`ns_lband`;
                 `\lab. ns_lcut c g lab (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)) pow 2`;
                 `{lab | lab IN ns_pf_bst_near c g n /\ SND(SND lab)}`; `(n - 2)..(n + 2)`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ns_pf_bst_near c g n` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_BST_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; ns_pf_bst_near; IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `sum ((n - 2)..(n + 2))
                  (\l. ns69g_chi g (ns_qs (ns69_h c) (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n x))) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_BST_BAND_PART THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_BST_DYADIC_WINDOW THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

print_string "NS_PF_BSTRESS_COV_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: the lead identity.  For n >= n0 + 2 and x in                 *)
(* the chart domain the torus mean of the primary label sum is exactly       *)
(*   eps_n T0star(x)_k:                                                      *)
(* the mean of the near-label sum is the weighted sum of the transferred     *)
(* means; the two signs of each box give eps_l lcut^2 T0star(x_l)_k (BOX);   *)
(* the band scaling turns fac_l eps_l T0star(x_l) into eps_n T0star(x); and  *)
(* the squared cutoffs sum to one (PART_ONE).                                *)
(* ========================================================================= *)

let NS_PF_BST_XL_POS = prove
 (`!h n l (x:real^3). &0 < x$1 /\ &0 < x$3
     ==> &0 < (ns_chart h l (ns_unchart h n x))$1 /\ &0 < (ns_chart h l (ns_unchart h n x))$3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_BST_CHART_CHANGE; VECTOR_3] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
  TRY(MATCH_MP_TAC SQRT_POS_LT) THEN MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]);;

(* One near label: its transferred fibre is integrable and its mean is the   *)
(* mean in its own chart.                                                    *)
let NS_PF_BST_LABEL_MEAN = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    n k (lab:num#(int#int#int)#bool) (x:real^3).
     ns69_setup c g us /\ ns_primary c g us w0 /\ (k = 1 \/ k = 2) /\ lab IN ns_pf_bst_near c g n /\
     x IN ns_cdom (ns69_h c)
     ==> (\y. lift(ns_pf_bst_lt w0 lab k (ns_lpt2 (ns69_h c) (ns_lband lab)
                                            (ns_cpoint (ns69_h c) n (pastecart x y) (&0))
                                            (ns_Jipow (ns_clev (ns69_h c) n) y))))
           integrable_on interval[vec 0,vec 1] /\
         ns_ymean (\p. lift(ns_pf_bst_lt w0 lab k (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                                         (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))))) x =
         ns_ymean (\q. lift(ns_pf_bst_lt w0 lab k q))
                  (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_pf_bst_near c g n` THEN
  REWRITE_TAC[ns_pf_bst_near; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `lab:num#(int#int#int)#bool`; `k:num`] NS_PF_BST_LT_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q. ~(q IN ns_ldom (ns69_h c))
                    ==> lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                          lab k q) = vec 0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `lab:num#(int#int#int)#bool`; `k:num`; `q:real^(3,2)finite_sum`] NS_PF_BST_LT_SUPP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `ns_lband lab`; `n:num`;
                   `\q. lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                          lab k q)`; `x:real^3`] NS_PF_BST_TR_INTEGRABLE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`; `n:num`;
                   `\q. lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                          lab k q)`; `x:real^3`] NS_PF_BST_YMEAN_TRANSFER) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_BSTRESS_COV_F8A_LOADED\n";;

(* The lead identity.                                                         *)
let NS_PF_BST_PS_YMEAN = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n k (x:real^3).
     ns69_setup c g us /\ ns_primary c g us w0 /\ (k = 1 \/ k = 2) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns69g_n0 g + 2 <= n /\ x IN ns_cdom (ns69_h c)
     ==> ns_ymean (\p. lift(ns_pf_bst_ps c g w0 n k p)) x = lift(ns_beps (ns69_h c) n * ns_T0star c x$k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_BST_GEO_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1 /\ &0 < x$3` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ns_pf_bst_near c g n)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_BST_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  (* 1: the mean of the sum is the weighted sum of the transferred means *)
  SUBGOAL_THEN
   `ns_ymean (\p. lift(ns_pf_bst_ps c g (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n k p)) x =
    vsum (ns_pf_bst_near c g n)
         (\lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) %
                ns_ymean (\q. lift(ns_pf_bst_lt w0 lab k q))
                         (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ns_ymean (\p. vsum (ns_pf_bst_near c g n)
                     (\lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) %
                            lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab k
                                   (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                            (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))))) x` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_ymean] THEN MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `n:num`; `k:num`;
                    `pastecart (x:real^3) (y:real^2)`] NS_PF_BST_PS_REDUCE) THEN
      ASM_REWRITE_TAC[FSTCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[LIFT_SUM; o_DEF; LIFT_CMUL];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
           ns_pf_bst_fac (ns69_h c) n (ns_lband lab) %
           lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab k
                  (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                           (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))))`;
       `ns_pf_bst_near c g n`; `x:real^3`] NS_PF_BST_YMEAN_VSUM)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SNDCART_PASTECART] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC INTEGRABLE_CMUL THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `n:num`; `k:num`;
                    `lab:num#(int#int#int)#bool`; `x:real^3`] NS_PF_BST_LABEL_MEAN) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `n:num`; `k:num`;
                  `lab:num#(int#int#int)#bool`; `x:real^3`] NS_PF_BST_LABEL_MEAN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\p:real^(3,2)finite_sum.
           lift(ns_pf_bst_lt (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab k
                  (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                           (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))))`;
       `ns_pf_bst_fac (ns69_h c) n (ns_lband lab)`; `x:real^3`] NS_PF_BST_YMEAN_CMUL)) THEN
    ASM_REWRITE_TAC[SNDCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 2: drop to reals *)
  MATCH_MP_TAC(MESON[LIFT_DROP] `drop a = b ==> a = lift b`) THEN
  REWRITE_TAC[DROP_VSUM; o_DEF; DROP_CMUL] THEN
  (* 3: pair the signs *)
  W(MP_TAC o PART_MATCH (lhand o rand) NS_PF_BST_SUM_SIGNS o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pf_bst_near; IN_ELIM_THM; ns_lband; FST] THEN
    MESON_TAC[NS_PF_BST_LABEL_SIGN];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
  (* 4: each box gives eps_n T0star(x)_k times its squared cutoff *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `sum {lab | lab IN ns_pf_bst_near c g n /\ SND(SND lab)}
                  (\lab. (ns_beps (ns69_h c) n * ns_T0star c x$k) *
                         ns_lcut c g lab (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `lab:num#(int#int#int)#bool` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `l1:num` (X_CHOOSE_THEN `r:(int#int#int)#bool` SUBST_ALL_TAC)) THEN
    MP_TAC(ISPEC `r:(int#int#int)#bool` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:int#int#int` (X_CHOOSE_THEN `b1:bool` SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN ASM_REWRITE_TAC[FST; SND; ns_lband] THEN
    SUBGOAL_THEN `(l1,a1,T) IN ns_labels c g` ASSUME_TAC THENL
     [UNDISCH_TAC `(l1,a1,b1) IN ns_pf_bst_near c g n` THEN ASM_REWRITE_TAC[ns_pf_bst_near; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`ns69_h c`; `n:num`; `l1:num`; `x:real^3`] NS_PF_BST_XL_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `l1:num`; `a1:int#int#int`; `k:num`;
                  `ns_chart (ns69_h c) l1 (ns_unchart (ns69_h c) n x)`] NS_PF_BST_BOX) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `l1:num`; `x:real^3`; `k:num`] NS_PF_BST_T0STAR_BAND) THEN
    ASM_REWRITE_TAC[ns_pf_bst_fac] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* 5: the squared cutoffs sum to one where T0star does not vanish *)
  REWRITE_TAC[SUM_LMUL] THEN
  ASM_CASES_TAC `ns_T0star c x$k = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ns_T0star c x$k = &0)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_T0star c x = vec 0` (fun th -> REWRITE_TAC[th; VEC_COMPONENT]) THEN
    MATCH_MP_TAC NS_PF_BST_T0STAR_OFF THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `x:real^3`] NS_PF_BST_PART_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RID]);;

print_string "NS_PF_BSTRESS_COV_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: finitely many bands.  A family of a mean class               *)
(* that vanishes on the chart domain from some band m1 on is in every mean  *)
(* class (on the finitely many bands n0 <= n < m1 the factor                *)
(* eps_n^(alpha - beta) is bounded by its sum over 0 .. m1); hence a family *)
(* of some class that agrees from band m1 on with a family of class beta is *)
(* itself of class beta.                                                     *)
(* ========================================================================= *)

let NS_PF_BST_FINBAND_ARITH = prove
 (`!C0 Ea Eb Ed Kb T0 N0.
     &0 <= Eb /\ &0 <= Ed /\ Ed <= Kb /\ &0 <= T0 /\ Ea = Eb * Ed /\ N0 <= C0 * Ea * T0
     ==> N0 <= (abs C0 * Kb) * Eb * T0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `C0 * Ea * T0 <= abs C0 * Ea * T0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs C0 * Ea * T0 <= (abs C0 * Kb) * Eb * T0` ASSUME_TAC THENL
   [SUBGOAL_THEN `(abs C0 * Kb) * Eb * T0 - abs C0 * Ea * T0 = (abs C0 * Eb * T0) * (Kb - Ed)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (abs C0 * Eb * T0) * (Kb - Ed)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_BST_MCLS_FINBAND = prove
 (`!(c:ns69ctx) n0 m1 alpha beta (e:num->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha e /\
     (!n p. m1 <= n /\ p IN ns_ldom (ns69_h c) ==> e n p = vec 0)
     ==> ns_mcls c n0 beta e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_MDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THEN
  EXISTS_TAC `\n. if n < m1 then (e:num->real^(3,2)finite_sum->real^N) n else (\p. vec 0)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC] THEN
  UNDISCH_TAC `ns_mcls c n0 alpha (e:num->real^(3,2)finite_sum->real^N)` THEN
  REWRITE_TAC[ns_mcls] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                 (\n. ns_shelld c) (\n. ns_shellw c) alpha (e:num->real^(3,2)finite_sum->real^N)` THEN
  REWRITE_TAC[ns_wbound] THEN DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `b0:num` (LABEL_TAC "eb"))) THEN
  ABBREV_TAC `Kb = sum (0..m1) (\n. ns_beps (ns69_h c) n rpow (alpha - beta))` THEN
  SUBGOAL_THEN `!n. &0 <= ns_beps (ns69_h c) n rpow (alpha - beta)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Kb` ASSUME_TAC THENL
   [EXPAND_TAC "Kb" THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. n < m1 ==> ns_beps (ns69_h c) n rpow (alpha - beta) <= Kb` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Kb" THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum {n} (\n. ns_beps (ns69_h c) n rpow (alpha - beta))` THEN
    CONJ_TAC THENL [REWRITE_TAC[SUM_SING; REAL_LE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[FINITE_NUMSEG; SING_SUBSET; IN_NUMSEG] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`abs C0 * Kb`; `b0:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^(3,2)finite_sum`] THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= (ns_bS n * ns_shelld c x) pow b0 * ns_shellw c x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN
      SUBGOAL_THEN `&1 <= ns_bS n * ns_shelld c x` MP_TAC THENL [ASM_MESON_TAC[]; REAL_ARITH_TAC];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC NS_PF_BST_FINBAND_ARITH THEN
    MAP_EVERY EXISTS_TAC [`ns_beps (ns69_h c) n rpow alpha`; `ns_beps (ns69_h c) n rpow (alpha - beta)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      REMOVE_THEN "eb" (MP_TAC o SPECL [`n:num`; `x:real^(3,2)finite_sum`]) THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID; NORM_0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]]);;

let NS_PF_BST_MCLS_TAILEQ = prove
 (`!(c:ns69ctx) n0 m1 alpha beta (f:num->real^(3,2)finite_sum->real^N) f'.
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f /\ ns_mcls c n0 beta f' /\
     (!n p. m1 <= n /\ p IN ns_ldom (ns69_h c) ==> f n p = f' n p)
     ==> ns_mcls c n0 beta f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_mcls c n0 beta (\n p. (f':num->real^(3,2)finite_sum->real^N) n p + (f n p - f' n p))`
  MP_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_BST_MCLS_FINBAND THEN
    MAP_EVERY EXISTS_TAC [`m1:num`; `min alpha beta`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_MCLS_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN ASM_MESON_TAC[REAL_MIN_MIN];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_SUB_REFL]];
    REWRITE_TAC[VECTOR_ARITH `a + (b - a):real^N = b`; ETA_AX]]);;

print_string "NS_PF_BSTRESS_COV_F9_LOADED\n";;

(* ========================================================================= *)
(* Fragment f10: the covariance split.  The pre-state                        *)
(* covariance W_(1,k+1) is (COV_IDENTITY) the band-weighted label sum of     *)
(* Re(v_1 cnj v_(k+1)) over the harmonics, v = vamp = w0 + r; it splits into *)
(* the primary label sum (w0 w0, the lead) and two cross sums (w0 r, r v),   *)
(* each in M_(3/2 - kap) by COVCLASS_BILINEAR (w0 and v in W_(1/2) cut, r    *)
(* the curl remainder in W_(1 - kap) cut).                                    *)
(* ========================================================================= *)

let ns_pf_bst_bil = new_definition
 `ns_pf_bst_bil (c:ns69ctx) (g:ns69geo) (Hs:int->bool)
                (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
                (b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) n (p:real^(3,2)finite_sum) =
    sum (ns_labs_at c g (ns_cpoint (ns69_h c) n p (&0)) (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))
        (\lab. (ns_bQ n rpow ns_aexp (ns69_h c) * ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))) pow 2 *
               sum Hs (\m. Re(a lab m (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                               (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))) *
                             cnj(b lab m (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                                  (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))))))`;;

let NS_PF_BST_BIL_MCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (P:num#(int#int#int)#bool->real->real) (Hs:int->bool) alpha beta
    (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ FINITE Hs /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     (!m. m IN Hs ==> ns_wcls_cut c g P alpha (\lab. a lab m) /\ ns_wcls_cut c g P beta (\lab. b lab m))
     ==> ns_mcls c (ns69g_n0 g) (alpha + beta) (\n p. lift(ns_pf_bst_bil c g Hs a b n p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_bst_bil] THEN MATCH_MP_TAC NS_PF_COVCLASS_BILINEAR THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `P:num#(int#int#int)#bool->real->real`] THEN ASM_REWRITE_TAC[]);;

let NS_PF_BST_RE_SPLIT = prove
 (`!vi vj wi wj:complex.
     Re(vi * cnj vj) = Re(wi * cnj wj) + Re(wi * cnj(vj - wj)) + Re((vi - wi) * cnj vj)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM RE_ADD; CNJ_SUB] THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let NS_PF_BST_BIL_SPLIT = prove
 (`!(c:ns69ctx) (g:ns69geo) (Hs:int->bool)
    (v:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) v' w w' n (p:real^(3,2)finite_sum).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs
     ==> ns_pf_bst_bil c g Hs v v' n p =
         ns_pf_bst_bil c g Hs w w' n p +
         ns_pf_bst_bil c g Hs w (\lab m q. v' lab m q - w' lab m q) n p +
         ns_pf_bst_bil c g Hs (\lab m q. v lab m q - w lab m q) v' n p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_bst_bil] THEN
  ASM_SIMP_TAC[GSYM SUM_ADD; NS_PF_CORE_LABS_AT_FINITE] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_ACCEPT_TAC NS_PF_BST_RE_SPLIT);;

print_string "NS_PF_BSTRESS_COV_F10A_LOADED\n";;

(* The pre-state covariance W_(1,k+1) = lift(lead + cross terms) on ldom.     *)
let NS_PF_BST_COV_SPLIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n k (p:real^(3,2)finite_sum).
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ (k = 1 \/ k = 2) /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                   (\q:real^(3,2)finite_sum. vec 0:real^1) (\q:real^(3,2)finite_sum. vec 0:real^1) n 1 (k + 1) p =
         lift(ns_pf_bst_ps c g w0 n k p + (ns_pf_bst_bil c g ns_pf_si_hs (\lab m. w0 lab m 1) (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1) q - w0 lab m (k + 1) q) n p + ns_pf_bst_bil c g ns_pf_si_hs (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m 1 q - w0 lab m 1 q) (\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1)) n p))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP NS_PF_SI_GOOD_FACTS) THEN
  SUBGOAL_THEN `1 <= k + 1 /\ k + 1 <= 3` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `k = 1 \/ k = 2` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_si_hs`; `ns_pf_si_wpot c g us w0`;
                `\lab:num#(int#int#int)#bool (m:int) (p:real^(3,2)finite_sum). Cx(&0)`;
                `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
                `\p:real^(3,2)finite_sum. vec 0:real^1`; `n:num`; `p:real^(3,2)finite_sum`;
                `1`; `k + 1`] NS_PF_STATE_COV_IDENTITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_SI_HS_FACTS; LE_REFL; ARITH] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SI_PRE_REGULAR0 THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC_ALL NS_PF_SI_PRE_CNJ) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `ns_pf_bst_bil c g ns_pf_si_hs (\lab m. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m 1) (\lab m. w0 lab m (k + 1)) n p =
                ns_pf_bst_ps c g w0 n k p` (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[ns_pf_bst_bil; ns_pf_bst_ps; ns_pf_bst_fac] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[ns_pf_si_hs] THEN MATCH_MP_TAC NS_PF_BST_LT_EQ THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `us:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ns_pf_bst_bil c g ns_pf_si_hs (\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m 1) (\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1)) n p` THEN
  CONJ_TAC THENL [REWRITE_TAC[ns_pf_bst_bil]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_pf_si_hs`;
                           `\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m 1`; `\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1)`;
                           `\lab m. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m 1`; `\lab m. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m (k + 1)`;
                           `n:num`; `p:real^(3,2)finite_sum`] NS_PF_BST_BIL_SPLIT)) THEN
  ASM_REWRITE_TAC[NS_PF_SI_HS_FACTS] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* The primary amplitudes as cut families with the truncated envelope.      *)
let NS_PF_BST_W0_CUTP = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) m i.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ m IN ns_pf_si_hs /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_pf_core_ptr c g (ns_lenv c g us)) (&1 / &2) (\lab. w0 lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP NS_PF_SI_GOOD_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] (INST_TYPE [`:2`,`:N`] NS_PF_CORE_PTR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  ASM_CASES_TAC `m = &1 \/ m = --(&1:int)` THENL
   [MATCH_MP_TAC NS_PF_SI_W0_CUT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\lab. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i) = (\lab p. vec 0)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0] THEN REPEAT GEN_TAC THEN
    UNDISCH_TAC `ns_primary c g us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)` THEN REWRITE_TAC[ns_primary] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN(MP_TAC o SPECL [`x:num#(int#int#int)#bool`; `m:int`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM DE_MORGAN_THM]; SIMP_TAC[]];
    REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO]]);;

(* The curl remainders r = vamp - w0 as cut families in W_(1 - kap).          *)
let NS_PF_BST_R_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) m i.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ m IN ns_pf_si_hs /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_pf_core_ptr c g (ns_lenv c g us)) (&1 - ns_kap)
           (\lab q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i q - w0 lab m i q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP NS_PF_SI_GOOD_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] (INST_TYPE [`:2`,`:N`] NS_PF_CORE_PTR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  ASM_CASES_TAC `m = &1 \/ m = --(&1:int)` THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `m:int`; `i:num`] NS_PF_SI_VAMP_FAM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_SI_WCLS_CUT_EQ o CONJUNCT2) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `m:int`; `i:num`] NS_PF_SI_WPOT_CLS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\lab q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i q - (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i q) =
                (\lab q. vec 0)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0] THEN REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[NS_PF_SI_VAMP_ZERO] THEN
    UNDISCH_TAC `ns_primary c g us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)` THEN REWRITE_TAC[ns_primary] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN(MP_TAC o SPECL [`x:num#(int#int#int)#bool`; `m:int`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM DE_MORGAN_THM]; SIMP_TAC[COMPLEX_SUB_REFL]];
    REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO]]);;

(* The two cross terms are in M_(3/2 - kap).                                  *)
let NS_PF_BST_CROSS_MCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) k.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ (k = 1 \/ k = 2)
     ==> ns_mcls c (ns69g_n0 g) (&3 / &2 - ns_kap) (\n p. lift(ns_pf_bst_bil c g ns_pf_si_hs (\lab m. w0 lab m 1) (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1) q - w0 lab m (k + 1) q) n p + ns_pf_bst_bil c g ns_pf_si_hs (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m 1 q - w0 lab m 1 q) (\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1)) n p))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] (INST_TYPE [`:2`,`:N`] NS_PF_CORE_PTR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `1 <= k + 1 /\ k + 1 <= 3` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `k = 1 \/ k = 2` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&3 / &2 - ns_kap = &1 / &2 + (&1 - ns_kap)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC];
    SUBGOAL_THEN `&3 / &2 - ns_kap = (&1 - ns_kap) + &1 / &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC]] THEN
  MATCH_MP_TAC NS_PF_BST_BIL_MCLS THEN
  MAP_EVERY EXISTS_TAC [`us:real`; `ns_pf_core_ptr c g (ns_lenv c g us)`] THEN
  ASM_REWRITE_TAC[CONJUNCT1 NS_PF_SI_HS_FACTS] THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN CONJ_TAC THEN
  ASM_SIMP_TAC[NS_PF_BST_W0_CUTP; NS_PF_BST_R_CUT; NS_PF_SI_PRE_VAMP_CUT; LE_REFL; ARITH]);;

print_string "NS_PF_BSTRESS_COV_F10_LOADED\n";;

(* ========================================================================= *)
(* Fragment f11: the assembly.  On the bands n >= n0 + 2 the                 *)
(* torus mean of W_(1,k+1) minus eps_n T0star_k is the torus mean of the    *)
(* cross terms (lead identity); on all bands it is in M_1; the cross means  *)
(* are in M_(3/2 - kap); so (finitely many bands) the difference is in      *)
(* M_(3/2 - kap), a fortiori in M_(3/2 - 2 kap).  Eventually in the first   *)
(* band the context ns_pf_si_ctx0 holds (ns_pf_si_pre.ml).                   *)
(* ========================================================================= *)

let NS_PF_BST_LEAD_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n k (x:real^3).
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ (k = 1 \/ k = 2) /\
     ns69g_n0 g + 2 <= n /\ x IN ns_cdom (ns69_h c)
     ==> lift(drop(ns_ymean (ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (\q:real^(3,2)finite_sum. vec 0:real^1) (\q:real^(3,2)finite_sum. vec 0:real^1) n 1 (k + 1)) x) - ns_beps (ns69_h c) n * ns_T0star c x$k) =
         ns_ymean (\p. lift(ns_pf_bst_bil c g ns_pf_si_hs (\lab m. w0 lab m 1) (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1) q - w0 lab m (k + 1) q) n p + ns_pf_bst_bil c g ns_pf_si_hs (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m 1 q - w0 lab m 1 q) (\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1)) n p)) x`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP NS_PF_SI_GOOD_FACTS) THEN
  SUBGOAL_THEN `1 <= k + 1 /\ k + 1 <= 3` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `k = 1 \/ k = 2` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (\q:real^(3,2)finite_sum. vec 0:real^1) (\q:real^(3,2)finite_sum. vec 0:real^1) n 1 (k + 1))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `1`; `k + 1`] NS_PF_SI_PRE_COV) THEN
    ASM_REWRITE_TAC[LE_REFL; ARITH] THEN REWRITE_TAC[ns_mcls] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_pf_bst_bil c g ns_pf_si_hs (\lab m. w0 lab m 1) (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1) q - w0 lab m (k + 1) q) n p + ns_pf_bst_bil c g ns_pf_si_hs (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m 1 q - w0 lab m 1 q) (\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1)) n p))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `k:num`] NS_PF_BST_CROSS_MCLS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_mcls] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_ymean (\p. ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (\q:real^(3,2)finite_sum. vec 0:real^1) (\q:real^(3,2)finite_sum. vec 0:real^1) n 1 (k + 1) p - lift(ns_pf_bst_bil c g ns_pf_si_hs (\lab m. w0 lab m 1) (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1) q - w0 lab m (k + 1) q) n p + ns_pf_bst_bil c g ns_pf_si_hs (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m 1 q - w0 lab m 1 q) (\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1)) n p)) x =
                lift(ns_beps (ns69_h c) n * ns_T0star c x$k)` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ns_ymean (\p. lift(ns_pf_bst_ps c g (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n k p)) x` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_ymean] THEN MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `n:num`; `k:num`;
                    `pastecart (x:real^3) (y:real^2)`] NS_PF_BST_COV_SPLIT) THEN
      ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_ADD] THEN VECTOR_ARITH_TAC;
      MATCH_MP_TAC NS_PF_BST_PS_YMEAN THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (\q:real^(3,2)finite_sum. vec 0:real^1) (\q:real^(3,2)finite_sum. vec 0:real^1) n 1 (k + 1)`; `\p:real^(3,2)finite_sum. lift(ns_pf_bst_bil c g ns_pf_si_hs (\lab m. w0 lab m 1) (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1) q - w0 lab m (k + 1) q) n p + ns_pf_bst_bil c g ns_pf_si_hs (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m 1 q - w0 lab m 1 q) (\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1)) n p)`; `x:real^3`]
                          NS_PF_RADIAL_YMEAN_SUB)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`ns69_h c`; `\p:real^(3,2)finite_sum. lift(ns_pf_bst_bil c g ns_pf_si_hs (\lab m. w0 lab m 1) (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1) q - w0 lab m (k + 1) q) n p + ns_pf_bst_bil c g ns_pf_si_hs (\lab m q. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m 1 q - w0 lab m 1 q) (\lab m. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m (k + 1)) n p)`; `x:real^3`]
                    NS_PF_RADIAL_FIBRE_INTEGRABLE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LIFT_SUB; LIFT_DROP] THEN VECTOR_ARITH_TAC);;

(* The primary covariance cancellation (7.35)/(9.11).                        *)
let NS_PF_BSTRESS_COV_LEAD = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
    ==> ns_eventually_g g
          (\g'. !w0 k. ns_pf_cycle_good c g' us w0 /\ (k = 1 \/ k = 2)
                ==> ns_mcls c (ns69g_n0 g') (&3 / &2 - &2 * ns_kap)
                      (\n p. lift(drop(ns_ymean
                                         (ns_st_cov c g' us {&1:int, --(&1), &2, --(&2)}
                                            (\lab (m:int) i q.
                                               if m = &1 \/ m = --(&1)
                                               then ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) *
                                                                real_of_int m)
                                                               (ns_lnorm c g' us lab q) (\j. w0 lab m j q) i
                                               else Cx(&0))
                                            (\q:real^(3,2)finite_sum. vec 0:real^1)
                                            (\q:real^(3,2)finite_sum. vec 0:real^1) n 1 (k + 1))
                                         (fstcart p)) -
                                  ns_beps (ns69_h c) n * ns_T0star c (fstcart p)$k)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CYCLE_EVENTUALLY_MONO THEN
  EXISTS_TAC `\g':ns69geo. ns_pf_si_ctx0 c g' us` THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC NS_PF_SI_CTX0_EVENTUALLY THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `g':ns69geo` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `k:num`] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[GSYM ns_pf_si_hs] THEN
  SUBGOAL_THEN `(\lab (m:int) i q. if m = &1 \/ m = --(&1)
                                then ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                                (ns_lnorm c g' us lab q) (\j. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m j q) i
                                else Cx(&0)) = ns_pf_si_wpot c g' us w0` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_si_wpot]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP NS_PF_SI_GOOD_FACTS) THEN
  SUBGOAL_THEN `1 <= k + 1 /\ k + 1 <= 3` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `k = 1 \/ k = 2` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g'` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&3 / &2 - ns_kap` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_PF_BST_MCLS_TAILEQ THEN
  MAP_EVERY EXISTS_TAC [`ns69g_n0 g' + 2`; `&1`;
     `\n (p:real^(3,2)finite_sum). ns_ymean (\q. lift(ns_pf_bst_bil c g' ns_pf_si_hs (\lab m. w0 lab m 1) (\lab m q. ns_vamp c g' us (ns_pf_si_wpot c g' us w0) lab m (k + 1) q - w0 lab m (k + 1) q) n q + ns_pf_bst_bil c g' ns_pf_si_hs (\lab m q. ns_vamp c g' us (ns_pf_si_wpot c g' us w0) lab m 1 q - w0 lab m 1 q) (\lab m. ns_vamp c g' us (ns_pf_si_wpot c g' us w0) lab m (k + 1)) n q)) (fstcart p)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_MCLS_LSUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LDROP THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_YMEAN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_SI_PRE_COV THEN ASM_REWRITE_TAC[LE_REFL; ARITH];
      SUBGOAL_THEN `&1 = &0 + &1` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_MU_MCLS_LEPS THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_BST_T0_MCLS THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_PF_RADIAL_MCLS_YMEAN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_BST_CROSS_MCLS THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_BST_LEAD_EQ THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM]]);;

print_string "NS_PF_BSTRESS_COV_F11_LOADED\n";;

