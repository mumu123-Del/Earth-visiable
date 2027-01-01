(* ========================================================================= *)
(* Unit ns_pf_step3: Step 3 of Proposition 9.6, the temporal update by Lemma *)
(* 8.6, as NS_PF_STEP_3, on top of the core ns_pf_cycle_core.ml.             *)
(*                                                                           *)
(* Fragment f0: generic gluing.  A family of band-chart coefficients whose  *)
(* normalized values agree wherever two band charts n, m >= n0 contain the  *)
(* same lifted point is the family of band views of one global lifted       *)
(* field, which vanishes off the chart regions (in particular on the axis   *)
(* and off ns_creg).                                                         *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_pf_meanfix.ml";;
needs "src/ns_pf_torus.ml";;
needs "src/ns_pf_wavecurl.ml";;
needs "src/ns_pf_wave_int.ml";;
needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_state_covid.ml";;
needs "src/ns_pf_state_res.ml";;
needs "src/ns_pf_radial.ml";;
needs "src/ns_pf_covclass.ml";;
needs "src/ns_pf_step_tools.ml";;
needs "src/ns_pf_step_meanup.ml";;
needs "src/ns_pf_meanc_rows.ml";;
needs "src/ns_pf_mean_update.ml";;

prioritize_real();;

type_invention_error := true;;

(* The band-n chart map of the lifted global space and its inverse.         *)
let ns_pf_s3_chm = new_definition
 `ns_pf_s3_chm h n (P:real^(3,2)finite_sum) =
    pastecart (ns_chart h n (fstcart P)) (ns_Jpow (ns_clev h n) (sndcart P))`;;

let ns_pf_s3_unv = new_definition
 `ns_pf_s3_unv h n (p:real^(3,2)finite_sum) =
    pastecart (ns_unchart h n (fstcart p)) (ns_Jipow (ns_clev h n) (sndcart p))`;;

let NS_PF_S3_CHM_UNV = prove
 (`!h n p. ns_pf_s3_chm h n (ns_pf_s3_unv h n p) = p`,
  REWRITE_TAC[ns_pf_s3_chm; ns_pf_s3_unv; FSTCART_PASTECART; SNDCART_PASTECART;
              NS_PF_LABELS_UNCHART; NS_PF_LABELS_JPOW_JIPOW; PASTECART_FST_SND]);;

let NS_PF_S3_UNV_CHM = prove
 (`!h n P. ns_pf_s3_unv h n (ns_pf_s3_chm h n P) = P`,
  REWRITE_TAC[ns_pf_s3_chm; ns_pf_s3_unv; FSTCART_PASTECART; SNDCART_PASTECART;
              NS_PF_LABELS_UNCHART; NS_PF_SB_JIPOW_JPOW; PASTECART_FST_SND]);;

let NS_PF_S3_VIEW_UNV = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) p.
     ns_view h n a G p = ns_bQ n rpow a % G(ns_pf_s3_unv h n p)`,
  REWRITE_TAC[ns_view; ns_pf_s3_unv]);;

let NS_PF_S3_VIEW_CHM = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) P.
     ns_view h n a G (ns_pf_s3_chm h n P) = ns_bQ n rpow a % G P`,
  REWRITE_TAC[NS_PF_S3_VIEW_UNV; NS_PF_S3_UNV_CHM]);;

let NS_PF_S3_BQ_RPOW_NZ = prove
 (`!n a. ~(ns_bQ n rpow a = &0)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]);;

(* Band compatibility of a family of chart coefficients (normalization a).  *)
let ns_pf_s3_compat = new_definition
 `ns_pf_s3_compat (c:ns69ctx) n0 a (Fb:num->real^(3,2)finite_sum->real^N) <=>
    !n m P. n0 <= n /\ n0 <= m /\
            ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c) /\
            ns_pf_s3_chm (ns69_h c) m P IN ns_ldom (ns69_h c)
            ==> inv(ns_bQ n rpow a) % Fb n (ns_pf_s3_chm (ns69_h c) n P) =
                inv(ns_bQ m rpow a) % Fb m (ns_pf_s3_chm (ns69_h c) m P)`;;

(* The glued global field: read the field in some band chart containing P.  *)
let ns_pf_s3_glue = new_definition
 `ns_pf_s3_glue (c:ns69ctx) n0 a (Fb:num->real^(3,2)finite_sum->real^N) (P:real^(3,2)finite_sum) =
    if ?n. n0 <= n /\ ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c)
    then inv(ns_bQ (@n. n0 <= n /\ ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c)) rpow a) %
         Fb (@n. n0 <= n /\ ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c))
            (ns_pf_s3_chm (ns69_h c) (@n. n0 <= n /\ ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c)) P)
    else vec 0`;;

let NS_PF_S3_GLUE_AT = prove
 (`!(c:ns69ctx) n0 a (Fb:num->real^(3,2)finite_sum->real^N) n P.
     ns_pf_s3_compat c n0 a Fb /\ n0 <= n /\ ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c)
     ==> ns_pf_s3_glue c n0 a Fb P = inv(ns_bQ n rpow a) % Fb n (ns_pf_s3_chm (ns69_h c) n P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s3_compat] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cmp") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?n'. n0 <= n' /\ ns_pf_s3_chm (ns69_h c) n' P IN ns_ldom (ns69_h c)`
  (LABEL_TAC "ex") THENL [EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_s3_glue] THEN USE_THEN "ex" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ex" (MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC `m = @n'. n0 <= n' /\ ns_pf_s3_chm (ns69_h c) n' P IN ns_ldom (ns69_h c)` THEN
  STRIP_TAC THEN USE_THEN "cmp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_S3_GLUE_VIEW = prove
 (`!(c:ns69ctx) n0 a (Fb:num->real^(3,2)finite_sum->real^N) n p.
     ns_pf_s3_compat c n0 a Fb /\ n0 <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_view (ns69_h c) n a (ns_pf_s3_glue c n0 a Fb) p = Fb n p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_S3_VIEW_UNV] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `Fb:num->real^(3,2)finite_sum->real^N`; `n:num`;
                 `ns_pf_s3_unv (ns69_h c) n p`] NS_PF_S3_GLUE_AT) THEN
  ASM_REWRITE_TAC[NS_PF_S3_CHM_UNV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
  SIMP_TAC[REAL_MUL_RINV; NS_PF_S3_BQ_RPOW_NZ; VECTOR_MUL_LID]);;

let NS_PF_S3_GLUE_ZERO = prove
 (`!(c:ns69ctx) n0 a (Fb:num->real^(3,2)finite_sum->real^N) P.
     ~(?n. n0 <= n /\ ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c))
     ==> ns_pf_s3_glue c n0 a Fb P = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ns_pf_s3_glue]);;

(* No band chart contains a point of the axis.                              *)
let NS_PF_S3_CHM_AXIS = prove
 (`!h n P. (fstcart P)$1 = &0 ==> ~(ns_pf_s3_chm h n P IN ns_ldom h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pf_s3_chm; ns_ldom; ns_cdom; IN_ELIM_THM; FSTCART_PASTECART; ns_chart; VECTOR_3] THEN
  ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_LT_REFL]);;

let NS_PF_S3_GLUE_AXIS = prove
 (`!(c:ns69ctx) n0 a (Fb:num->real^(3,2)finite_sum->real^N) P.
     (fstcart P)$1 = &0 ==> ns_pf_s3_glue c n0 a Fb P = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S3_GLUE_ZERO THEN
  ASM_MESON_TAC[NS_PF_S3_CHM_AXIS]);;

(* A band chart (n >= n0) only contains points of the chart region creg.    *)
let NS_PF_S3_CHM_CREG = prove
 (`!(c:ns69ctx) (g:ns69geo) n P.
     ns69_fixed c /\ ns69g_n0 g <= n /\ ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c)
     ==> P IN ns_creg c g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c)` THEN
  REWRITE_TAC[ns_pf_s3_chm; ns_ldom; ns_cdom; ns_creg; IN_ELIM_THM; FSTCART_PASTECART; ns_qs;
              ns_chart; VECTOR_3] THEN
  ABBREV_TAC `Q = ns_bQ n` THEN ABBREV_TAC `X = fstcart (P:real^(3,2)finite_sum)` THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL [EXPAND_TAC "Q" THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt Q /\ &0 < Q rpow ns_dexp (ns69_h c)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; RPOW_POS_LT]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `Q rpow ns_dexp (ns69_h c) * (X:real^3)$2 / Q rpow ns_dexp (ns69_h c) = X$2 /\
                Q * (&1 - (X:real^3)$3) / Q = &1 - X$3` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `Q:real`; `(X:real^3)$2 / Q rpow ns_dexp (ns69_h c)`;
                `(&1 - (X:real^3)$3) / Q`] NS_PF_MEANFIX_Q_SIM) THEN
  ASM_REWRITE_TAC[GSYM ns_dexp] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `Q <= ns_bQ (ns69g_n0 g)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[ns_bQ] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    SIMP_TAC[REAL_POW_LT; REAL_ARITH `&0 < &2`] THEN MATCH_MP_TAC REAL_POW_MONO THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `&0 < (X:real^3)$1 / sqrt Q` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LZERO];
    UNDISCH_TAC `&0 < (&1 - (X:real^3)$3) / Q` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LZERO] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `Q * ns_q (ns69_h c) ((X:real^3)$2 / Q rpow ns_dexp (ns69_h c)) ((&1 - X$3) / Q) < Q * &4`
    MP_TAC THENL [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]]);;

let NS_PF_S3_GLUE_CREG = prove
 (`!(c:ns69ctx) (g:ns69geo) a (Fb:num->real^(3,2)finite_sum->real^N) P.
     ns69_fixed c /\ ~(P IN ns_creg c g)
     ==> ns_pf_s3_glue c (ns69g_n0 g) a Fb P = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S3_GLUE_ZERO THEN
  ASM_MESON_TAC[NS_PF_S3_CHM_CREG]);;

print_string "NS_PF_STEP3_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: band compatibility of the Lemma 8.6 temporal inverse.        *)
(* If the source E_n is the band view (normalization 2A + 1/2) of one global *)
(* field Eg, then for a lifted point P read in band n the function          *)
(*   W_n(Y) = Q_n^(-A) u_n(chart_n X, Jg^(clev n) Y)                         *)
(* is the smooth Z^2-periodic zero-mean solution of v_t . grad W = -Eg0(X,.) *)
(* (Eg0 the Y-zero-mean part), the same equation for every band: since       *)
(* Jg v_t = Tg v_t, c_n = Tg^clev Q^(1+h) and Q^(A + 1 + h) = Q^(2A + 1/2),  *)
(* and the Haar mean is Jg-invariant (NS_PF_TORUS_JPOW_HAAR).  Uniqueness    *)
(* (NS_TI_UNIQUE) makes the normalized values of u_n band independent.      *)
(* ========================================================================= *)

(* The v_t-derivative on the torus is the Frechet derivative along v_t.     *)
let NS_PF_S3_VT_FD = prove
 (`!(f:real^2->real^N) y.
     f differentiable (at y)
     ==> ns_vt$1 % partial_derivative 1 f y + ns_vt$2 % partial_derivative 2 f y =
         frechet_derivative f (at y) ns_vt`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  SUBGOAL_THEN `ns_vt = ns_vt$1 % basis 1 + ns_vt$2 % basis 2:real^2`
  (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]]);;

(* Chain rule for a linear change of the torus variable.                    *)
let NS_PF_S3_VT_LINEAR = prove
 (`!(f:real^2->real^N) (L:real^2->real^2) y.
     linear L /\ f differentiable (at (L y))
     ==> ns_vt$1 % partial_derivative 1 (\y. f(L y)) y + ns_vt$2 % partial_derivative 2 (\y. f(L y)) y =
         frechet_derivative f (at (L y)) (L ns_vt)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\y. (f:real^2->real^N)((L:real^2->real^2) y)) has_derivative
                 (frechet_derivative f (at (L y)) o L)) (at (y:real^2))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\y. (f:real^2->real^N)((L:real^2->real^2) y)) = f o L` SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\y. (f:real^2->real^N)((L:real^2->real^2) y)) differentiable (at (y:real^2))` ASSUME_TAC THENL
   [REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_S3_VT_FD] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN REWRITE_TAC[o_THM]);;

(* The same for Jg^k: the eigenvector v_t contributes the factor Tg^k.      *)
let NS_PF_S3_VT_JPOW = prove
 (`!(f:real^2->real^N) k y.
     f differentiable (at (ns_Jpow k y))
     ==> ns_vt$1 % partial_derivative 1 (\y. f(ns_Jpow k y)) y +
         ns_vt$2 % partial_derivative 2 (\y. f(ns_Jpow k y)) y =
         ns_Tg pow k % (ns_vt$1 % partial_derivative 1 f (ns_Jpow k y) +
                        ns_vt$2 % partial_derivative 2 f (ns_Jpow k y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^N`; `ns_Jpow k`; `y:real^2`] NS_PF_S3_VT_LINEAR) THEN
  ASM_REWRITE_TAC[NS_PF_TORUS_JPOW_LINEAR] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NS_PF_S3_VT_FD; NS_PF_LABELS_JPOW_EIGEN] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL (MATCH_MP LINEAR_FRECHET_DERIVATIVE th)]));;

(* Fibres of chart fields over a chart point.                               *)
let NS_PF_S3_FIBRE_SMOOTH = prove
 (`!h (f:real^(3,2)finite_sum->real^N) x.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) f /\ x IN ns_cdom h
     ==> smooth_map_on (:real^2) (\y. f(pastecart x y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. (f:real^(3,2)finite_sum->real^N)(pastecart x y)) = f o (\y. pastecart x y)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ldom h` THEN
  ASM_SIMP_TAC[OPEN_UNIV; NS_PF_CLASSES_OPEN_LDOM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
    REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID]]);;

let NS_PF_S3_FIBRE_PER = prove
 (`!h (f:real^(3,2)finite_sum->real^N) x.
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> f(ns_tshift a p) = f p) /\ x IN ns_cdom h
     ==> ns_ti_per (\y. f(pastecart x y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ti_per] THEN
  MAP_EVERY X_GEN_TAC [`y:real^2`; `a:real^2`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (x:real^3) (y:real^2)`; `a:real^2`]) THEN
  ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; ns_tshift; SNDCART_PASTECART]);;

let NS_PF_S3_FIBRE_DIFF = prove
 (`!h (f:real^(3,2)finite_sum->real^N) x y.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) f /\ x IN ns_cdom h
     ==> f differentiable (at (pastecart x y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `ns_ldom h` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]);;

(* The torus mean of a band view is the normalized global torus mean.       *)
let NS_PF_S3_YMEAN_VIEW = prove
 (`!h n a (E0:real^(3,2)finite_sum->real^N) (Eg:real^(3,2)finite_sum->real^N) X.
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (ns_ldom h) E0 /\
     (!p b. p IN ns_ldom h /\ ns_zvec b ==> E0(ns_tshift b p) = E0 p) /\
     (!p. p IN ns_ldom h ==> E0 p = ns_view h n a Eg p) /\
     ns_chart h n X IN ns_cdom h
     ==> ns_ymean E0 (ns_chart h n X) = ns_bQ n rpow a % ns_ymean Eg X`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "per") (CONJUNCTS_THEN2 (LABEL_TAC "vw") ASSUME_TAC))))) THEN
  SUBGOAL_THEN `!y. (E0:real^(3,2)finite_sum->real^N)(pastecart (ns_chart h n X) y) =
                    ns_bQ n rpow a % Eg(pastecart X (ns_Jipow (ns_clev h n) y))` (LABEL_TAC "ev") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `pastecart (ns_chart h n X) (y:real^2) IN ns_ldom h` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
    USE_THEN "vw" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_LABELS_UNCHART];
    ALL_TAC] THEN
  ABBREV_TAC `ff = \y. (Eg:real^(3,2)finite_sum->real^N)(pastecart X (ns_Jipow (ns_clev h n) y))` THEN
  SUBGOAL_THEN `ff = (\y. inv(ns_bQ n rpow a) % (E0:real^(3,2)finite_sum->real^N)(pastecart (ns_chart h n X) y))`
  (LABEL_TAC "ff") THENL
   [EXPAND_TAC "ff" THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC] THEN SIMP_TAC[REAL_MUL_LINV; NS_PF_S3_BQ_RPOW_NZ; VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ff:real^2->real^N) continuous_on (:real^2)` ASSUME_TAC THENL
   [USE_THEN "ff" SUBST1_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC NS_PF_S3_FIBRE_SMOOTH THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y b. ns_zvec b ==> (ff:real^2->real^N)(y + b) = ff y` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:real^2`; `b:real^2`] THEN DISCH_TAC THEN
    USE_THEN "ff" SUBST1_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `pastecart (ns_chart h n X) (y + b:real^2) = ns_tshift b (pastecart (ns_chart h n X) y)`
    SUBST1_TAC THENL [REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    USE_THEN "per" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
    ALL_TAC] THEN
  REWRITE_TAC[ns_ymean] THEN
  SUBGOAL_THEN `(\y. (E0:real^(3,2)finite_sum->real^N)(pastecart (ns_chart h n X) y)) =
                (\y. ns_bQ n rpow a % ff y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "ff" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ff:real^2->real^N) integrable_on interval[vec 0,vec 1]` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^2)` THEN ASM_REWRITE_TAC[SUBSET_UNIV]; ALL_TAC] THEN
  REMOVE_THEN "ff" (K ALL_TAC) THEN REMOVE_THEN "ev" (K ALL_TAC) THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ns_clev h n`; `ff:real^2->real^N`] NS_PF_TORUS_JPOW_HAAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXPAND_TAC "ff" THEN REWRITE_TAC[NS_PF_SB_JIPOW_JPOW]);;


(* The normalized fibre W_n of a band family u along the lifted point (X,.). *)
let ns_pf_s3_wfib = new_definition
 `ns_pf_s3_wfib (c:ns69ctx) n (u:num->real^(3,2)finite_sum->real^N) (X:real^3) =
    \Y:real^2. inv(ns_bQ n rpow ns_aexp (ns69_h c)) %
               u n (pastecart (ns_chart (ns69_h c) n X) (ns_Jpow (ns_clev (ns69_h c) n) Y))`;;

let NS_PF_S3_WFIB_CHM = prove
 (`!(c:ns69ctx) n (u:num->real^(3,2)finite_sum->real^N) P.
     ns_pf_s3_wfib c n u (fstcart P) (sndcart P) =
     inv(ns_bQ n rpow ns_aexp (ns69_h c)) % u n (ns_pf_s3_chm (ns69_h c) n P)`,
  REWRITE_TAC[ns_pf_s3_wfib; ns_pf_s3_chm]);;

(* The scalar identity behind the band independence of the update.          *)
let NS_PF_S3_TINV_SCALAR = prove
 (`!h n. inv(ns_bQ n rpow ns_aexp h) * ns_Tg pow ns_clev h n * --inv(ns_cfac h n) *
         ns_bQ n rpow (&2 * ns_aexp h + &1 / &2) = --(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cfac] THEN
  SUBGOAL_THEN `ns_bQ n rpow (&2 * ns_aexp h + &1 / &2) = ns_bQ n rpow ns_aexp h * ns_bQ n rpow (&1 + h)`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM RPOW_ADD; NS_PF_LABELS_BQ_POS] THEN AP_TERM_TAC THEN REWRITE_TAC[ns_aexp] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_Tg pow ns_clev h n = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_NZ THEN REWRITE_TAC[ns_Tg] THEN MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `ns_aexp h`] NS_PF_S3_BQ_RPOW_NZ) THEN
  MP_TAC(SPECL [`n:num`; `&1 + h`] NS_PF_S3_BQ_RPOW_NZ) THEN
  UNDISCH_TAC `~(ns_Tg pow ns_clev h n = &0)` THEN CONV_TAC REAL_FIELD);;

(* The four properties of W_n: smooth, periodic, zero mean, and the torus   *)
(* equation v_t . grad W = -(Eg - <Eg>)(X, .), the same for every band.     *)
let NS_PF_S3_TINV_W = prove
 (`!(c:ns69ctx) n0 alpha (u:num->real^(3,2)finite_sum->real^N) (E:num->real^(3,2)finite_sum->real^N) Eg n X.
     ns69_fixed c /\ ns_mcls c n0 alpha u /\ ns_mcls c n0 alpha E /\
     (!x. ns_ymean (u n) x = vec 0) /\
     (!p. p IN ns_ldom (ns69_h c)
          ==> ns_tdir ns_vt (u n) p = --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p) /\
     (!p. p IN ns_ldom (ns69_h c)
          ==> E n p = ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2) Eg p) /\
     n0 <= n /\ ns_chart (ns69_h c) n X IN ns_cdom (ns69_h c)
     ==> smooth_map_on (:real^2) (ns_pf_s3_wfib c n u X) /\
         ns_ti_per (ns_pf_s3_wfib c n u X) /\
         integral (interval[vec 0,vec 1]) (ns_pf_s3_wfib c n u X) = vec 0 /\
         (!Y. ns_vt$1 % partial_derivative 1 (ns_pf_s3_wfib c n u X) Y +
              ns_vt$2 % partial_derivative 2 (ns_pf_s3_wfib c n u X) Y =
              --(Eg(pastecart X Y) - ns_ymean Eg X))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "u") (CONJUNCTS_THEN2 (LABEL_TAC "E")
   (CONJUNCTS_THEN2 (LABEL_TAC "um") (CONJUNCTS_THEN2 (LABEL_TAC "ut") (CONJUNCTS_THEN2 (LABEL_TAC "Ev")
   STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  USE_THEN "u" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num` o CONJUNCT1 o REWRITE_RULE[ns_mcls]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "us") (CONJUNCTS_THEN2 (LABEL_TAC "up") (K ALL_TAC))) THEN
  USE_THEN "E" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num` o CONJUNCT1 o REWRITE_RULE[ns_mcls]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Es") (CONJUNCTS_THEN2 (LABEL_TAC "Ep") (K ALL_TAC))) THEN
  REWRITE_TAC[ns_pf_s3_wfib] THEN
  ABBREV_TAC `U = \y. (u:num->real^(3,2)finite_sum->real^N) n (pastecart (ns_chart (ns69_h c) n X) y)` THEN
  SUBGOAL_THEN `!y. (u:num->real^(3,2)finite_sum->real^N) n (pastecart (ns_chart (ns69_h c) n X) y) = U y`
  (fun th -> REWRITE_TAC[th]) THENL [EXPAND_TAC "U" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (U:real^2->real^N)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC NS_PF_S3_FIBRE_SMOOTH THEN EXISTS_TAC `ns69_h c` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "us" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_ti_per (U:real^2->real^N)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC NS_PF_S3_FIBRE_PER THEN EXISTS_TAC `ns69_h c` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "up" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `integral (interval[vec 0,vec 1]) (U:real^2->real^N) = vec 0` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN USE_THEN "um" (MP_TAC o SPEC `ns_chart (ns69_h c) n X`) THEN
    REWRITE_TAC[ns_ymean];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. (U:real^2->real^N) differentiable (at y)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:real^2->real^N) continuous_on (:real^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\Y. (U:real^2->real^N)(ns_Jpow (ns_clev (ns69_h c) n) Y))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\Y. (U:real^2->real^N)(ns_Jpow (ns_clev (ns69_h c) n) Y)) = U o ns_Jpow (ns_clev (ns69_h c) n)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^2)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_CORE_SM_LINEAR; NS_PF_TORUS_JPOW_LINEAR];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[OPEN_UNIV];
    UNDISCH_TAC `ns_ti_per (U:real^2->real^N)` THEN
    REWRITE_TAC[ns_ti_per; NS_PF_LABELS_JPOW_ADD] THEN MESON_TAC[NS_PF_TORUS_ZVEC_JPOW];
    SUBGOAL_THEN `(\Y. (U:real^2->real^N)(ns_Jpow (ns_clev (ns69_h c) n) Y)) integrable_on interval[vec 0,vec 1]`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL] THEN
    MP_TAC(ISPECL [`ns_clev (ns69_h c) n`; `U:real^2->real^N`] NS_PF_TORUS_JPOW_HAAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM ns_ti_per]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[VECTOR_MUL_RZERO];
    ALL_TAC] THEN
  X_GEN_TAC `Y:real^2` THEN
  SUBGOAL_THEN `(\Y. (U:real^2->real^N)(ns_Jpow (ns_clev (ns69_h c) n) Y)) differentiable (at Y)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL] THEN
  REWRITE_TAC[VECTOR_ARITH `v1 % (a % x:real^N) + v2 % (a % y) = a % (v1 % x + v2 % y)`] THEN
  ASM_SIMP_TAC[NS_PF_S3_VT_JPOW] THEN
  ABBREV_TAC `y = ns_Jpow (ns_clev (ns69_h c) n) Y` THEN
  SUBGOAL_THEN `ns_vt$1 % partial_derivative 1 (U:real^2->real^N) y + ns_vt$2 % partial_derivative 2 U y =
                ns_tdir ns_vt ((u:num->real^(3,2)finite_sum->real^N) n) (pastecart (ns_chart (ns69_h c) n X) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_tdir] THEN
    MP_TAC(ISPECL [`(u:num->real^(3,2)finite_sum->real^N) n`; `ns_chart (ns69_h c) n X`; `y:real^2`]
           NS_TI_PD_SLOT) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC NS_PF_S3_FIBRE_DIFF THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "us" ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN EXPAND_TAC "U" THEN
    DISCH_THEN(fun th -> SIMP_TAC[th; ARITH]);
    ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (ns_chart (ns69_h c) n X) (y:real^2) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  USE_THEN "ut" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[ns_yzero; FSTCART_PASTECART] THEN
  USE_THEN "Ev" (fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                 `(E:num->real^(3,2)finite_sum->real^N) n`; `Eg:real^(3,2)finite_sum->real^N`; `X:real^3`]
         NS_PF_S3_YMEAN_VIEW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "Es" ACCEPT_TAC; USE_THEN "Ep" ACCEPT_TAC; USE_THEN "Ev" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "y" THEN
  REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_LABELS_UNCHART; NS_PF_SB_JIPOW_JPOW] THEN
  REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB; VECTOR_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_ARITH `a * b * c * d = a * b * c * d`] THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_S3_TINV_SCALAR) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LNEG; VECTOR_MUL_LID]);;


(* Band compatibility from the torus characterization of the fibres.       *)
let NS_PF_S3_COMPAT_FROM_W = prove
 (`!(c:ns69ctx) n0 (u:num->real^(3,2)finite_sum->real^N) (gX:real^3->real^2->real^N).
     (!n X. n0 <= n /\ ns_chart (ns69_h c) n X IN ns_cdom (ns69_h c)
            ==> smooth_map_on (:real^2) (ns_pf_s3_wfib c n u X) /\
                ns_ti_per (ns_pf_s3_wfib c n u X) /\
                integral (interval[vec 0,vec 1]) (ns_pf_s3_wfib c n u X) = vec 0 /\
                (!Y. ns_vt$1 % partial_derivative 1 (ns_pf_s3_wfib c n u X) Y +
                     ns_vt$2 % partial_derivative 2 (ns_pf_s3_wfib c n u X) Y = gX X Y))
     ==> ns_pf_s3_compat c n0 (ns_aexp (ns69_h c)) u`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "w") THEN REWRITE_TAC[ns_pf_s3_compat] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `m:num`; `P:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_chart (ns69_h c) n (fstcart (P:real^(3,2)finite_sum)) IN ns_cdom (ns69_h c) /\
                ns_chart (ns69_h c) m (fstcart (P:real^(3,2)finite_sum)) IN ns_cdom (ns69_h c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_s3_chm (ns69_h c) n P IN ns_ldom (ns69_h c)` THEN
    UNDISCH_TAC `ns_pf_s3_chm (ns69_h c) m P IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_pf_s3_chm; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "w" (fun th -> MP_TAC(SPECL [`n:num`; `fstcart (P:real^(3,2)finite_sum)`] th) THEN
                             MP_TAC(SPECL [`m:num`; `fstcart (P:real^(3,2)finite_sum)`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM NS_PF_S3_WFIB_CHM] THEN AP_THM_TAC THEN
  MATCH_MP_TAC NS_TI_UNIQUE THEN EXISTS_TAC `(gX:real^3->real^2->real^N) (fstcart (P:real^(3,2)finite_sum))` THEN
  ASM_REWRITE_TAC[]);;

(* The Lemma 8.6 update of a band-view source is band compatible.          *)
let NS_PF_S3_TINV_COMPAT = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (E:num->real^(3,2)finite_sum->real^1) (Eg:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_mcls c (ns69g_n0 g) alpha E /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> E n p = ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2) Eg p)
     ==> ns_pf_s3_compat c (ns69g_n0 g) (ns_aexp (ns69_h c))
           (\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                             then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p else vec 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `E:num->real^(3,2)finite_sum->real^1`] NS_LEMMA_8_6) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uc") (CONJUNCTS_THEN2 (LABEL_TAC "um") (LABEL_TAC "ut"))) THEN
  MATCH_MP_TAC NS_PF_S3_COMPAT_FROM_W THEN
  EXISTS_TAC `\(X:real^3) (Y:real^2). --((Eg:real^(3,2)finite_sum->real^1)(pastecart X Y) - ns_ymean Eg X)` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `X:real^3`] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_S3_TINV_W THEN
  MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `alpha:real`; `E:num->real^(3,2)finite_sum->real^1`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "um" (fun th -> ASM_SIMP_TAC[th]);
    USE_THEN "ut" (fun th -> ASM_SIMP_TAC[th]);
    ASM_SIMP_TAC[]]);;

print_string "NS_PF_STEP3_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the increments of Step 3.  The Lemma 8.6 outputs u_n of a    *)
(* band-view source, glued into one global field (the azimuthal increment   *)
(* dv and the prescribed axial increment gamma_d), and the stream potential *)
(* dPsi = T_1 gamma_d as a global field (NS_PF_RANKUPD_TE_VIEW).             *)
(* ========================================================================= *)

(* The Lemma 8.6 update of a band-view source as a global field.            *)
let NS_PF_S3_L86_GLUE = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (E:num->real^(3,2)finite_sum->real^1) (Eg:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_mcls c (ns69g_n0 g) alpha E /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> E n p = ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2) Eg p)
     ==> ns_mcls c (ns69g_n0 g) alpha
           (\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                             then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p else vec 0)) /\
         (!n x. ns69g_n0 g <= n
                ==> ns_ymean (ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                           then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p
                                           else vec 0)) x = vec 0) /\
         (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                ==> ns_tdir ns_vt (ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                                then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p
                                                else vec 0)) p =
                    --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p) /\
         (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c))
                      (ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c))
                         (\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                           then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p
                                           else vec 0))) p =
                    ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                 then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p else vec 0) p) /\
         ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha
           (ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c))
              (\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p else vec 0))) /\
         (!P. (fstcart P)$1 = &0
              ==> ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c))
                    (\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                      then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p else vec 0)) P =
                  vec 0) /\
         (!P. ~(P IN ns_creg c g)
              ==> ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c))
                    (\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                      then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p else vec 0)) P =
                  vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
    UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup; ns_geo_base; ns_slot_system] THEN
    SIMP_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `E:num->real^(3,2)finite_sum->real^1`] NS_LEMMA_8_6) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `E:num->real^(3,2)finite_sum->real^1`; `Eg:real^(3,2)finite_sum->real^1`]
         NS_PF_S3_TINV_COMPAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c))
                (ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c))
                   (\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                     then --(inv(ns_cfac (ns69_h c) n)) %
                                          ns_yzero ((E:num->real^(3,2)finite_sum->real^1) n) p
                                     else vec 0))) p =
              ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                           then --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p else vec 0) p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c)`;
                   `\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                     then --(inv(ns_cfac (ns69_h c) n)) %
                                          ns_yzero ((E:num->real^(3,2)finite_sum->real^1) n) p
                                     else vec 0)`; `n:num`; `p:real^(3,2)finite_sum`]
           NS_PF_S3_GLUE_VIEW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_Mcls] THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                                 then --(inv(ns_cfac (ns69_h c) n)) %
                                      ns_yzero ((E:num->real^(3,2)finite_sum->real^1) n) p
                                 else vec 0)` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[NS_PF_S3_GLUE_AXIS];
    ASM_SIMP_TAC[NS_PF_S3_GLUE_CREG]]);;

(* The tangential mean residuals of a regular state are band views.        *)
let NS_PF_S3_MRES_VIEW_K = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm k.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> !n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
               ==> lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$k) =
                   ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2)
                     (\P. lift((ns_pfru_gm (ns_st_res c g us Hs wpot wpr Psi vth pm) P)$k)) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
         NS_PF_RANKUPD_MRES_VIEW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_view; VECTOR_MUL_COMPONENT; LIFT_CMUL]);;


(* The chart operators only read the field near the point.                  *)
let NS_PF_S3_COPS_LOCAL = prove
 (`!h n s (f:real^(3,2)finite_sum->real^N) f' p.
     open s /\ p IN s /\ (!q. q IN s ==> f q = f' q)
     ==> ns_cop_t h n f p = ns_cop_t h n f' p /\ ns_cop_r h n f p = ns_cop_r h n f' p /\
         ns_cop_z h n f p = ns_cop_z h n f' p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^(3,2)finite_sum->real^N) p = partial_derivative i f' p`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ns_cop_t; ns_cop_r; ns_cop_z; ns_tdir]]);;

(* A field with zero torus means has zero radial moments.                   *)
let NS_PF_S3_RMOM_YMEAN0 = prove
 (`!e (f:real^(3,2)finite_sum->real^1) y. (!x. ns_ymean f x = vec 0) ==> ns_rmom e f y = &0`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_rmom; DROP_VEC; REAL_MUL_RZERO; REAL_INTEGRAL_0]);;

(* The stream potential T_1 gamma_d of a band-view axial target, globally.  *)
let NS_PF_S3_DPSI = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (gd:num->real^(3,2)finite_sum->real^1) (G:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\ ns_mcls c (ns69g_n0 g) alpha gd /\
     (!n x. ns69g_n0 g <= n ==> ns_ymean (gd n) x = vec 0) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c)) G p = gd n p)
     ==> (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                      (\P. if P IN ns_creg c g then ns_pfru_te c g 1 G P else vec 0) p =
                    ns_streampot c g n (gd n) p) /\
         (!P. (fstcart P)$1 = &0 ==> (\P. if P IN ns_creg c g then ns_pfru_te c g 1 G P else vec 0) P = vec 0) /\
         (!P. ~(P IN ns_creg c g) ==> (\P. if P IN ns_creg c g then ns_pfru_te c g 1 G P else vec 0) P = vec 0) /\
         ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) alpha
           (\P. if P IN ns_creg c g then ns_pfru_te c g 1 G P else vec 0) /\
         ns_mcls c (ns69g_n0 g) (alpha + &1)
           (\n p. --(ns_cop_z (ns69_h c) n
                       (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                          (\P. if P IN ns_creg c g then ns_pfru_te c g 1 G P else vec 0)) p)) /\
         ns_mcls c (ns69g_n0 g) alpha
           (\n p. ns_cop_r (ns69_h c) n
                    (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                       (\P. if P IN ns_creg c g then ns_pfru_te c g 1 G P else vec 0)) p +
                  inv((fstcart p)$1) %
                  ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                    (\P. if P IN ns_creg c g then ns_pfru_te c g 1 G P else vec 0) p) /\
         (!n x. ns69g_n0 g <= n /\ x IN ns_cdom (ns69_h c)
                ==> ns_ymean (\p. ns_cop_r (ns69_h c) n
                                    (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                                       (\P. if P IN ns_creg c g then ns_pfru_te c g 1 G P else vec 0)) p +
                                  inv((fstcart p)$1) %
                                  ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                                    (\P. if P IN ns_creg c g then ns_pfru_te c g 1 G P else vec 0) p) x =
                    vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 4 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
    UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup; ns_geo_base; ns_slot_system] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g /\ open(ns_ldom (ns69_h c))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `dPsi = \P. if P IN ns_creg c g then ns_pfru_te c g 1 (G:real^(3,2)finite_sum->real^1) P else vec 0` THEN
  (* the views of dPsi are the band stream potentials *)
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p =
              ns_streampot c g n ((gd:num->real^(3,2)finite_sum->real^1) n) p`
  (LABEL_TAC "vw") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_streampot] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `1`; `ns_aexp (ns69_h c)`;
                   `G:real^(3,2)finite_sum->real^1`; `gd:num->real^(3,2)finite_sum->real^1`]
           NS_PF_RANKUPD_TE_VIEW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC NS_PF_RANKUPD_MCLS_BF THEN MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `alpha:real`] THEN
        ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th])] THEN
    EXPAND_TAC "dPsi" THEN REWRITE_TAC[NS_PF_S3_VIEW_UNV] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `ns_pf_s3_unv (ns69_h c) n p IN ns_creg c g` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC NS_PF_S3_CHM_CREG THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[NS_PF_S3_CHM_UNV];
    ALL_TAC] THEN
  (* Proposition 8.3 (ii) for the axial target *)
  MP_TAC(CONJUNCT2 NS_PROP_8_3) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                             `gd:num->real^(3,2)finite_sum->real^1`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S3_RMOM_YMEAN0 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  (* local equalities of the operators *)
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p =
              ns_cop_z (ns69_h c) n (ns_streampot c g n ((gd:num->real^(3,2)finite_sum->real^1) n)) p /\
              ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p =
              ns_cop_r (ns69_h c) n (ns_streampot c g n (gd n)) p`
  (LABEL_TAC "ops") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_ldom (ns69_h c)`;
                   `ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)`;
                   `ns_streampot c g n ((gd:num->real^(3,2)finite_sum->real^1) n)`; `p:real^(3,2)finite_sum`]
           NS_PF_S3_COPS_LOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN USE_THEN "vw" MATCH_MP_TAC THEN
                    ASM_REWRITE_TAC[];
                    SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "vw" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "dPsi" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN UNDISCH_TAC `P IN ns_creg c g` THEN
    ASM_REWRITE_TAC[ns_creg; IN_ELIM_THM; REAL_LT_REFL];
    GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "dPsi" THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_Mcls] THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n. ns_streampot c g n ((gd:num->real^(3,2)finite_sum->real^1) n)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN USE_THEN "vw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n p. --(ns_cop_z (ns69_h c) n (ns_streampot c g n ((gd:num->real^(3,2)finite_sum->real^1) n)) p)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    USE_THEN "ops" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n p. ns_cop_r (ns69_h c) n (ns_streampot c g n ((gd:num->real^(3,2)finite_sum->real^1) n)) p +
                      inv((fstcart p)$1) % ns_streampot c g n (gd n) p` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "ops" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
    USE_THEN "vw" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ns_ymean (\p. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
                    inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) x =
      ns_ymean (\p. ns_cop_r (ns69_h c) n (ns_streampot c g n ((gd:num->real^(3,2)finite_sum->real^1) n)) p +
                    inv((fstcart p)$1) % ns_streampot c g n (gd n) p) x` SUBST1_TAC THENL
     [REWRITE_TAC[ns_ymean] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2` THEN
      SUBGOAL_THEN `pastecart (x:real^3) (y:real^2) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
      USE_THEN "ops" (MP_TAC o SPECL [`n:num`; `pastecart (x:real^3) (y:real^2)`]) THEN
      USE_THEN "vw" (MP_TAC o SPECL [`n:num`; `pastecart (x:real^3) (y:real^2)`]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

print_string "NS_PF_STEP3_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the named increments of Step 3 and their properties.        *)
(*   u_k   : the Lemma 8.6 temporal inverse of the k-th mean residual row;  *)
(*   dv    : the glued azimuthal increment (k = 2);                          *)
(*   gm    : the glued prescribed axial increment gamma_d (k = 3);           *)
(*   dpsi  : the stream potential T_1 gamma_d, cut to the chart region.      *)
(* ========================================================================= *)

let ns_pf_s3_f1 = new_definition
 `ns_pf_s3_f1 (c:ns69ctx) (g:ns69geo) us <=>
    !alpha mu mu0 (Hs:int->bool)
                (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1).
                 FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
                 (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                        ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. wpot lab m i) /\
                            ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us wpot lab m i)) /\
                 (!lab m i p. wpot lab (--m) i p = cnj(wpot lab m i p)) /\
                 ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
                 ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
                 ns_mcls c (ns69g_n0 g) (mu + &1)
                   (\n p. lift(--drop(ns_cop_z (ns69_h c) n
                                        (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p))) /\
                 ns_mcls c (ns69g_n0 g) mu
                   (\n p. lift(drop(ns_cop_r (ns69_h c) n
                                      (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) +
                               drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) /
                               (fstcart p)$1)) /\
                 (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0)
                 ==> let h = ns69_h c in
                     let W = ns_gcurl h (ns_wave_pot c g us Hs wpot) in
                     let V = \z y. ns_gcurl h (\z y. drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                                   drop(dv(pastecart (ns_mer z) y)) % ns_eth (fstcart z) in
                     ?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
                       (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                              ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + mu - &1 / &2)
                                    (\lab. f' lab m i)) /\
                       (!lab m i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
                       (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                              ==> ?C. !z. z IN ns_local_domain h (ns_bQ (ns69g_n0 g) / &2)
                                          ==> norm(iterated_partial l
                                                (ns_phys h (\z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) +
                                                                 vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y) -
                                                                 ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f' z y))
                                                z)
                                              <= C * ns_qq h z pow N) /\
                       smooth_map_on (ns_local_domain h (ns_bQ (ns69g_n0 g) / &2))
                                     (ns_phys h (\z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) +
                                                                 vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y) -
                                                                 ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f' z y))`;;

(* F1 (NS_PF_WAVE_MEANINT) holds eventually.                                *)
let NS_PF_S3_F1_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pf_s3_f1 c g' us)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_WAVE_MEANINT) THEN
  REWRITE_TAC[ns_pf_s3_f1]);;

let ns_pf_s3_u = new_definition
 `ns_pf_s3_u (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm k =
    \n. ns_tinv (\p. if p IN ns_ldom (ns69_h c)
                     then --(inv(ns_cfac (ns69_h c) n)) %
                          ns_yzero (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$k)) p
                     else vec 0)`;;

let ns_pf_s3_dv = new_definition
 `ns_pf_s3_dv (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm =
    ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c)) (ns_pf_s3_u c g us Hs wpot wpr Psi vth pm 2)`;;

let ns_pf_s3_gm = new_definition
 `ns_pf_s3_gm (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm =
    ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c)) (ns_pf_s3_u c g us Hs wpot wpr Psi vth pm 3)`;;

let ns_pf_s3_dpsi = new_definition
 `ns_pf_s3_dpsi (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm =
    \P. if P IN ns_creg c g then ns_pfru_te c g 1 (ns_pf_s3_gm c g us Hs wpot wpr Psi vth pm) P else vec 0`;;

(* The Lemma 8.6 facts for the two rows.                                     *)
let NS_PF_S3_U_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha Hs wpot wpr Psi vth pm k.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_mcls c (ns69g_n0 g) alpha (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$k))
     ==> ns_mcls c (ns69g_n0 g) alpha (ns_pf_s3_u c g us Hs wpot wpr Psi vth pm k) /\
         (!n x. ns69g_n0 g <= n ==> ns_ymean (ns_pf_s3_u c g us Hs wpot wpr Psi vth pm k n) x = vec 0) /\
         (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                ==> ns_tdir ns_vt (ns_pf_s3_u c g us Hs wpot wpr Psi vth pm k n) p =
                    --(inv(ns_cfac (ns69_h c) n)) %
                    ns_yzero (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$k)) p) /\
         (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c))
                      (ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c))
                                     (ns_pf_s3_u c g us Hs wpot wpr Psi vth pm k)) p =
                    ns_pf_s3_u c g us Hs wpot wpr Psi vth pm k n p) /\
         ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha
           (ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c)) (ns_pf_s3_u c g us Hs wpot wpr Psi vth pm k)) /\
         (!P. (fstcart P)$1 = &0
              ==> ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c))
                                (ns_pf_s3_u c g us Hs wpot wpr Psi vth pm k) P = vec 0) /\
         (!P. ~(P IN ns_creg c g)
              ==> ns_pf_s3_glue c (ns69g_n0 g) (ns_aexp (ns69_h c))
                                (ns_pf_s3_u c g us Hs wpot wpr Psi vth pm k) P = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$k)`;
                 `\P. lift((ns_pfru_gm (ns_st_res c g us Hs wpot wpr Psi vth pm) P)$k)`]
         NS_PF_S3_L86_GLUE) THEN
  REWRITE_TAC[ns_pf_s3_u] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `k:num`] NS_PF_S3_MRES_VIEW_K) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

print_string "NS_PF_STEP3_F3A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: generic tools of the Step 3 assembly.                        *)
(*   - the chart factor c_n is nonzero;                                       *)
(*   - regularity of a changed state from mean classes of its increments;    *)
(*   - a radial moment vanishes if the torus mean vanishes on the chart      *)
(*     domain;                                                                *)
(*   - the row update: if X - E - t*(V) is in class beta, V = u + Fl with    *)
(*     u the Lemma 8.6 inverse of the zero-average part of E, then X lies in *)
(*     the class min(cEa, beta) of the torus mean of E.                       *)
(* ========================================================================= *)

let NS_PF_S3_CFAC_NZ = prove
 (`!h n. ~(ns_cfac h n = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cfac; ns_Tg] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]]);;

let NS_PF_S3_CREG_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) (G1:real^(3,2)finite_sum->real^1) G2.
     ns69_fixed c /\
     smooth_map_on (ns_creg c g) G1 /\
     (!p a. p IN ns_creg c g /\ ns_zvec a ==> G1 (ns_tshift a p) = G1 p) /\
     smooth_map_on (ns_creg c g) G2 /\
     (!p a. p IN ns_creg c g /\ ns_zvec a ==> G2 (ns_tshift a p) = G2 p)
     ==> smooth_map_on (ns_creg c g) (\q. G1 q + G2 q) /\
         (!p a. p IN ns_creg c g /\ ns_zvec a
                ==> G1 (ns_tshift a p) + G2 (ns_tshift a p) = G1 p + G2 p)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN];
    ASM_SIMP_TAC[]]);;

(* A field whose increments over a regular state have mean classes of       *)
(* views is again a regular state (chart transfer NS_PF_CORE_MCLS_CREG).     *)
let NS_PF_S3_REG_CHANGE = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm
    (Psi':real^(3,2)finite_sum->real^1) (vth':real^(3,2)finite_sum->real^1)
    (pm':real^(3,2)finite_sum->real^1) a1 a2 a3 al1 al2 al3.
     ns69_fixed c /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_Mcls c (ns69g_n0 g) a1 al1 (\p. Psi' p - Psi p) /\
     ns_Mcls c (ns69g_n0 g) a2 al2 (\p. vth' p - vth p) /\
     ns_Mcls c (ns69g_n0 g) a3 al3 (\p. pm' p - pm p)
     ==> ns_st_regular c g us Hs wpot wpr Psi' vth' pm'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(G:real^(3,2)finite_sum->real^1) G' a al.
      smooth_map_on (ns_creg c g) G /\
      (!p k. p IN ns_creg c g /\ ns_zvec k ==> G (ns_tshift k p) = G p) /\
      ns_Mcls c (ns69g_n0 g) a al (\p. G' p - G p)
      ==> smooth_map_on (ns_creg c g) G' /\
          (!p k. p IN ns_creg c g /\ ns_zvec k ==> G' (ns_tshift k p) = G' p)`
  (LABEL_TAC "ch") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `a:real`; `al:real`;
                   `\p:real^(3,2)finite_sum. (G':real^(3,2)finite_sum->real^1) p - G p`]
           NS_PF_CORE_MCLS_CREG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `G:real^(3,2)finite_sum->real^1`;
                   `\p:real^(3,2)finite_sum. (G':real^(3,2)finite_sum->real^1) p - G p`] NS_PF_S3_CREG_ADD) THEN
    ASM_REWRITE_TAC[VECTOR_ARITH `a + (b - a):real^N = b`; ETA_AX] THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `G:real^(3,2)finite_sum->real^1` THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN USE_THEN "ch" MATCH_MP_TAC THEN
  ASM_MESON_TAC[]);;

(* A radial moment vanishes when the torus mean vanishes on the chart       *)
(* domain (the moment only reads the chart domain).                           *)
let NS_PF_S3_RMOM_ZERO_CDOM = prove
 (`!h e (f:real^(3,2)finite_sum->real^1) (y:real^2).
     y IN ns_ztdom h /\ (!x. x IN ns_cdom h ==> ns_ymean f x = vec 0)
     ==> ns_rmom e f y = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `e:num`; `f:real^(3,2)finite_sum->real^1`;
                 `\p:real^(3,2)finite_sum. if p IN ns_ldom h then f p else vec 0:real^1`; `y:real^2`]
         NS_PF_RANKUPD_RMOM_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NS_PF_S3_RMOM_YMEAN0 THEN X_GEN_TAC `x:real^3` THEN
  REWRITE_TAC[ns_ymean; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN
  ASM_CASES_TAC `(x:real^3) IN ns_cdom h` THEN ASM_REWRITE_TAC[INTEGRAL_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[ns_ymean]);;

(* The row update.                                                           *)
let NS_PF_S3_ROW_UPDATE = prove
 (`!(c:ns69ctx) n0 alpha beta cEa (X:num->real^(3,2)finite_sum->real^1) E u V Fl.
     ns69_fixed c /\ 4 <= n0 /\ beta <= alpha + &1 /\
     ns_mcls c n0 alpha u /\
     ns_mcls c n0 beta (\n p. X n p - E n p - ns_cop_t (ns69_h c) n (V n) p) /\
     ns_mcls c n0 cEa (\n p. ns_ymean (E n) (fstcart p)) /\
     ns_mcls c n0 beta (\n. ns_cop_t (ns69_h c) n (Fl n)) /\
     (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (Fl n)) /\
     (!n p. n0 <= n /\ p IN ns_ldom (ns69_h c) ==> V n p = u n p + Fl n p) /\
     (!n p. n0 <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_tdir ns_vt (u n) p = --(inv(ns_cfac (ns69_h c) n)) % ns_yzero (E n) p)
     ==> ns_mcls c n0 (min cEa beta) X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `1 <= n0 /\ open(ns_ldom (ns69_h c))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `min cEa beta <= cEa /\ min cEa beta <= beta /\ min cEa beta <= alpha + &1`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) ((u:num->real^(3,2)finite_sum->real^1) n)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_mcls c n0 alpha (u:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* eps times the T-derivative of u *)
  SUBGOAL_THEN
   `ns_mcls c n0 (alpha + &1)
      (\n p. ns_beps (ns69_h c) n % partial_derivative 3 ((u:num->real^(3,2)finite_sum->real^1) n) p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
                   `\n. partial_derivative 3 ((u:num->real^(3,2)finite_sum->real^1) n)`]
           NS_PF_MU_MCLS_EPS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_PARTIAL THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
  EXISTS_TAC
   `\n p. ((X:num->real^(3,2)finite_sum->real^1) n p - E n p - ns_cop_t (ns69_h c) n (V n) p) +
          ns_ymean (E n) (fstcart p) +
          --(ns_beps (ns69_h c) n % partial_derivative 3 ((u:num->real^(3,2)finite_sum->real^1) n) p) +
          ns_cop_t (ns69_h c) n ((Fl:num->real^(3,2)finite_sum->real^1) n) p` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `beta:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `cEa:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `alpha + &1` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_RADIAL_MCLS_NEG THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `beta:real` THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_ldom (ns69_h c)`; `(u:num->real^(3,2)finite_sum->real^1) n`;
                 `(Fl:num->real^(3,2)finite_sum->real^1) n`; `(V:num->real^(3,2)finite_sum->real^1) n`;
                 `p:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
  SUBGOAL_THEN
   `ns_cop_t (ns69_h c) n ((u:num->real^(3,2)finite_sum->real^1) n) p =
    --(ns_beps (ns69_h c) n % partial_derivative 3 (u n) p) -
    ((E:num->real^(3,2)finite_sum->real^1) n p - ns_ymean (E n) (fstcart p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_cop_t] THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_yzero; VECTOR_MUL_ASSOC] THEN
    REWRITE_TAC[REAL_ARITH `c * --(inv c) = --(c * inv c)`] THEN
    SIMP_TAC[REAL_MUL_RINV; NS_PF_S3_CFAC_NZ] THEN VECTOR_ARITH_TAC;
    VECTOR_ARITH_TAC]);;

print_string "NS_PF_STEP3_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: the wave clause (R) of the new state (F1 + MEAN_UPDATE_R)   *)
(* and the new mean pressure (NS_PF_RANKUPD_PM_STEP + Prop 8.3 (i)).         *)
(* ========================================================================= *)

let NS_PF_S3_SETUP_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns69_fixed c /\ 4 <= ns69g_n0 g /\ 1 <= ns69g_n0 g`,
  REWRITE_TAC[ns69_setup; ns_geo_base] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let NS_PF_S3_LIFT_NEG_DROP = prove
 (`!a:real^1. lift(--drop a) = --a`,
  REWRITE_TAC[LIFT_NEG; LIFT_DROP]);;

let NS_PF_S3_LIFT_K3 = prove
 (`!(a:real^1) (b:real^1) r. lift(drop a + drop b / r) = a + inv r % b`,
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP; real_div] THEN REAL_ARITH_TAC);;

(* The clause (R) of the new state.                                          *)
let NS_PF_S3_RCLAUSE = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha bw (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ ns_pf_s3_f1 c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. wpot lab m i)) /\
     (!m i. 1 <= i /\ i <= 3
            ==> ns_wcls c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i)) /\
     (!lab m i p. wpot lab (--m) i p = cnj(wpot lab m i p)) /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) Psi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) vth /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm /\
     ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' /\
     (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0 /\ pm' p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) (\p. Psi p + dPsi p) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) (\p. vth p + dv p) /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm' /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) alpha dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha dv /\
     ns_mcls c (ns69g_n0 g) (alpha + &1)
       (\n p. --(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p)) /\
     ns_mcls c (ns69g_n0 g) alpha
       (\n p. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
              inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) bw (\lab. f lab m i)) /\
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
     (!l N. ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C. !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                        ==> norm(iterated_partial l
                                   (ns_phys (ns69_h c)
                                      (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z y -
                                             ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm) z y -
                                             ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y))
                                   z)
                            <= C * ns_qq (ns69_h c) z pow N)
     ==> ?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
           (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                  ==> ns_wcls_cut c g (ns_lenv c g us) (min bw alpha) (\lab. f' lab m i)) /\
           (!lab m i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
           (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                  ==> ?C. !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                              ==> norm(iterated_partial l
                                         (ns_phys (ns69_h c)
                                            (\z y. ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p)
                                                             (\p. vth p + dv p) pm' z y -
                                                   ns_amean (ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p)
                                                                       (\p. vth p + dv p) pm') z y -
                                                   ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f' z y))
                                         z)
                                  <= C * ns_qq (ns69_h c) z pow N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S3_SETUP_FACTS) THEN
  (* the wave amplitudes are in the cut class 1/2 *)
  SUBGOAL_THEN
   `!m i. m IN Hs /\ 1 <= i /\ i <= 3
          ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_VAMP_CUT THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* F1 at alpha = 1/2, mu = mu0 = alpha *)
  UNDISCH_TAC `ns_pf_s3_f1 c g us` THEN REWRITE_TAC[ns_pf_s3_f1] THEN
  DISCH_THEN(MP_TAC o SPECL [`&1 / &2`; `alpha:real`; `alpha:real`; `Hs:int->bool`;
                             `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                             `dPsi:real^(3,2)finite_sum->real^1`; `dv:real^(3,2)finite_sum->real^1`]) THEN
  REWRITE_TAC[NS_PF_S3_LIFT_NEG_DROP; NS_PF_S3_LIFT_K3; REAL_ARITH `&1 / &2 + &1 / &2 = &1`] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
             STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `bw:real`; `&1 / &2 + alpha - &1 / &2`;
                 `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                 `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_TOOLS_MEAN_UPDATE_R) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 / &2 + a - &1 / &2 = a`]);;

(* The new mean pressure.                                                    *)
let NS_PF_S3_PRESSURE = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) a1 a2 al1 al2.
     ns69_setup c g us /\ ns_geo_mean c g /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_Mcls c (ns69g_n0 g) a1 al1 dPsi /\ ns_Mcls c (ns69g_n0 g) a2 al2 dv /\
     (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
     ns_mcls c (ns69g_n0 g) alpha
       (\n p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
              ns_st_gr c g us Hs wpot wpr Psi vth n p) /\
     (!p. (fstcart p)$1 = &0 ==> pm p = vec 0) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm p =
                ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n) p)
     ==> ?pm'. (!p. (fstcart p)$1 = &0 ==> pm' p = vec 0) /\
               (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                      ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm' p =
                          ns_pmean c g n
                            (ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n) p) /\
               ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) alpha (\p. pm' p - pm p) /\
               ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' /\
               (?mu. ns_mcls c (ns69g_n0 g) mu
                       (ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S3_SETUP_FACTS) THEN
  (* the new mean fields with the old pressure form a regular state *)
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_S3_REG_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                          `pm:real^(3,2)finite_sum->real^1`; `a1:real`; `a2:real`; `&0`;
                          `al1:real`; `al2:real`; `&0`] THEN
    ASM_REWRITE_TAC[VECTOR_ARITH `(a + b) - a:real^N = b`; ETA_AX; VECTOR_SUB_REFL;
                    NS_PF_CORE_MCLS_VIEW_ZERO];
    ALL_TAC] THEN
  (* the new radial source is in a class *)
  SUBGOAL_THEN
   `?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q))`
  ASSUME_TAC THENL
   [EXISTS_TAC `min mu alpha` THEN
    SUBGOAL_THEN
     `ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) =
      (\n p. ns_st_gr c g us Hs wpot wpr Psi vth n p +
             (ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
              ns_st_gr c g us Hs wpot wpr Psi vth n p))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THENL
     [EXISTS_TAC `mu:real`; EXISTS_TAC `alpha:real`] THEN
    ASM_REWRITE_TAC[ETA_AX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `\q:real^(3,2)finite_sum. (Psi:real^(3,2)finite_sum->real^1) q + dPsi q`;
                 `\q:real^(3,2)finite_sum. (vth:real^(3,2)finite_sum->real^1) q + dv q`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_RANKUPD_PM_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pm':real^(3,2)finite_sum->real^1` STRIP_ASSUME_TAC) THEN
  (* Proposition 8.3 (i) for the change of the radial source *)
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) alpha
                  (\p. (pm':real^(3,2)finite_sum->real^1) p - pm p)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Mcls] THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC
     `\n. ns_pmean c g n (\q. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n q -
                              ns_st_gr c g us Hs wpot wpr Psi vth n q)` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(CONJUNCT1 NS_PROP_8_3) THEN
    DISCH_THEN(MP_TAC o SPECL
      [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
       `\n p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
              ns_st_gr c g us Hs wpot wpr Psi vth n p`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `pm':real^(3,2)finite_sum->real^1` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_S3_REG_CHANGE THEN
  MAP_EVERY EXISTS_TAC [`Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                        `pm:real^(3,2)finite_sum->real^1`; `a1:real`; `a2:real`; `&2 * ns_aexp (ns69_h c)`;
                        `al1:real`; `al2:real`; `alpha:real`] THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `(a + b) - a:real^N = b`; ETA_AX]);;

print_string "NS_PF_STEP3_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the clauses of the new state.  The two tangential rows      *)
(* (row update with Fl = 0, resp. Fl = -A_1 gamma_d by Lemma 8.2), the new  *)
(* means K1, K3 and the radial moments.                                      *)
(* ========================================================================= *)

(* Row 2: the azimuthal mean residual after the update.                      *)
let NS_PF_S3_ROW2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha cEa (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1)
    (u2:num->real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\
     ns_mcls c (ns69g_n0 g) alpha u2 /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_tdir ns_vt (u2 n) p =
                --(inv(ns_cfac (ns69_h c) n)) %
                ns_yzero (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$2)) p) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv p = u2 n p) /\
     ns_mcls c (ns69g_n0 g) cEa
       (\n p. ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$2)) (fstcart p)) /\
     ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
       (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$2 -
                   ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2) -
              ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv) p)
     ==> ns_mcls c (ns69g_n0 g) (min cEa (alpha + &1 - &2 * ns_kap))
           (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S3_SETUP_FACTS) THEN
  SUBGOAL_THEN `alpha + &1 - &2 * ns_kap <= alpha + &1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
      (\n. ns_cop_t (ns69_h c) n (\q:real^(3,2)finite_sum. vec 0:real^1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha + &1 - &2 * ns_kap`;
                   `\(n:num) (q:real^(3,2)finite_sum). vec 0:real^1`] NS_PF_MU_MCLS_COPT) THEN
    ASM_REWRITE_TAC[NS_PF_CORE_MCLS_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_S3_ROW_UPDATE THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)`;
    `u2:num->real^(3,2)finite_sum->real^1`;
    `\n. ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (dv:real^(3,2)finite_sum->real^1)`;
    `\(n:num) (q:real^(3,2)finite_sum). vec 0:real^1`] THEN
  REWRITE_TAC[GSYM LIFT_SUB] THEN ASM_SIMP_TAC[VECTOR_ADD_RID; SMOOTH_MAP_ON_CONST]);;

(* Row 3: the axial mean residual after the update.                          *)
let NS_PF_S3_ROW3 = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha cEa (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1)
    (u3:num->real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\
     ns_mcls c (ns69g_n0 g) alpha u3 /\
     (!n x. ns69g_n0 g <= n ==> ns_ymean (u3 n) x = vec 0) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_tdir ns_vt (u3 n) p =
                --(inv(ns_cfac (ns69_h c) n)) %
                ns_yzero (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$3)) p) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p = ns_streampot c g n (u3 n) p) /\
     ns_mcls c (ns69g_n0 g) cEa
       (\n p. ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$3)) (fstcart p)) /\
     ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
       (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$3 -
                   ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3) -
              ns_cop_t (ns69_h c) n
                (\q. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) q +
                     inv((fstcart q)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi q) p)
     ==> ns_mcls c (ns69g_n0 g) (min cEa (alpha + &1 - &2 * ns_kap))
           (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S3_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `alpha + &1 - &2 * ns_kap <= alpha + &1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* Lemma 8.2 for the axial target, e = 1 *)
  SUBGOAL_THEN `!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
                      ==> ns_rmom 1 ((u3:num->real^(3,2)finite_sum->real^1) n) y = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S3_RMOM_YMEAN0 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `1`; `alpha:real`;
                 `u3:num->real^(3,2)finite_sum->real^1`] NS_LEMMA_8_2) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 2`] THEN STRIP_TAC THEN
  (* the flat term -A_1 gamma_d *)
  SUBGOAL_THEN
   `!beta. ns_mcls c (ns69g_n0 g) beta
             (\n q. --(ns_Ae c g n 1 ((u3:num->real^(3,2)finite_sum->real^1) n) q))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `beta:real`;
                   `\n. ns_Ae c g n 1 ((u3:num->real^(3,2)finite_sum->real^1) n)`] NS_PF_RADIAL_MCLS_NEG) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_flatcls c (ns69g_n0 g) (\n. ns_Ae c g n 1 ((u3:num->real^(3,2)finite_sum->real^1) n))` THEN
    REWRITE_TAC[ns_flatcls] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ns69g_n0 g <= n
        ==> smooth_map_on (ns_ldom (ns69_h c))
              (\q. --(ns_Ae c g n 1 ((u3:num->real^(3,2)finite_sum->real^1) n) q))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN REWRITE_TAC[ns_mcls] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
      (\n. ns_cop_t (ns69_h c) n (\q. --(ns_Ae c g n 1 ((u3:num->real^(3,2)finite_sum->real^1) n) q)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha + &1 - &2 * ns_kap`;
                   `\n q. --(ns_Ae c g n 1 ((u3:num->real^(3,2)finite_sum->real^1) n) q)`]
           NS_PF_MU_MCLS_COPT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_S3_ROW_UPDATE THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)`;
    `u3:num->real^(3,2)finite_sum->real^1`;
    `\n (q:real^(3,2)finite_sum).
       ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)) q +
       inv((fstcart q)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi q`;
    `\n q. --(ns_Ae c g n 1 ((u3:num->real^(3,2)finite_sum->real^1) n) q)`] THEN
  REWRITE_TAC[GSYM LIFT_SUB] THEN ASM_SIMP_TAC[] THEN
  (* the K3 identity K3 = gamma_d - A_1 gamma_d on the chart domain *)
  X_GEN_TAC `n:num` THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN ns_ldom (ns69_h c)
        ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1) q =
            ns_Te c g n 1 ((u3:num->real^(3,2)finite_sum->real^1) n) q`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ns_streampot]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_ldom (ns69_h c)`;
                 `ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)`;
                 `ns_Te c g n 1 ((u3:num->real^(3,2)finite_sum->real^1) n)`; `p:real^(3,2)finite_sum`]
         NS_PF_S3_COPS_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)])] THEN
  ASM_SIMP_TAC[REAL_ARITH `inv x = &1 / x`; ns_streampot] THEN VECTOR_ARITH_TAC);;

(* The pointwise form of the mean increment.                                *)
let NS_PF_S3_KV_PT = prove
 (`!(c:ns69ctx) dPsi dv n p.
     lift(ns_pf_mu_kv c dPsi dv n p$1) =
       --(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) /\
     lift(ns_pf_mu_kv c dPsi dv n p$2) = ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv p /\
     lift(ns_pf_mu_kv c dPsi dv n p$3) =
       ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
       inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:ns69ctx`; `dPsi:real^(3,2)finite_sum->real^1`;
                                    `dv:real^(3,2)finite_sum->real^1`; `n:num`] NS_PF_MU_KV_LIFT) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN SIMP_TAC[]);;

(* The new means: lift(meanc'$k) = lift(meanc$k) + lift(K$k) on the chart  *)
(* domain.                                                                   *)
let NS_PF_S3_MEANC_PT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1)
    n p k.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> lift(ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$k) =
         lift(ns_st_meanc c g us Hs wpot Psi vth n p$k) + lift(ns_pf_mu_kv c dPsi dv n p$k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`;
                `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MU_MEANC_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; LIFT_ADD]);;

let NS_PF_S3_MEANC_NEW = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ &9 / &10 <= alpha /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' /\
     ns_mcls c (ns69g_n0 g) (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
     ns_mcls c (ns69g_n0 g) (alpha + &1)
       (\n p. --(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p)) /\
     ns_mcls c (ns69g_n0 g) alpha
       (\n p. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
              inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p)
     ==> ns_mcls c (ns69g_n0 g) (&19 / &10)
           (\n p. lift(ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$1)) /\
         ns_mcls c (ns69g_n0 g) (&9 / &10)
           (\n p. lift(ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S3_SETUP_FACTS) THEN
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) (&19 / &10)
      (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1) +
             --(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `alpha + &1` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) (&9 / &10)
      (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3) +
             (ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
              inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `alpha:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THENL
   [EXISTS_TAC
     `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1) +
            --(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p)`;
    EXISTS_TAC
     `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3) +
            (ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
             inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`]
         NS_PF_S3_MEANC_PT) THEN
  ASM_SIMP_TAC[NS_PF_S3_KV_PT]);;

(* The new radial moments vanish.                                            *)
let NS_PF_S3_RMOM_NEW = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1)
    (u2:num->real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
     ns_mcls c (ns69g_n0 g) alpha u2 /\ (!n x. ns69g_n0 g <= n ==> ns_ymean (u2 n) x = vec 0) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv p = u2 n p) /\
     ns_mcls c (ns69g_n0 g) alpha
       (\n p. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
              inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) /\
     (!n x. ns69g_n0 g <= n /\ x IN ns_cdom (ns69_h c)
            ==> ns_ymean (\p. ns_cop_r (ns69_h c) n
                                (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
                              inv((fstcart p)$1) %
                              ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) x = vec 0) /\
     (!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
            ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) y = &0 /\
                ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) y = &0)
     ==> !n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
               ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2)) y = &0 /\
                   ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3)) y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S3_SETUP_FACTS) THEN
  X_GEN_TAC `n:num` THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`; `n:num`]
         NS_PF_S3_MEANC_PT) THEN
  ASM_REWRITE_TAC[NS_PF_S3_KV_PT] THEN DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2)) y =
      ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2) + u2 n p) y`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN ASM_SIMP_TAC[NS_PF_S3_KV_PT];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `2`; `\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)`;
                             `(u2:num->real^(3,2)finite_sum->real^1) n`; `y:real^2`] NS_PF_RANKUPD_RMOM_ADD)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&9 / &10`;
                       `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)`; `n:num`] NS_PF_RANKUPD_MCLS_BF);
        MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`; `u2:num->real^(3,2)finite_sum->real^1`;
                       `n:num`] NS_PF_RANKUPD_MCLS_BF)] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`2`; `(u2:num->real^(3,2)finite_sum->real^1) n`; `y:real^2`] NS_PF_S3_RMOM_YMEAN0) THEN
    ASM_SIMP_TAC[REAL_ADD_LID];
    SUBGOAL_THEN
     `ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3)) y =
      ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3) +
                     (ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
                      inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p)) y`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN ASM_SIMP_TAC[NS_PF_S3_KV_PT];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`c:ns69ctx`; `1`; `\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)`;
       `\p. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)) p +
            inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p`;
       `y:real^2`] NS_PF_RANKUPD_RMOM_ADD)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&9 / &10`;
                       `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)`; `n:num`] NS_PF_RANKUPD_MCLS_BF);
        MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`;
                       `\n p. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                                                       (dPsi:real^(3,2)finite_sum->real^1)) p +
                              inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p`;
                       `n:num`] NS_PF_RANKUPD_MCLS_BF)] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`ns69_h c`; `1`;
                   `\p. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                                                  (dPsi:real^(3,2)finite_sum->real^1)) p +
                        inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p`;
                   `y:real^2`] NS_PF_S3_RMOM_ZERO_CDOM) THEN
    ASM_SIMP_TAC[REAL_ADD_LID]]);;

print_string "NS_PF_STEP3_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the exponent-generic Step 3 (paper Prop 9.6 Step 3): from a *)
(* state with tangential residual class cE >= 9/10 the temporal update by   *)
(* Lemma 8.6 gives a state with                                              *)
(*   bw' = min bw cE, cE' = cEa' = min cEa (cE + 1 - 2 kappa), cD' = min cD cE*)
(* and increments in class cE.                                               *)
(* ========================================================================= *)

let NS_PF_S3_CORE = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 bw cE cEa cD aw Hs wpot wpr Psi vth pm.
     ns69_setup c g us /\ ns_geo_mean c g /\ 6 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_pf_s3_f1 c g us /\ &9 / &10 <= cE /\
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> ?Hs' wpot' wpr' Psi' vth' pm'.
           ns_pf_core_gstate c g us w0 (min bw cE) (min cEa (cE + &1 - &2 * ns_kap))
                             (min cEa (cE + &1 - &2 * ns_kap)) (min cD cE) Hs' wpot' wpr' Psi' vth' pm' /\
           ns_pf_core_gstep c g us aw cE cE Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S3_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  (* the old state: regularity and the azimuthal mean class *)
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr Psi vth pm` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_GSTATE_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                          `bw:real`; `cE:real`; `cEa:real`; `cD:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANC2_CLASS THEN
    MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                          `bw:real`; `cE:real`; `cEa:real`; `cD:real`;
                          `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)` ASSUME_TAC THENL
   [EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m i. 1 <= i /\ i <= 3
          ==> ns_wcls c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the covariance classes *)
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
          ==> ?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_COV_CLASS THEN
    MAP_EVERY EXISTS_TAC [`ns_pf_core_ptr c g (ns_lenv c g us)`;
                          `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN
    MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] NS_PF_CORE_PTR)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the Lemma 8.6 updates of the two tangential rows *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `2`] NS_PF_S3_U_FACTS) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_s3_dv] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `3`] NS_PF_S3_U_FACTS) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_s3_gm] THEN STRIP_TAC THEN
  (* the stream potential of the axial increment *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`;
                 `ns_pf_s3_u c g us Hs wpot wpr Psi vth pm 3`;
                 `ns_pf_s3_gm c g us Hs wpot wpr Psi vth pm`] NS_PF_S3_DPSI) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_s3_dpsi] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. (fstcart P)$1 = &0 ==> ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm P = vec 0`
  ASSUME_TAC THENL [REWRITE_TAC[ns_pf_s3_dpsi] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the new mean fields with the old pressure *)
  SUBGOAL_THEN
   `ns_st_regular c g us Hs wpot wpr
      (\q. Psi q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q)
      (\q. vth q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q) pm`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_S3_REG_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                          `pm:real^(3,2)finite_sum->real^1`; `ns_aexp (ns69_h c) - &1 / &2`;
                          `ns_aexp (ns69_h c)`; `&0`; `cE:real`; `cE:real`; `&0`] THEN
    ASM_REWRITE_TAC[VECTOR_ARITH `(a + b) - a:real^N = b`; ETA_AX; VECTOR_SUB_REFL;
                    NS_PF_CORE_MCLS_VIEW_ZERO];
    ALL_TAC] THEN
  (* (8.26) with the old pressure: the change of the radial source *)
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) cE
      (\n p. ns_st_gr c g us Hs wpot wpr
               (\q. Psi q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q)
               (\q. vth q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q) n p -
             ns_st_gr c g us Hs wpot wpr Psi vth n p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `Hs:int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`;
                   `ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm`;
                   `ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm`;
                   `pm:real^(3,2)finite_sum->real^1`] NS_PF_MEAN_UPDATE_CLASSES) THEN
    ASM_REWRITE_TAC[VECTOR_SUB_REFL; NS_PF_CORE_MCLS_VIEW_ZERO] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the new mean pressure *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm`;
                 `ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm`;
                 `ns_aexp (ns69_h c) - &1 / &2`; `ns_aexp (ns69_h c)`; `cE:real`; `cE:real`]
         NS_PF_S3_PRESSURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pm':real^(3,2)finite_sum->real^1` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  (* (8.26) with the new pressure *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm`;
                 `ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm`;
                 `pm':real^(3,2)finite_sum->real^1`] NS_PF_MEAN_UPDATE_CLASSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the two new tangential rows *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `cEa:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm`;
                 `ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm`;
                 `pm':real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_u c g us Hs wpot wpr Psi vth pm 2`] NS_PF_S3_ROW2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `cEa:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm`;
                 `ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm`;
                 `pm':real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_u c g us Hs wpot wpr Psi vth pm 3`] NS_PF_S3_ROW3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the new means and radial moments *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm`;
                 `ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm`;
                 `pm':real^(3,2)finite_sum->real^1`] NS_PF_S3_MEANC_NEW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm`;
                 `ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm`;
                 `pm':real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_u c g us Hs wpot wpr Psi vth pm 2`] NS_PF_S3_RMOM_NEW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the mean classes 9/10 of the new mean fields *)
  SUBGOAL_THEN
   `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10)
      (\q. Psi q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ALPHA THEN EXISTS_TAC `cE:real` THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10)
      (\q. vth q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ALPHA THEN EXISTS_TAC `cE:real` THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) (pm':real^(3,2)finite_sum->real^1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(pm':real^(3,2)finite_sum->real^1) = (\p. pm p + (pm' p - pm p))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ALPHA THEN EXISTS_TAC `cE:real` THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  (* the axis *)
  SUBGOAL_THEN
   `!p. (fstcart p)$1 = &0
        ==> ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm p = vec 0 /\
            ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm p = vec 0 /\ (pm':real^(3,2)finite_sum->real^1) p = vec 0`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. (fstcart p)$1 = &0
        ==> Psi p + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm p = vec 0 /\
            vth p + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm p = vec 0 /\ (pm':real^(3,2)finite_sum->real^1) p = vec 0`
  ASSUME_TAC THENL [ASM_SIMP_TAC[VECTOR_ADD_LID]; ALL_TAC] THEN
  (* the wave clause (R) *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cE:real`; `bw:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm`;
                 `ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm`;
                 `pm':real^(3,2)finite_sum->real^1`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S3_RCLAUSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the torus means of the new rows *)
  SUBGOAL_THEN
   `!k. ns_mcls c (ns69g_n0 g) (min cEa (cE + &1 - &2 * ns_kap))
          (\n p. lift(ns_st_mres c g us Hs wpot wpr
                        (\q. Psi q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q)
                        (\q. vth q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q) pm' n p$k))
        ==> ns_mcls c (ns69g_n0 g) (min cEa (cE + &1 - &2 * ns_kap))
              (\n p. ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr
                                         (\q. Psi q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q)
                                         (\q. vth q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q) pm' n q$k))
                              (fstcart p))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `min cEa (cE + &1 - &2 * ns_kap)`;
                   `\n p. lift(ns_st_mres c g us Hs wpot wpr
                                (\q. Psi q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q)
                                (\q. vth q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q) pm' n p$k)`]
           NS_PF_RADIAL_MCLS_YMEAN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the defects *)
  SUBGOAL_THEN
   `ns_scls (ns69_h c) (ns69g_n0 g) (min cD cE)
      (ns_st_defects c g us Hs wpot wpr
         (\q. Psi q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q)
         (\q. vth q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ns_st_defects c g us Hs wpot wpr
        (\q. Psi q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q)
        (\q. vth q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q) =
      (\n y. ns_st_defects c g us Hs wpot wpr Psi vth n y +
             (ns_st_defects c g us Hs wpot wpr
                (\q. Psi q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q)
                (\q. vth q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q) n y -
              ns_st_defects c g us Hs wpot wpr Psi vth n y))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CORE_SCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_CORE_SCLS_ALPHA THENL
     [EXISTS_TAC `cD:real`; EXISTS_TAC `cE:real`] THEN
    ASM_REWRITE_TAC[ETA_AX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the new state and the step *)
  MAP_EVERY EXISTS_TAC
   [`Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
    `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
    `\q. (Psi:real^(3,2)finite_sum->real^1) q + ns_pf_s3_dpsi c g us Hs wpot wpr Psi vth pm q`;
    `\q. (vth:real^(3,2)finite_sum->real^1) q + ns_pf_s3_dv c g us Hs wpot wpr Psi vth pm q`;
    `pm':real^(3,2)finite_sum->real^1`] THEN
  REWRITE_TAC[ns_pf_core_gstate; ns_pf_core_gstep] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[SUBSET_REFL; VECTOR_SUB_REFL; NS_PF_CORE_WCLS_CUT_ZERO;
               VECTOR_ARITH `(a + b) - a:real^N = b`; ETA_AX]);;



(* ========================================================================= *)
(* Fragment f8: the eventual forms.  NS_PF_STEP3_GENERIC (exponent-generic,  *)
(* for the cycle and the initialization of Prop 9.5) and NS_PF_STEP_3, its   *)
(* instance at the ledger exponents bw = B + 2/5 - kappa, cE = H, cEa = C +  *)
(* 17/100, cD = H, aw = B + 1/2 - kappa.  The first band is raised to n0 >=  *)
(* 6, since the covariance class needs 6 <= n0.                              *)
(* ========================================================================= *)

let NS_PF_STEP3_GENERIC = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
    ==> ns_eventually_g g
          (\g'. !w0 bw cE cEa cD aw Hs wpot wpr Psi vth pm.
                  &9 / &10 <= cE /\
                  ns_pf_core_gstate c g' us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
                  ==> ?Hs' wpot' wpr' Psi' vth' pm'.
                        ns_pf_core_gstate c g' us w0 (min bw cE) (min cEa (cE + &1 - &2 * ns_kap))
                                          (min cEa (cE + &1 - &2 * ns_kap)) (min cD cE)
                                          Hs' wpot' wpr' Psi' vth' pm' /\
                        ns_pf_core_gstep c g' us aw cE cE Hs wpot wpr Psi vth pm
                                         Hs' wpot' wpr' Psi' vth' pm')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CORE_LLAM0_EVENTUALLY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CORE_KP_EVENTUALLY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_S3_F1_EVENTUALLY) THEN
  REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "f1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "kp")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N3:num` (LABEL_TAC "lam")) THEN
  EXISTS_TAC `MAX 6 (MAX (ns69g_n0 g) (MAX N1 (MAX N2 N3)))` THEN
  REWRITE_TAC[NS_PF_CYCLE_MAX_LE] THEN X_GEN_TAC `n1:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_setup c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CYCLE_SETUP_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 (ns69g_with_n0 g n1) /\ &0 < us` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c (ns69g_with_n0 g n1) us` THEN
    REWRITE_TAC[ns69_setup; ns_geo_base; ns_slot_system] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_s3_f1 c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [REMOVE_THEN "f1" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c (ns69g_with_n0 g n1)
          ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c (ns69g_with_n0 g n1) us lab) /\
              ~(ns_lp c (ns69g_with_n0 g n1) us lab = &0)`
  ASSUME_TAC THENL
   [REMOVE_THEN "kp" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c (ns69g_with_n0 g n1) ==> &0 < ns_llam0 c (ns69g_with_n0 g n1) lab`
  ASSUME_TAC THENL
   [REMOVE_THEN "lam" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_S3_CORE THEN
  ASM_REWRITE_TAC[NS_PF_CYCLE_GEO_MEAN_WITH_N0; NS_PF_LABELS_WITH_N0] THEN
  MATCH_MP_TAC NS_PF_CORE_ENVELOPE_FACTS THEN ASM_REWRITE_TAC[]);;

(* NS_PF_STEP_3: Step 3 at the ledger exponents.                             *)
let NS_PF_STEP_3 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
    ==> ns_eventually_g g (\g'. ns_pf_core_step3 c g' us)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_STEP3_GENERIC) THEN
  REWRITE_TAC[ns_eventually_g] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n1:num` THEN
  MATCH_MP_TAC(TAUT `(b ==> c) ==> (a ==> b) ==> (a ==> c)`) THEN
  REWRITE_TAC[ns_pf_core_step3] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`; `Hs:int->bool`;
    `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
    `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
    `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
    `pm:real^(3,2)finite_sum->real^1`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
    `ns_Bexp j + &2 / &5 - ns_kap`; `ns_Hexp j`; `ns_Cexp j + &17 / &100`; `ns_Hexp j`;
    `ns_Bexp j + &1 / &2 - ns_kap`; `Hs:int->bool`;
    `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
    `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
    `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
    `pm:real^(3,2)finite_sum->real^1`]) THEN
  SUBGOAL_THEN
   `min (ns_Bexp j + &2 / &5 - ns_kap) (ns_Hexp j) = ns_Bexp j + &2 / &5 - ns_kap /\
    min (ns_Cexp j + &17 / &100) (ns_Hexp j + &1 - &2 * ns_kap) = ns_Cexp j + &17 / &100 /\
    min (ns_Hexp j) (ns_Hexp j) = ns_Hexp j /\ &9 / &10 <= ns_Hexp j`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `j:num` NS_PF_CORE_LEDGER) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_STEP3_F8_LOADED\n";;

