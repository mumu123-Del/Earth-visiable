(* ========================================================================= *)
(* Unit ns_t46_mfode: the moment-form ODEs (NS_T46L49R_MF_ODE) used in the   *)
(* proof of Prop A.4, kept in a file of their own so that the A.4 units      *)
(* (ns_t46_a4a, ns_t46_a4c, ns_t46_a4d) and the units ns_t46_l49x and        *)
(* ns_t46_p410fac can load them.                                             *)
(*                                                                           *)
(* For a pair (Fp, U) smooth with its five cumulative integrals on an open  *)
(* V inside x > 0 (integrands integrable on every [0, x]) and an axis       *)
(* pressure datum Pax, the moment-form Qs, Ns of (4.16) (ns_bp_Qm, ns_bp_Nm *)
(* with Pi = Pax + Cp) satisfy (X^2 F Qs)_X = X F Sq and (X Ns)_X = Sn, the  *)
(* sources (4.9) with W in moment form ns_bp_Wm (paper (4.9), (4.10)).       *)
(* Route: the fundamental theorem of calculus for the five integrals, the   *)
(* symmetry of mixed partials, and REAL_DIFF_TAC with the derivative facts  *)
(* of the assumptions as extra atoms (NS_T46MF_DIFF_TAC).                    *)
(* ========================================================================= *)

needs "src/ns_t46_l49r_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Fragment m1: the lemmas and NS_T46L49R_MF_ODE.                           *)
(* ------------------------------------------------------------------------- *)

(* Copied from ns_p55_l52.ml (NS_P55L52_DIST_VEC2_X, _ETA), renamed. *)
let NS_T46MF_DIST_VEC2_X = prove
 (`!a b eta. dist(vector[a;eta]:real^2, vector[b;eta]) = abs(a - b)`,
  REWRITE_TAC[dist; vector_norm; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  REWRITE_TAC[GSYM REAL_POW_2; POW_2_SQRT_ABS]);;

let NS_T46MF_DIST_VEC2_ETA = prove
 (`!Y e eta. dist(vector[Y;e]:real^2, vector[Y;eta]) = abs(e - eta)`,
  REWRITE_TAC[dist; vector_norm; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_LID] THEN
  REWRITE_TAC[GSYM REAL_POW_2; POW_2_SQRT_ABS]);;

(* Points of an open set: a neighbourhood along both coordinate lines.     *)
let NS_T46MF_OPEN_LINES = prove
 (`!V x e. open V /\ vector[x;e]:real^2 IN V
           ==> ?d. &0 < d /\ (!t. abs(t - x) < d ==> vector[t;e] IN V) /\
                   (!s. abs(s - e) < d ==> vector[x;s] IN V)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[x;e]:real^2` o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ONCE_REWRITE_TAC[DIST_SYM] THEN
  ASM_REWRITE_TAC[NS_T46MF_DIST_VEC2_X; NS_T46MF_DIST_VEC2_ETA]);;

(* FTC for a moment with an integrand continuous at x and integrable on      *)
(* every [0, x'] with (x', e) in V (V open, inside x > 0).                    *)
let NS_T46MF_FTC = prove
 (`!V (f:real->real->real) x e.
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ vector[x;e] IN V /\
     (!x'. vector[x';e] IN V ==> (\t. f t e) real_integrable_on real_interval[&0,x']) /\
     (\t. f t e) real_continuous (atreal x)
     ==> ((\t. real_integral (real_interval[&0,t]) (\s. f s e)) has_real_derivative f x e)
         (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `x:real`; `e:real`] NS_T46MF_OPEN_LINES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[x;e]:real^2`) THEN ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. (f:real->real->real) t e) real_integrable_on real_interval[&0,x + d / &2]`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. (f:real->real->real) t e`; `&0`; `x + d / &2`; `x:real`]
         REAL_INTEGRAL_HAS_REAL_DERIVATIVE_POINTWISE) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
  DISCH_THEN(MP_TAC o SPEC `real_interval(&0,x + d / &2)`) THEN
  REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

(* The X-partial of a cumulative-integral map is its integrand.            *)
let NS_T46MF_MMAP_PX = prove
 (`!V (m:real->real->real) (f:real->real->real) x e.
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ smooth_map_on V (ns_bp_mmap m) /\
     (!X eta. m X eta = real_integral (real_interval[&0,X]) (\s. f s eta)) /\
     vector[x;e] IN V /\
     (!x'. vector[x';e] IN V ==> (\t. f t e) real_integrable_on real_interval[&0,x']) /\
     (\t. f t e) real_continuous (atreal x)
     ==> ns_pX (ns_bp_mmap m) x e = f x e`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\t. ns_pv (ns_bp_mmap (m:real->real->real)) t e` THEN
  EXISTS_TAC `x:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_pv; ns_bp_mmap; VECTOR_2; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46MF_FTC THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]]);;

(* Its mixed partial (X after eta) is the eta-derivative of the integrand.  *)
let NS_T46MF_MMAP_MIXED = prove
 (`!V (m:real->real->real) (f:real->real->real) x e fe.
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ smooth_map_on V (ns_bp_mmap m) /\
     (!X eta. m X eta = real_integral (real_interval[&0,X]) (\s. f s eta)) /\
     vector[x;e] IN V /\
     (!x' e'. vector[x';e'] IN V
              ==> (\t. f t e') real_integrable_on real_interval[&0,x'] /\
                  (\t. f t e') real_continuous (atreal x')) /\
     ((\s. f x s) has_real_derivative fe) (atreal e)
     ==> ns_pX (partial_derivative 2 (ns_bp_mmap m)) x e = fe`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pX (partial_derivative 2 (ns_bp_mmap m)) x e =
                ns_peta (partial_derivative 1 (ns_bp_mmap (m:real->real->real))) x e`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pX; ns_peta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    UNDISCH_TAC `smooth_map_on V (ns_bp_mmap (m:real->real->real))` THEN
    SIMP_TAC[smooth_map_on];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\s. (f:real->real->real) x s` THEN EXISTS_TAC `e:real` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `x:real`; `e:real`] NS_T46MF_OPEN_LINES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\s. ns_pv (partial_derivative 1 (ns_bp_mmap (m:real->real->real))) x s` THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[NSMF_PV_PARTIAL] THEN
    MATCH_MP_TAC NS_T46MF_MMAP_PX THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]]);;

(* Profile values are continuous along both coordinate lines.               *)
let NS_T46MF_PV_CONT_AT = prove
 (`!V (g:real^2->real^1) x e.
     open V /\ smooth_map_on V g /\ vector[x;e] IN V
     ==> (\t. ns_pv g t e) real_continuous (atreal x) /\
         (\s. ns_pv g x s) real_continuous (atreal e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN
  ASM_MESON_TAC[NSMF_PV_DERIV_X; NSMF_PV_DERIV_ETA]);;

(* Continuity in t of the five integrands of (4.15) at points of V.          *)
let NS_T46MF_INTEG_CONT = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) x e.
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ smooth_map_on V Fp /\
     smooth_map_on V U /\ vector[x;e] IN V
     ==> (\t. ns_pv U t e) real_continuous (atreal x) /\
         (\t. ns_profH Fp t e) real_continuous (atreal x) /\
         (\t. ns_pv U t e * ns_profH Fp t e) real_continuous (atreal x) /\
         (\t. ns_pv U t e pow 2 - ns_profE Fp t e pow 2 / &2) real_continuous (atreal x) /\
         (\t. ns_pv Fp t e pow 2) real_continuous (atreal x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[x;e]:real^2`) THEN ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `x:real`; `e:real`]
         NS_T46MF_PV_CONT_AT) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `x:real`; `e:real`]
         NS_T46MF_PV_CONT_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(\t. &2 * t) real_continuous (atreal x)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN REWRITE_TAC[REAL_CONTINUOUS_AT_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `(\t. ns_profH (Fp:real^2->real^1) t e) real_continuous (atreal x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_profH; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. sqrt(&2 * t)) real_continuous (atreal x)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_SQRT_COMPOSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_POW THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_RMUL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_POW THEN REWRITE_TAC[ns_profE] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_CONTINUOUS_POW THEN ASM_REWRITE_TAC[]]);;

(* REAL_DIFF_TAC with the derivative facts among the assumptions as extra   *)
(* atoms, prepended to the differentiation database for this call only.     *)
let NS_T46MF_DIFF_TAC : tactic = fun (asl,w as g) ->
  let is_deriv = can (term_match [] `(f has_real_derivative f') net`) in
  let atoms = map snd (filter (fun (_,th) -> is_deriv (concl th)) asl) in
  let save = !real_differentiation_theorems in
  real_differentiation_theorems := atoms @ save;
  let res = try REAL_DIFF_TAC g
            with e -> (real_differentiation_theorems := save; raise e) in
  real_differentiation_theorems := save; res;;

(* The eta-derivatives of the five integrands at fixed x.                    *)
let NS_T46MF_INTEG_ETA = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) x e.
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ smooth_map_on V Fp /\
     smooth_map_on V U /\ vector[x;e] IN V
     ==> ((\s. ns_pv U x s) has_real_derivative ns_peta U x e) (atreal e) /\
         ((\s. ns_profH Fp x s) has_real_derivative &2 * x * ns_peta Fp x e) (atreal e) /\
         ((\s. ns_pv U x s * ns_profH Fp x s) has_real_derivative
          ns_peta U x e * ns_profH Fp x e + ns_pv U x e * &2 * x * ns_peta Fp x e) (atreal e) /\
         ((\s. ns_pv U x s pow 2 - ns_profE Fp x s pow 2 / &2) has_real_derivative
          &2 * ns_pv U x e * ns_peta U x e - &2 * x * ns_pv Fp x e * ns_peta Fp x e)
         (atreal e) /\
         ((\s. ns_pv Fp x s pow 2) has_real_derivative
          &2 * ns_pv Fp x e * ns_peta Fp x e) (atreal e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[x;e]:real^2`) THEN ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\s. ns_pv (U:real^2->real^1) x s) has_real_derivative ns_peta U x e) (atreal e) /\
                ((\s. ns_pv (Fp:real^2->real^1) x s) has_real_derivative ns_peta Fp x e) (atreal e)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_profH; ns_profE] THEN REPEAT CONJ_TAC THEN
  NS_T46MF_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  UNDISCH_TAC `sqrt(&2 * x) pow 2 = &2 * x` THEN CONV_TAC REAL_RING);;

let NS_T46MF_DETA_EQ = prove
 (`!(m:real->real->real) X eta. ns_bp_deta m X eta = ns_peta (ns_bp_mmap m) X eta`,
  REWRITE_TAC[ns_bp_deta; ns_peta]);;

(* The X-derivatives of the five cumulative integrals and of the four       *)
(* eta-partials in the moment form (FTC and symmetry of mixed partials).     *)
let NS_T46MF_MOM_DERIVS = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) X eta.
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ ns_bp_msmooth V Fp U /\
     (!x e. vector[x; e] IN V ==> ns_l49r_integ Fp U x e) /\ vector[X;eta] IN V
     ==> ((\x. ns_momM U x eta) has_real_derivative ns_pv U X eta) (atreal X) /\
         ((\x. ns_bp_deta (ns_momM U) x eta) has_real_derivative ns_peta U X eta) (atreal X) /\
         ((\x. ns_momI Fp x eta) has_real_derivative ns_profH Fp X eta) (atreal X) /\
         ((\x. ns_bp_deta (ns_momI Fp) x eta) has_real_derivative
          &2 * X * ns_peta Fp X eta) (atreal X) /\
         ((\x. ns_momJ Fp U x eta) has_real_derivative
          ns_pv U X eta * ns_profH Fp X eta) (atreal X) /\
         ((\x. ns_bp_deta (ns_momJ Fp U) x eta) has_real_derivative
          ns_peta U X eta * ns_profH Fp X eta + ns_pv U X eta * &2 * X * ns_peta Fp X eta)
         (atreal X) /\
         ((\x. ns_momS Fp U x eta) has_real_derivative
          ns_pv U X eta pow 2 - ns_profE Fp X eta pow 2 / &2) (atreal X) /\
         ((\x. ns_bp_deta (ns_momS Fp U) x eta) has_real_derivative
          &2 * ns_pv U X eta * ns_peta U X eta - &2 * X * ns_pv Fp X eta * ns_peta Fp X eta)
         (atreal X) /\
         ((\x. ns_momCp Fp x eta) has_real_derivative ns_pv Fp X eta pow 2) (atreal X)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_msmooth; ns_l49r_integ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x e. vector[x;e] IN (V:real^2->bool)
          ==> (\t. ns_pv (U:real^2->real^1) t e) real_continuous (atreal x) /\
              (\t. ns_profH (Fp:real^2->real^1) t e) real_continuous (atreal x) /\
              (\t. ns_pv U t e * ns_profH Fp t e) real_continuous (atreal x) /\
              (\t. ns_pv U t e pow 2 - ns_profE Fp t e pow 2 / &2) real_continuous (atreal x) /\
              (\t. ns_pv Fp t e pow 2) real_continuous (atreal x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46MF_INTEG_CONT THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `X:real`; `eta:real`] NS_T46MF_INTEG_ETA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[NS_T46MF_DETA_EQ] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_momM] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\s e. ns_pv (U:real^2->real^1) s e`; `X:real`; `eta:real`] NS_T46MF_FTC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_bp_mmap (ns_momM (U:real^2->real^1))`;
                   `X:real`; `eta:real`] NSMF_PETA_DERIV_X) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_T46MF_MMAP_MIXED THEN
    EXISTS_TAC `V:real^2->bool` THEN EXISTS_TAC `\s e. ns_pv (U:real^2->real^1) s e` THEN
    ASM_SIMP_TAC[ns_momM];
    REWRITE_TAC[ns_momI] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\s e. ns_profH (Fp:real^2->real^1) s e`; `X:real`; `eta:real`] NS_T46MF_FTC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_bp_mmap (ns_momI (Fp:real^2->real^1))`;
                   `X:real`; `eta:real`] NSMF_PETA_DERIV_X) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_T46MF_MMAP_MIXED THEN
    EXISTS_TAC `V:real^2->bool` THEN EXISTS_TAC `\s e. ns_profH (Fp:real^2->real^1) s e` THEN
    ASM_SIMP_TAC[ns_momI];
    REWRITE_TAC[ns_momJ] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\s e. ns_pv (U:real^2->real^1) s e * ns_profH (Fp:real^2->real^1) s e`; `X:real`; `eta:real`] NS_T46MF_FTC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_bp_mmap (ns_momJ (Fp:real^2->real^1) (U:real^2->real^1))`;
                   `X:real`; `eta:real`] NSMF_PETA_DERIV_X) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_T46MF_MMAP_MIXED THEN
    EXISTS_TAC `V:real^2->bool` THEN
    EXISTS_TAC `\s e. ns_pv (U:real^2->real^1) s e * ns_profH (Fp:real^2->real^1) s e` THEN
    ASM_SIMP_TAC[ns_momJ];
    REWRITE_TAC[ns_momS] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\s e. ns_pv (U:real^2->real^1) s e pow 2 - ns_profE (Fp:real^2->real^1) s e pow 2 / &2`; `X:real`; `eta:real`] NS_T46MF_FTC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`V:real^2->bool`; `ns_bp_mmap (ns_momS (Fp:real^2->real^1) (U:real^2->real^1))`;
                   `X:real`; `eta:real`] NSMF_PETA_DERIV_X) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_T46MF_MMAP_MIXED THEN
    EXISTS_TAC `V:real^2->bool` THEN
    EXISTS_TAC `\s e. ns_pv (U:real^2->real^1) s e pow 2 -
                      ns_profE (Fp:real^2->real^1) s e pow 2 / &2` THEN
    ASM_SIMP_TAC[ns_momS];
    REWRITE_TAC[ns_momCp] THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `\s e. ns_pv (Fp:real^2->real^1) s e pow 2`; `X:real`; `eta:real`] NS_T46MF_FTC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* The canonical pressure Pi = Pax + Cp: smooth, Pi_X = F^2, and the         *)
(* X-derivatives of Pi and of Pi_eta along the X-line.                       *)
let NS_T46MF_PRESS = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) (Pax:real->real) X eta.
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ ns_bp_msmooth V Fp U /\
     (!x e. vector[x; e] IN V ==> ns_l49r_integ Fp U x e) /\
     smooth_map_on V (\w:real^2. lift(Pax(w$2))) /\ vector[X;eta] IN V
     ==> smooth_map_on V (ns_bp_press Pax Fp) /\
         (!x e. vector[x;e] IN V ==> ns_pX (ns_bp_press Pax Fp) x e = ns_pv Fp x e pow 2) /\
         ((\x. ns_pv (ns_bp_press Pax Fp) x eta) has_real_derivative ns_pv Fp X eta pow 2)
         (atreal X) /\
         ((\x. ns_peta (ns_bp_press Pax Fp) x eta) has_real_derivative
          &2 * ns_pv Fp X eta * ns_peta Fp X eta) (atreal X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on V (Fp:real^2->real^1) /\ smooth_map_on V (U:real^2->real^1) /\
                smooth_map_on V (ns_bp_mmap (ns_momCp (Fp:real^2->real^1)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_msmooth V (Fp:real^2->real^1) (U:real^2->real^1)` THEN
    SIMP_TAC[ns_bp_msmooth];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_bp_press (Pax:real->real) (Fp:real^2->real^1))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_bp_press (Pax:real->real) (Fp:real^2->real^1) =
                  (\w. lift(drop((\w:real^2. lift(Pax(w$2))) w) +
                            drop(ns_bp_mmap (ns_momCp Fp) w)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_bp_press; ns_bp_mmap; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x e. vector[x;e] IN (V:real^2->bool)
          ==> ((\t. ns_pv (ns_bp_press (Pax:real->real) (Fp:real^2->real^1)) t e)
               has_real_derivative ns_pv Fp x e pow 2) (atreal x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                   `x:real`; `e:real`] NS_T46MF_MOM_DERIVS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pv; ns_bp_press; VECTOR_2; LIFT_DROP] THEN
    REWRITE_TAC[GSYM ns_pv] THEN
    SUBGOAL_THEN `ns_pv (Fp:real^2->real^1) x e pow 2 = &0 + ns_pv Fp x e pow 2`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x e. vector[x;e] IN (V:real^2->bool)
          ==> ns_pX (ns_bp_press (Pax:real->real) (Fp:real^2->real^1)) x e =
              ns_pv Fp x e pow 2`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    EXISTS_TAC `\t. ns_pv (ns_bp_press (Pax:real->real) (Fp:real^2->real^1)) t e` THEN
    EXISTS_TAC `x:real` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `ns_bp_press (Pax:real->real) (Fp:real^2->real^1)`;
                 `X:real`; `eta:real`] NSMF_PETA_DERIV_X) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ns_pX (partial_derivative 2 (ns_bp_press (Pax:real->real) (Fp:real^2->real^1))) X eta =
    ns_peta (partial_derivative 1 (ns_bp_press Pax Fp)) X eta`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pX; ns_peta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    UNDISCH_TAC `smooth_map_on V (ns_bp_press (Pax:real->real) (Fp:real^2->real^1))` THEN
    SIMP_TAC[smooth_map_on];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  EXISTS_TAC `\s. ns_pv (Fp:real^2->real^1) X s pow 2` THEN EXISTS_TAC `eta:real` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `X:real`; `eta:real`] NS_T46MF_OPEN_LINES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\s. ns_pv (partial_derivative 1
                    (ns_bp_press (Pax:real->real) (Fp:real^2->real^1))) X s` THEN
    EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[NSMF_PV_PARTIAL] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NSMF_PV_DERIV_ETA THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
    MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                   `X:real`; `eta:real`] NS_T46MF_INTEG_ETA) THEN
    ASM_SIMP_TAC[]]);;

(* The moment-form ODEs.                                                   *)
let NS_T46L49R_MF_ODE = prove
 (`!V h (Fp:real^2->real^1) (U:real^2->real^1) (Pax:real->real) X eta.
     open V /\ V SUBSET {w:real^2 | &0 < w$1} /\ ns_bp_msmooth V Fp U /\
     (!x e. vector[x; e] IN V ==> ns_l49r_integ Fp U x e) /\
     smooth_map_on V (\w:real^2. lift(Pax(w$2))) /\
     vector[X; eta] IN V /\ ~(ns_pv Fp X eta = &0)
     ==> ((\x. x pow 2 * ns_pv Fp x eta * ns_bp_Qm h Fp U x eta) has_real_derivative
          (X * ns_pv Fp X eta *
           (--(ns_bp_Wm h U X eta * ns_profl Fp X eta) -
            h * (&1 - &2 * eta * ns_pv U X eta) -
            ns_profHc h U X eta * ns_peta Fp X eta / ns_pv Fp X eta))) (atreal X) /\
         ((\x. x * ns_bp_Nm h Fp U (ns_bp_press Pax Fp) x eta) has_real_derivative
          (--(ns_bp_Wm h U X eta * X * ns_pX U X eta) -
           (&1 / &2 + h) * (&1 - &2 * eta * ns_pv U X eta) * ns_pv U X eta -
           ns_profHc h U X eta * ns_peta U X eta -
           ns_dd eta * ns_peta (ns_bp_press Pax Fp) X eta +
           &4 * (&1 / &2 + h) * eta * ns_pv (ns_bp_press Pax Fp) X eta +
           &2 * eta * X * ns_pX (ns_bp_press Pax Fp) X eta)) (atreal X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[X;eta]:real^2`) THEN ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (Fp:real^2->real^1) /\ smooth_map_on V (U:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_bp_msmooth V (Fp:real^2->real^1) (U:real^2->real^1)` THEN
    SIMP_TAC[ns_bp_msmooth];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `X:real`; `eta:real`] NS_T46MF_MOM_DERIVS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pax:real->real`; `X:real`; `eta:real`] NS_T46MF_PRESS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\x. ns_pv (Fp:real^2->real^1) x eta) has_real_derivative ns_pX Fp X eta)
                  (atreal X) /\
                ((\x. ns_pv (U:real^2->real^1) x eta) has_real_derivative ns_pX U X eta)
                  (atreal X)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSMF_PV_DERIV_X THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `X:real`; `eta:real`] NS_T46MF_OPEN_LINES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?d2. &0 < d2 /\ !x. abs(x - X) < d2 ==> ~(ns_pv (Fp:real^2->real^1) x eta = &0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x. ns_pv (Fp:real^2->real^1) x eta`; `ns_pX (Fp:real^2->real^1) X eta`; `X:real`]
           HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL) THEN
    ASM_REWRITE_TAC[real_continuous_atreal] THEN
    DISCH_THEN(MP_TAC o SPEC `abs(ns_pv (Fp:real^2->real^1) X eta) / &2`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d2:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * X) pow 2 = &2 * X` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC
     `\x. --(x pow 2 * ns_pv (Fp:real^2->real^1) x eta) +
          x * ns_pv Fp x eta *
          (&2 * (&1 / &2 - h) * eta * ns_momM (U:real^2->real^1) x eta +
           ns_dd eta * ns_bp_deta (ns_momM U) x eta) +
          ((&1 - h) * ns_momI Fp x eta - (&1 / &2 - h) * eta * ns_bp_deta (ns_momI Fp) x eta -
           ns_dd eta * ns_bp_deta (ns_momJ Fp U) x eta +
           &2 * (h - (&1 / &2 - h)) * eta * ns_momJ Fp U x eta) / &2` THEN
    EXISTS_TAC `min d1 d2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
       [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1}` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `vector[x;eta]:real^2`) THEN REWRITE_TAC[VECTOR_2] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `~(ns_pv (Fp:real^2->real^1) x eta = &0)` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ns_bp_Qm; ns_bp_Wm; ns_profH] THEN
      UNDISCH_TAC `~(ns_pv (Fp:real^2->real^1) x eta = &0)` THEN
      UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
      NS_T46MF_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[ns_bp_Wm; ns_profl; ns_profHc; ns_profH] THEN
      UNDISCH_TAC `~(ns_pv (Fp:real^2->real^1) X eta = &0)` THEN
      UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC
     `\x. --((x - (&2 * (&1 / &2 - h) * eta * ns_momM (U:real^2->real^1) x eta +
                   ns_dd eta * ns_bp_deta (ns_momM U) x eta)) * ns_pv U x eta) +
          (&1 / &2 - h) * (ns_momM U x eta - eta * ns_bp_deta (ns_momM U) x eta) +
          &4 * h * eta * ns_momS (Fp:real^2->real^1) U x eta -
          ns_dd eta * ns_bp_deta (ns_momS Fp U) x eta +
          x * (&4 * (&1 / &2 + h) * eta * ns_pv (ns_bp_press Pax Fp) x eta -
               ns_dd eta * ns_peta (ns_bp_press Pax Fp) x eta)` THEN
    EXISTS_TAC `d1:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
       [UNDISCH_TAC `V SUBSET {w:real^2 | &0 < w$1}` THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `vector[x;eta]:real^2`) THEN REWRITE_TAC[VECTOR_2] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ns_bp_Nm; ns_bp_Wm] THEN
      UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
      NS_T46MF_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[ns_bp_Wm; ns_profHc; ns_profH; ns_profE; REAL_POW_MUL] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD]]);;

