(* ========================================================================= *)
(* Unit ns_pf_rankupd: Lemma 8.8 of the paper, the mean rank update (Section *)
(* 8.6): the five-row correction of the defects P, J_theta, J_z by           *)
(* Y-independent mean increments built from the fixed bumps of Lemma 8.7     *)
(* (ns_pf_meanfix, NS_PF_MEANFIX_FIVE_ROWS_CHART).  The chart-compatibility  *)
(* layer is ns_pf_rankupd_views.ml; the radial class tools and Prop 8.3 come *)
(* from ns_pf_radial_l82.ml, the exact mean updates from ns_pf_state_p81.ml, *)
(* and the P8.1 class bookkeeping NS_PF_MEAN_UPDATE_CLASSES from             *)
(* ns_pf_mean_update.ml.                                                     *)
(* ========================================================================= *)

needs "src/ns_pf_rankupd_views.ml";;
needs "src/ns_pf_radial_l82.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_mean_update.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f2: the Lemma 8.7 coefficients in chart form (as in              *)
(* NS_PF_MEANFIX_FIVE_ROWS_CHART) and in physical form, and their scaling:   *)
(* the band-n chart coefficient of the band-n normalization of a physical    *)
(* target is Q_n^A times the physical coefficient (paper, Lemma 8.7 Step 3). *)
(* ========================================================================= *)

(* The patch amplitude a(eta) = 2^(1/2 + lambda) c_patch / (1 + eta^2).       *)
let ns_pfru_amp = new_definition
 `ns_pfru_amp (c:ns69ctx) eta =
    &2 rpow (&1 / &2 + ns69_lam c) * ns69_cpatch c * inv(&1 + eta pow 2)`;;

(* Chart coefficient u_j at a chart point y = (Z, T) for targets (P, J, J'). *)
let ns_pfru_ucoef = new_definition
 `ns_pfru_ucoef (c:ns69ctx) (m:num->num->real) Pt Jth Jz (y:real^2) j =
    (m j 1 * Pt + m j 2 * (Jth / sqrt(ns_q (ns69_h c) (y$1) (y$2)) pow 3) +
     m j 3 * (Jz / sqrt(ns_q (ns69_h c) (y$1) (y$2)) pow 2)) /
    (ns_q (ns69_h c) (y$1) (y$2) rpow (--(ns_aexp (ns69_h c))) *
     ns_pfru_amp c (y$1 / ns_q (ns69_h c) (y$1) (y$2) rpow ns_dexp (ns69_h c)))`;;

(* Physical coefficient U_j at a physical point w = (z, t) for physical      *)
(* targets Dp(w).                                                            *)
let ns_pfru_pcoef = new_definition
 `ns_pfru_pcoef (c:ns69ctx) (m:num->num->real) (Dp:real^2->real^3) j (w:real^2) =
    (m j 1 * Dp w$1 + m j 2 * (Dp w$2 / sqrt(ns_pfru_q (ns69_h c) w) pow 3) +
     m j 3 * (Dp w$3 / sqrt(ns_pfru_q (ns69_h c) w) pow 2)) /
    (ns_pfru_q (ns69_h c) w rpow (--(ns_aexp (ns69_h c))) *
     ns_pfru_amp c (w$1 / ns_pfru_q (ns69_h c) w rpow ns_dexp (ns69_h c)))`;;

(* ------------------------------------------------------------------------- *)
(* Scaling.                                                                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_SQRT_POW3_MUL = prove
 (`!a b. &0 <= a /\ &0 <= b ==> sqrt(a * b) pow 3 = sqrt a pow 3 * sqrt b pow 3`,
  SIMP_TAC[SQRT_MUL; REAL_POW_MUL]);;

let NS_PF_RANKUPD_RPOW_HALF3 = prove
 (`!Q. &0 < Q ==> Q rpow (&3 / &2) = sqrt Q pow 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&3 / &2 = &1 / &2 * &3` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_RPOW; REAL_LT_IMP_LE; RPOW_SQRT; RPOW_POW]);;

(* The band-n chart coefficient of the band-n normalized targets is Q^A     *)
(* times the physical coefficient at the physical point.                     *)
let NS_PF_RANKUPD_COEF_SCALE = prove
 (`!(c:ns69ctx) m (Dp:real^2->real^3) n x j.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < x$3 /\ &0 < ns_qs (ns69_h c) x
     ==> ns_bQ n rpow ns_aexp (ns69_h c) *
         ns_pfru_pcoef c m Dp j (ns_pfru_mzt (ns_unchart (ns69_h c) n x)) =
         ns_pfru_ucoef c m
           (ns_pfru_scale (ns69_h c) n (Dp (ns_pfru_mzt (ns_unchart (ns69_h c) n x)))$1)
           (ns_pfru_scale (ns69_h c) n (Dp (ns_pfru_mzt (ns_unchart (ns69_h c) n x)))$2)
           (ns_pfru_scale (ns69_h c) n (Dp (ns_pfru_mzt (ns_unchart (ns69_h c) n x)))$3)
           (vector[x$2; x$3]) j`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h = ns69_h c` THEN
  ABBREV_TAC `w = ns_pfru_mzt (ns_unchart h n x)` THEN
  ABBREV_TAC `Q = ns_bQ n` THEN
  ABBREV_TAC `qs = ns_qs h x` THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL [EXPAND_TAC "Q" THEN REWRITE_TAC[NS_PF_RANKUPD_BQ_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfru_q h w = Q * qs` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w"; "Q"; "qs"] THEN MATCH_MP_TAC NS_PF_RANKUPD_Q_UNCHART THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:real^2)$1 = Q rpow ns_dexp h * (x:real^3)$2` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["w"; "Q"] THEN REWRITE_TAC[NS_PF_RANKUPD_MZT_UNCHART; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_q h ((x:real^3)$2) (x$3) = qs`
    ASSUME_TAC THENL [EXPAND_TAC "qs" THEN REWRITE_TAC[ns_qs]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfru_pcoef; ns_pfru_ucoef; ns_pfru_scale; VECTOR_3] THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN
  SUBGOAL_THEN `&0 < Q rpow ns_dexp h /\ &0 < qs rpow ns_dexp h /\
                &0 < Q rpow ns_aexp h /\ &0 < qs rpow ns_aexp h /\
                &0 < sqrt Q /\ &0 < sqrt qs` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(Q rpow ns_dexp h * (x:real^3)$2) / (Q * qs) rpow ns_dexp h =
                x$2 / qs rpow ns_dexp h`
    SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_MUL] THEN
    MAP_EVERY (fun t -> MP_TAC(ASSUME t))
      [`&0 < Q rpow ns_dexp h`; `&0 < qs rpow ns_dexp h`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `am = ns_pfru_amp c ((x:real^3)$2 / qs rpow ns_dexp h)` THEN
  SUBGOAL_THEN `sqrt(Q * qs) pow 3 = sqrt Q pow 3 * sqrt qs pow 3 /\
                sqrt(Q * qs) pow 2 = Q * qs /\ sqrt qs pow 2 = qs` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RANKUPD_SQRT_POW3_MUL; REAL_LT_IMP_LE; SQRT_POW_2; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Q * qs) rpow --(ns_aexp h) = inv(Q rpow ns_aexp h) * inv(qs rpow ns_aexp h) /\
                qs rpow --(ns_aexp h) = inv(qs rpow ns_aexp h)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_MUL; RPOW_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `Q rpow (&2 * ns_aexp h) = Q rpow ns_aexp h * Q rpow ns_aexp h /\
                Q rpow (&2 * ns_aexp h - &3 / &2) =
                (Q rpow ns_aexp h * Q rpow ns_aexp h) / sqrt Q pow 3 /\
                Q rpow (&2 * ns_aexp h - &1) = (Q rpow ns_aexp h * Q rpow ns_aexp h) / Q`
    STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `Q rpow (&2 * ns_aexp h) = Q rpow ns_aexp h * Q rpow ns_aexp h` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_SUB; GSYM NS_PF_RANKUPD_RPOW_HALF3] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `am = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; real_div; REAL_INV_0; REAL_MUL_LZERO]; ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ASSUME t))
    [`~(am = &0)`; `&0 < Q`; `&0 < qs`; `&0 < Q rpow ns_aexp h`; `&0 < qs rpow ns_aexp h`;
     `&0 < sqrt Q`; `&0 < sqrt qs`] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The increments of a physical target field Dp: the azimuthal velocity dv  *)
(* (bumps 0, 1, 2), the axial target gd (bumps 3, 4) and the azimuthal      *)
(* stream potential dPsi = (1/r) int_0^r rho gd(rho) d rho = (q / r) sum_j  *)
(* U_j E_j(r / sqrt q), E_j(x) = int_0^x u eta_j(u) du; all Y-independent,   *)
(* zero at the axis and outside the region covered by the bands n >= n0.    *)
(* ------------------------------------------------------------------------- *)

let ns_pfru_E = new_definition
 `ns_pfru_E (eta:num->real->real) j x = real_integral (real_interval[&0,x]) (\u. u * eta j u)`;;

let ns_pfru_on = new_definition
 `ns_pfru_on h n0 (p:real^(3,2)finite_sum) <=>
    &0 < (fstcart p)$1 /\ ns_pfru_mzt (fstcart p) IN ns_pfru_reg h n0`;;

let ns_pfru_dv = new_definition
 `ns_pfru_dv (c:ns69ctx) n0 (eta:num->real->real) (m:num->num->real) (Dp:real^2->real^3) =
    \p:real^(3,2)finite_sum.
      if ns_pfru_on (ns69_h c) n0 p
      then lift(ns_pfru_pcoef c m Dp 0 (ns_pfru_mzt (fstcart p)) *
                eta 0 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))) +
                ns_pfru_pcoef c m Dp 1 (ns_pfru_mzt (fstcart p)) *
                eta 1 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))) +
                ns_pfru_pcoef c m Dp 2 (ns_pfru_mzt (fstcart p)) *
                eta 2 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))))
      else vec 0`;;

let ns_pfru_gd = new_definition
 `ns_pfru_gd (c:ns69ctx) n0 (eta:num->real->real) (m:num->num->real) (Dp:real^2->real^3) =
    \p:real^(3,2)finite_sum.
      if ns_pfru_on (ns69_h c) n0 p
      then lift(ns_pfru_pcoef c m Dp 3 (ns_pfru_mzt (fstcart p)) *
                eta 3 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))) +
                ns_pfru_pcoef c m Dp 4 (ns_pfru_mzt (fstcart p)) *
                eta 4 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))))
      else vec 0`;;

let ns_pfru_dpsi = new_definition
 `ns_pfru_dpsi (c:ns69ctx) n0 (eta:num->real->real) (m:num->num->real) (Dp:real^2->real^3) =
    \p:real^(3,2)finite_sum.
      if ns_pfru_on (ns69_h c) n0 p
      then lift(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)) / (fstcart p)$1 *
                (ns_pfru_pcoef c m Dp 3 (ns_pfru_mzt (fstcart p)) *
                 ns_pfru_E eta 3 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))) +
                 ns_pfru_pcoef c m Dp 4 (ns_pfru_mzt (fstcart p)) *
                 ns_pfru_E eta 4 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p))))))
      else vec 0`;;

(* Y-independence (the translation acts on the torus slot only).             *)
let NS_PF_RANKUPD_INCR_TSHIFT = prove
 (`!(c:ns69ctx) n0 eta m Dp a p.
     ns_pfru_dv c n0 eta m Dp (ns_tshift a p) = ns_pfru_dv c n0 eta m Dp p /\
     ns_pfru_gd c n0 eta m Dp (ns_tshift a p) = ns_pfru_gd c n0 eta m Dp p /\
     ns_pfru_dpsi c n0 eta m Dp (ns_tshift a p) = ns_pfru_dpsi c n0 eta m Dp p`,
  REWRITE_TAC[ns_pfru_dv; ns_pfru_gd; ns_pfru_dpsi; ns_pfru_on; ns_tshift; FSTCART_PASTECART]);;

(* Chart points of band n >= n0 are covered.                                 *)
let NS_PF_RANKUPD_CDOM_ON = prove
 (`!h n0 n (x:real^3) H.
     n0 <= n /\ x IN ns_cdom h
     ==> ns_pfru_on h n0 (pastecart (ns_unchart h n x) H) /\
         (ns_unchart h n x)$1 = sqrt(ns_bQ n) * x$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ns_unchart h n x)$1 = sqrt(ns_bQ n) * (x:real^3)$1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_unchart; VECTOR_3]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pfru_on; FSTCART_PASTECART; ns_pfru_reg; IN_ELIM_THM] THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM; ns_qs] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT; NS_PF_RANKUPD_BQ_POS]; ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[NS_PF_RANKUPD_ZT_UNCHART] THEN
  ASM_REWRITE_TAC[ns_ztdom; IN_ELIM_THM; VECTOR_2]);;

(* Band-n targets at the chart point x and the chart coefficients.         *)
let ns_pfru_btgt = new_definition
 `ns_pfru_btgt (c:ns69ctx) n (Dp:real^2->real^3) (x:real^3) =
    ns_pfru_scale (ns69_h c) n (Dp (ns_pfru_mzt (ns_unchart (ns69_h c) n x)))`;;

let ns_pfru_bu = new_definition
 `ns_pfru_bu (c:ns69ctx) (m:num->num->real) n (Dp:real^2->real^3) (x:real^3) j =
    ns_pfru_ucoef c m (ns_pfru_btgt c n Dp x$1) (ns_pfru_btgt c n Dp x$2) (ns_pfru_btgt c n Dp x$3)
                  (vector[x$2; x$3]) j`;;

(* The chart scale relation used in the views.                               *)
let NS_PF_RANKUPD_VIEW_PREP = prove
 (`!h n0 n (x:real^3) H.
     &0 < h /\ h < &1 / &2 /\ n0 <= n /\ x IN ns_cdom h
     ==> ns_pfru_on h n0 (pastecart (ns_unchart h n x) H) /\
         ns_pfru_q h (ns_pfru_mzt (ns_unchart h n x)) = ns_bQ n * ns_qs h x /\
         (ns_unchart h n x)$1 / sqrt(ns_bQ n * ns_qs h x) = x$1 / sqrt(ns_qs h x) /\
         &0 < x$3 /\ &0 < ns_qs h x /\ &0 < x$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n0:num`; `n:num`; `x:real^3`; `H:real^2`] NS_PF_RANKUPD_CDOM_ON) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qs h x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_Q_UNCHART THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n) /\ &0 < sqrt(ns_qs h x)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; NS_PF_RANKUPD_BQ_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_MUL; REAL_LT_IMP_LE; NS_PF_RANKUPD_BQ_POS] THEN
  MAP_EVERY (fun t -> MP_TAC(ASSUME t)) [`&0 < sqrt(ns_bQ n)`; `&0 < sqrt(ns_qs h x)`] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_RANKUPD_VIEW_DV = prove
 (`!(c:ns69ctx) n0 eta m Dp n x H.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ n0 <= n /\ x IN ns_cdom (ns69_h c)
     ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp) (pastecart x H) =
         lift(ns_pfru_bu c m n Dp x 0 * eta 0 (x$1 / sqrt(ns_qs (ns69_h c) x)) +
              ns_pfru_bu c m n Dp x 1 * eta 1 (x$1 / sqrt(ns_qs (ns69_h c) x)) +
              ns_pfru_bu c m n Dp x 2 * eta 2 (x$1 / sqrt(ns_qs (ns69_h c) x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n0:num`; `n:num`; `x:real^3`;
                `ns_Jipow (ns_clev (ns69_h c) n) H`] NS_PF_RANKUPD_VIEW_PREP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_view; ns_pfru_dv; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN
  REWRITE_TAC[ns_pfru_bu; ns_pfru_btgt] THEN
  ASM_SIMP_TAC[GSYM NS_PF_RANKUPD_COEF_SCALE] THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_VIEW_GD = prove
 (`!(c:ns69ctx) n0 eta m Dp n x H.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ n0 <= n /\ x IN ns_cdom (ns69_h c)
     ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp) (pastecart x H) =
         lift(ns_pfru_bu c m n Dp x 3 * eta 3 (x$1 / sqrt(ns_qs (ns69_h c) x)) +
              ns_pfru_bu c m n Dp x 4 * eta 4 (x$1 / sqrt(ns_qs (ns69_h c) x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n0:num`; `n:num`; `x:real^3`;
                `ns_Jipow (ns_clev (ns69_h c) n) H`] NS_PF_RANKUPD_VIEW_PREP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_view; ns_pfru_gd; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN
  REWRITE_TAC[ns_pfru_bu; ns_pfru_btgt] THEN
  ASM_SIMP_TAC[GSYM NS_PF_RANKUPD_COEF_SCALE] THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_DPSI_ALG = prove
 (`!Q A qs x1 P3 P4 E3 E4.
     &0 < Q /\ &0 < x1
     ==> Q rpow (A - &1 / &2) * (Q * qs) / (sqrt Q * x1) * (P3 * E3 + P4 * E4) =
         qs / x1 * ((Q rpow A * P3) * E3 + (Q rpow A * P4) * E4)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt Q /\ sqrt Q pow 2 = Q` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `Q rpow (A - &1 / &2) = Q rpow A / sqrt Q` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB; RPOW_SQRT; REAL_LT_IMP_LE]; ALL_TAC] THEN
  UNDISCH_TAC `sqrt Q pow 2 = Q` THEN DISCH_THEN(fun th -> GEN_REWRITE_TAC
    (LAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV o LAND_CONV) [GSYM th]) THEN
  MAP_EVERY (fun t -> MP_TAC(ASSUME t)) [`&0 < sqrt Q`; `&0 < x1`] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_RANKUPD_VIEW_DPSI = prove
 (`!(c:ns69ctx) n0 eta m Dp n x H.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ n0 <= n /\ x IN ns_cdom (ns69_h c)
     ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c n0 eta m Dp)
                 (pastecart x H) =
         lift(ns_qs (ns69_h c) x / x$1 *
              (ns_pfru_bu c m n Dp x 3 * ns_pfru_E eta 3 (x$1 / sqrt(ns_qs (ns69_h c) x)) +
               ns_pfru_bu c m n Dp x 4 * ns_pfru_E eta 4 (x$1 / sqrt(ns_qs (ns69_h c) x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n0:num`; `n:num`; `x:real^3`;
                `ns_Jipow (ns_clev (ns69_h c) n) H`] NS_PF_RANKUPD_VIEW_PREP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n0:num`; `n:num`; `x:real^3`;
                `ns_Jipow (ns_clev (ns69_h c) n) H`] NS_PF_RANKUPD_CDOM_ON) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(sqrt(ns_bQ n) * (x:real^3)$1) / sqrt(ns_bQ n * ns_qs (ns69_h c) x) =
                x$1 / sqrt(ns_qs (ns69_h c) x)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ns_unchart (ns69_h c) n x$1 / sqrt(ns_bQ n * ns_qs (ns69_h c) x) =
                   x$1 / sqrt(ns_qs (ns69_h c) x)`) THEN
    REWRITE_TAC[ASSUME `ns_unchart (ns69_h c) n x$1 = sqrt(ns_bQ n) * x$1`];
    ALL_TAC] THEN
  REWRITE_TAC[ns_view; ns_pfru_dpsi; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN
  REWRITE_TAC[ns_pfru_bu; ns_pfru_btgt] THEN
  ASM_SIMP_TAC[GSYM NS_PF_RANKUPD_COEF_SCALE] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_DPSI_ALG THEN
  ASM_REWRITE_TAC[NS_PF_RANKUPD_BQ_POS]);;

print_string "NS_PF_RANKUPD_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the five rows (8.25) for the band views of the increments.   *)
(* ns_pfru_frc c eta m packages the conclusion of                            *)
(* NS_PF_MEANFIX_FIVE_ROWS_CHART (bumps eta, matrix m) with the chart        *)
(* coefficients ns_pfru_ucoef; in band n, the views of dv and gd satisfy the *)
(* five rows with the band-n normalized targets of Dp.                       *)
(* ========================================================================= *)

let ns_pfru_frc = new_definition
 `ns_pfru_frc (c:ns69ctx) (eta:num->real->real) (m:num->num->real) <=>
    (!j. smooth_map_on (:real^1) (lift o eta j o drop) /\
         (!x. ~(eta j x = &0) ==> sqrt(&2 * ns69_m1 c) < x /\ x < sqrt(&2 * ns69_m2 c))) /\
    (!n (y:real^2) Pt Jth Jz.
       y IN ns_ztdom (ns69_h c)
       ==> ns_five_rows (\R. (ns_bchart c n (vector[R; y$1; y$2]))$2)
                        (\R. (ns_bchart c n (vector[R; y$1; y$2]))$3)
                        (\R. ns_pfru_ucoef c m Pt Jth Jz y 0 *
                             eta 0 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))) +
                             ns_pfru_ucoef c m Pt Jth Jz y 1 *
                             eta 1 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))) +
                             ns_pfru_ucoef c m Pt Jth Jz y 2 *
                             eta 2 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))))
                        (\R. ns_pfru_ucoef c m Pt Jth Jz y 3 *
                             eta 3 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))) +
                             ns_pfru_ucoef c m Pt Jth Jz y 4 *
                             eta 4 (R / sqrt(ns_q (ns69_h c) (y$1) (y$2))))
                        Pt Jth Jz)`;;

let NS_PF_RANKUPD_FRC_EXISTS = prove
 (`!c:ns69ctx. ns69_fixed c ==> ?eta m. ns_pfru_frc c eta m`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_MEANFIX_FIVE_ROWS_CHART) THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:num->real->real` (X_CHOOSE_THEN `m:num->num->real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`eta:num->real->real`; `m:num->num->real`] THEN
  ASM_REWRITE_TAC[ns_pfru_frc] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_pfru_ucoef; ns_pfru_amp]);;

(* The bumps vanish at nonpositive arguments (their supports lie in         *)
(* (sqrt(2 m1), sqrt(2 m2)) with m1 > 0).                                    *)
let NS_PF_RANKUPD_FRC_ETA_NONPOS = prove
 (`!(c:ns69ctx) eta m j x.
     ns69_fixed c /\ ns_pfru_frc c eta m /\ x <= &0 ==> eta j x = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_frc] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (MP_TAC o SPEC `x:real` o CONJUNCT2 o SPEC `j:num` o CONJUNCT1) ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  MP_TAC(SPEC `&2 * ns69_m1 c` SQRT_POS_LT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MESON_TAC[REAL_LT_TRANS; REAL_NOT_LT; ASSUME `x <= &0`]);;

(* The band targets depend only on (Z, T) = (x$2, x$3).                      *)
let NS_PF_RANKUPD_BTGT_ZT = prove
 (`!(c:ns69ctx) n Dp x.
     ns_pfru_btgt c n Dp x =
     ns_pfru_scale (ns69_h c) n
       (Dp (vector[ns_bQ n rpow ns_dexp (ns69_h c) * x$2; &1 - ns_bQ n * x$3]))`,
  REWRITE_TAC[ns_pfru_btgt; NS_PF_RANKUPD_MZT_UNCHART]);;

(* The five rows only read the increments on the half-line s >= 0.         *)
let NS_PF_RANKUPD_FIVE_ROWS_EQ = prove
 (`!Vb Gb dv gd dv' gd' Pt Jth Jz.
     (!s. &0 <= s ==> dv s = dv' s) /\ (!s. &0 <= s ==> gd s = gd' s)
     ==> (ns_five_rows Vb Gb dv gd Pt Jth Jz <=> ns_five_rows Vb Gb dv' gd' Pt Jth Jz)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_five_rows] THEN
  SUBGOAL_THEN
   `!f:real->real->real->real.
      real_integral {s | &0 <= s} (\s. f s (dv s) (gd s)) =
      real_integral {s | &0 <= s} (\s. f s (dv' s) (gd' s))`
   (fun th -> MP_TAC(SPEC `\s a b:real. s pow 2 * a` th) THEN
              MP_TAC(SPEC `\s a:real b. s * b` th) THEN
              MP_TAC(SPEC `\s a b:real. &2 * Vb s / s * a` th) THEN
              MP_TAC(SPEC `\s a b. s pow 2 * (Gb s * a + Vb s * b)` th) THEN
              MP_TAC(SPEC `\s a b. &2 * s * Gb s * b - s * Vb s * a` th) THEN
              REWRITE_TAC[] THEN
              REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]) THEN
  GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The increments vanish at the axis R <= 0 of every chart.                   *)
let NS_PF_RANKUPD_VIEW_AXIS = prove
 (`!(c:ns69ctx) n0 eta m Dp n a (x:real^3) H.
     x$1 <= &0
     ==> ns_view (ns69_h c) n a (ns_pfru_dv c n0 eta m Dp) (pastecart x H) = vec 0 /\
         ns_view (ns69_h c) n a (ns_pfru_gd c n0 eta m Dp) (pastecart x H) = vec 0 /\
         ns_view (ns69_h c) n a (ns_pfru_dpsi c n0 eta m Dp) (pastecart x H) = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ns_pfru_on (ns69_h c) n0 (pastecart (ns_unchart (ns69_h c) n x)
                   (ns_Jipow (ns_clev (ns69_h c) n) H)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfru_on; FSTCART_PASTECART; ns_unchart; VECTOR_3] THEN
    MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN REWRITE_TAC[REAL_NOT_LT] THEN
    MATCH_MP_TAC(REAL_ARITH `a * x <= a * &0 ==> a * x <= &0`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE; NS_PF_RANKUPD_BQ_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_view; ns_pfru_dv; ns_pfru_gd; ns_pfru_dpsi; FSTCART_PASTECART;
                  SNDCART_PASTECART; VECTOR_MUL_RZERO]);;

let NS_PF_RANKUPD_VIEW_ROWS = prove
 (`!(c:ns69ctx) eta m n0 Dp n (y:real^2) H.
     ns69_fixed c /\ ns_pfru_frc c eta m /\ n0 <= n /\ y IN ns_ztdom (ns69_h c)
     ==> ns_five_rows (\R. (ns_bchart c n (vector[R; y$1; y$2]))$2)
                      (\R. (ns_bchart c n (vector[R; y$1; y$2]))$3)
                      (\R. drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp)
                                        (pastecart (vector[R; y$1; y$2]) H)))
                      (\R. drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp)
                                        (pastecart (vector[R; y$1; y$2]) H)))
                      (ns_pfru_btgt c n Dp (vector[&0; y$1; y$2])$1)
                      (ns_pfru_btgt c n Dp (vector[&0; y$1; y$2])$2)
                      (ns_pfru_btgt c n Dp (vector[&0; y$1; y$2])$3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `P = ns_pfru_btgt c n Dp (vector[&0; (y:real^2)$1; y$2])` THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `y:real^2`; `(P:real^3)$1`; `(P:real^3)$2`; `(P:real^3)$3`] o
    CONJUNCT2 o REWRITE_RULE[ns_pfru_frc]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC NS_PF_RANKUPD_FIVE_ROWS_EQ THEN
  SUBGOAL_THEN
   `!s. &0 <= s
        ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp)
              (pastecart (vector[s; (y:real^2)$1; y$2]) H) =
            lift(ns_pfru_ucoef c m ((P:real^3)$1) (P$2) (P$3) y 0 *
                 eta 0 (s / sqrt(ns_q (ns69_h c) (y$1) (y$2))) +
                 ns_pfru_ucoef c m (P$1) (P$2) (P$3) y 1 *
                 eta 1 (s / sqrt(ns_q (ns69_h c) (y$1) (y$2))) +
                 ns_pfru_ucoef c m (P$1) (P$2) (P$3) y 2 *
                 eta 2 (s / sqrt(ns_q (ns69_h c) (y$1) (y$2)))) /\
            ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp)
              (pastecart (vector[s; (y:real^2)$1; y$2]) H) =
            lift(ns_pfru_ucoef c m (P$1) (P$2) (P$3) y 3 *
                 eta 3 (s / sqrt(ns_q (ns69_h c) (y$1) (y$2))) +
                 ns_pfru_ucoef c m (P$1) (P$2) (P$3) y 4 *
                 eta 4 (s / sqrt(ns_q (ns69_h c) (y$1) (y$2))))`
    (fun th -> SIMP_TAC[th; LIFT_DROP]) THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `s = &0` THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `eta:num->real->real`; `m:num->num->real`;
                  `Dp:real^2->real^3`; `n:num`; `ns_aexp (ns69_h c)`;
                  `vector[s; (y:real^2)$1; y$2]:real^3`; `H:real^2`] NS_PF_RANKUPD_VIEW_AXIS) THEN
    ASM_REWRITE_TAC[VECTOR_3; REAL_LE_REFL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO] THEN
    SUBGOAL_THEN `!j. (eta:num->real->real) j (&0) = &0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO; REAL_ADD_LID; LIFT_NUM]) THEN
    GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_FRC_ETA_NONPOS THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `m:num->num->real`] THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:real^2) IN ns_ztdom (ns69_h c)` THEN
    REWRITE_TAC[ns_ztdom; ns_cdom; IN_ELIM_THM; ns_qs; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_VIEW_DV; NS_PF_RANKUPD_VIEW_GD] THEN
  REWRITE_TAC[ns_pfru_bu; ns_qs; VECTOR_3] THEN
  SUBGOAL_THEN `ns_pfru_btgt c n Dp (vector[s; (y:real^2)$1; y$2]) = P /\
                vector[(y:real^2)$1; y$2] = y`
    (fun th -> REWRITE_TAC[th]) THEN
  EXPAND_TAC "P" THEN REWRITE_TAC[NS_PF_RANKUPD_BTGT_ZT; VECTOR_3] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

print_string "NS_PF_RANKUPD_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f11: the bump primitives E_j(x) = int_0^x u eta_j(u) du: the     *)
(* substitution form x^2 int_0^1 s eta_j(x s) ds for x > 0, smoothness on    *)
(* (0, oo) and the derivative x eta_j(x) (fundamental theorem of calculus).  *)
(* ========================================================================= *)

let NS_PF_RANKUPD_ETA_CONT = prove
 (`!(eta:num->real->real) j.
     smooth_map_on (:real^1) (lift o eta j o drop)
     ==> (\u. u * eta j u) real_continuous_on (:real)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV; ETA_AX] THEN
  FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON));;

let NS_PF_RANKUPD_E_SUBST = prove
 (`!(eta:num->real->real) j x.
     smooth_map_on (:real^1) (lift o eta j o drop) /\ &0 < x
     ==> ns_pfru_E eta j x =
         x pow 2 * real_integral (real_interval[&0,&1]) (\s. s * eta j (x * s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_ETA_CONT) THEN
  SUBGOAL_THEN `((\u. u * (eta:num->real->real) j u) has_real_integral ns_pfru_E eta j x)
                  (real_interval[&0,x])` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfru_E] THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. u * (eta:num->real->real) j u`; `ns_pfru_E eta j x`; `&0`; `x:real`; `x:real`]
    HAS_REAL_INTEGRAL_STRETCH) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  SUBGOAL_THEN `IMAGE (\u. inv x * u) (real_interval[&0,x]) = real_interval[&0,&1]` SUBST1_TAC THENL
   [REWRITE_TAC[IMAGE_STRETCH_REAL_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> ~(x < &0)`; REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_MUL_LINV; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  SUBGOAL_THEN `(\s. (x * s) * (eta:num->real->real) j (x * s)) = (\s. x * (s * eta j (x * s)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\s. s * (eta:num->real->real) j (x * s)) real_integrable_on real_interval[&0,&1]`
    ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
    SUBGOAL_THEN `(\s. (eta:num->real->real) j (x * s)) = (\u. eta j u) o (\s. x * s)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV; ETA_AX] THEN
    FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON o
      check (fun th -> is_comb(concl th) && can (find_term ((=) `drop`)) (concl th)));
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN
  MP_TAC(ASSUME `&0 < x`) THEN CONV_TAC REAL_FIELD);;

let NS_PF_RANKUPD_E_DERIV = prove
 (`!(eta:num->real->real) j x.
     smooth_map_on (:real^1) (lift o eta j o drop) /\ &0 < x
     ==> (ns_pfru_E eta j has_real_derivative (x * eta j x)) (atreal x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_ETA_CONT) THEN
  MP_TAC(ISPECL [`\u. u * (eta:num->real->real) j u`; `&0`; `x + &1`]
    REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
  DISCH_THEN(MP_TAC o SPEC `real_interval(&0,x + &1)`) THEN
  REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED] THEN
  SUBGOAL_THEN `x IN real_interval(&0,x + &1)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN; REAL_OPEN_REAL_INTERVAL] THEN
  SUBGOAL_THEN `ns_pfru_E eta j =
                (\u. real_integral (real_interval[&0,u]) (\u. u * (eta:num->real->real) j u))`
    (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; ns_pfru_E]);;

let NS_PF_RANKUPD_E_SMOOTH = prove
 (`!(eta:num->real->real) j.
     smooth_map_on (:real^1) (lift o eta j o drop)
     ==> smooth_map_on {x:real^1 | &0 < drop x} (\x. lift(ns_pfru_E eta j (drop x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\x:real^1. lift(drop x pow 2 *
                 real_integral (real_interval[&0,&1]) (\s. s * (eta:num->real->real) j (drop x * s)))` THEN
  REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_PF_RANKUPD_E_SUBST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_SM_MUL THEN REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SM_POW THEN REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; LIFT_DROP] THEN
    REWRITE_TAC[SMOOTH_MAP_ON_ID; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{x:real^1 | &0 < drop x}`; `(:real^(1,1)finite_sum)`; `&0`; `&1`;
                 `\z:real^(1,1)finite_sum. lift(drop(sndcart z) *
                     (eta:num->real->real) j (drop(fstcart z) * drop(sndcart z)))`]
    NS_PARAM_REAL_INTEGRAL_SMOOTH) THEN
  REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; OPEN_UNIV; IN_UNIV; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MATCH_MP_TAC NS_PF_SB_SM_MUL THEN REWRITE_TAC[OPEN_UNIV; LIFT_DROP; ETA_AX] THEN CONJ_TAC THENL
   [REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    REWRITE_TAC[OPEN_UNIV; LINEAR_SNDCART];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\z:real^(1,1)finite_sum. lift((eta:num->real->real) j (drop(fstcart z) * drop(sndcart z)))) =
                (lift o eta j o drop) o (\z. lift(drop(fstcart z) * drop(sndcart z)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_LIFT_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
  CONJ_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
  REWRITE_TAC[OPEN_UNIV; LINEAR_SNDCART; LINEAR_FSTCART]);;

(* Every physical point with t < 1 and q < 4 Q_n0 lies in some band chart.    *)
let NS_PF_RANKUPD_REG_OF_CREG = prove
 (`!h n0 (w:real^2).
     &0 < h /\ h < &1 / &2 /\ w$2 < &1 /\ ns_pfru_q h w < &4 * ns_bQ n0
     ==> w IN ns_pfru_reg h n0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q = ns_pfru_q h w` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[ns_pfru_q] THEN
    MP_TAC(SPECL [`h:real`; `(w:real^2)$1`; `&1 - (w:real^2)$2`] NS_Q_ROOT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?k. &4 * ns_bQ (n0 + k) <= q` MP_TAC THENL
   [MP_TAC(SPECL [`inv(&2)`; `q / (&4 * ns_bQ n0)`] REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[NS_PF_RANKUPD_BQ_POS] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `k:num` THEN
    REWRITE_TAC[ns_bQ; REAL_POW_ADD; REAL_INV_MUL] THEN
    UNDISCH_TAC `inv(&2) pow k < q / (&4 * ns_bQ n0)` THEN REWRITE_TAC[ns_bQ; REAL_POW_INV] THEN
    SUBGOAL_THEN `&0 < &4 * inv(&2 pow n0)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&4 * ns_bQ (n0 + k) <= q` THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfru_reg; IN_ELIM_THM] THEN EXISTS_TAC `n0 + k - 1` THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q < &4 * ns_bQ (n0 + k - 1)` ASSUME_TAC THENL
   [USE_THEN "min" (MP_TAC o SPEC `k - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `n0 + k - 1 = n0 + (k - 1)` SUBST1_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bQ (n0 + k) = ns_bQ (n0 + k - 1) / &2` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bQ] THEN
    SUBGOAL_THEN `n0 + k = SUC(n0 + k - 1)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_pow; REAL_INV_MUL; real_div] THEN
    REWRITE_TAC[SUC_SUB1; ARITH_RULE `SUC n - 1 = n`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Q = ns_bQ (n0 + k - 1)` THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL [EXPAND_TAC "Q" THEN REWRITE_TAC[NS_PF_RANKUPD_BQ_POS]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfru_zt; ns_ztdom; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_q h ((w:real^2)$1 / Q rpow ns_dexp h) ((&1 - w$2) / Q) = q / Q` SUBST1_TAC THENL
   [MP_TAC(SPECL [`h:real`; `Q:real`; `(w:real^2)$1 / Q rpow ns_dexp h`; `(&1 - (w:real^2)$2) / Q`]
      NS_PF_MEANFIX_Q_SIM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `Q rpow (&1 / &2 - h) * (w:real^2)$1 / Q rpow ns_dexp h = w$1 /\
                  Q * (&1 - w$2) / Q = &1 - w$2` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ns_dexp] THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT];
      ALL_TAC] THEN
    EXPAND_TAC "q" THEN REWRITE_TAC[ns_pfru_q] THEN
    DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `&0 < Q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT; REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_RANKUPD_F11_LOADED\n";;

(* ========================================================================= *)
(* Fragment f12: smoothness of the increments dv, gd, dPsi on ns_creg (they  *)
(* are given there by their defining formulas, built from a physical target  *)
(* field Dp smooth on the band region), as the new state's ns_st_regular     *)
(* requires.                                                                 *)
(* ========================================================================= *)

let NS_PF_RANKUPD_CREG_FACTS = prove
 (`!(c:ns69ctx) g p.
     ns69_fixed c /\ p IN ns_creg c g
     ==> &0 < (fstcart p)$1 /\
         &0 < ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)) /\
         &0 < (fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p))) /\
         ns_pfru_on (ns69_h c) (ns69g_n0 g) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_creg c g` THEN
  REWRITE_TAC[ns_creg; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart (p:real^(3,2)finite_sum)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfru_q; ns_pfru_mzt; VECTOR_2] THEN
    MP_TAC(SPECL [`ns69_h c`; `(fstcart (p:real^(3,2)finite_sum))$2`;
                  `&1 - (fstcart (p:real^(3,2)finite_sum))$3`] NS_Q_ROOT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pfru_on] THEN MATCH_MP_TAC NS_PF_RANKUPD_REG_OF_CREG THEN
  ASM_REWRITE_TAC[ns_pfru_mzt; ns_pfru_q; VECTOR_2]);;

let NS_PF_RANKUPD_SM_COMP1 = prove
 (`!(s:real^M->bool) (phi:real->real) f.
     open s /\ smooth_map_on (:real^1) (lift o phi o drop) /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(phi(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift((phi:real->real) (f x))) = (lift o phi o drop) o (\x. lift(f x))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV]);;

let NS_PF_RANKUPD_SM_COMPPOS = prove
 (`!(s:real^M->bool) (phi:real->real) f.
     open s /\ smooth_map_on {x:real^1 | &0 < drop x} (\x. lift(phi(drop x))) /\
     smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(phi(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift((phi:real->real) (f x))) = (\x. lift(phi(drop x))) o (\x. lift(f x))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{x:real^1 | &0 < drop x}` THEN
  ASM_REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; LIFT_DROP] THEN
  ASM_SIMP_TAC[]);;

(* The basic smooth quantities on creg.                                       *)
let NS_PF_RANKUPD_CREG_SMOOTH_BASIC = prove
 (`!(c:ns69ctx) g. ns69_fixed c
     ==> smooth_map_on (ns_creg c g) (\p. lift((fstcart p)$1)) /\
         smooth_map_on (ns_creg c g) (\p. lift(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))) /\
         smooth_map_on (ns_creg c g)
           (\p. lift((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p))))) /\
         smooth_map_on (ns_creg c g) (\p. lift((ns_pfru_mzt (fstcart p))$1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open (ns_creg c g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_creg c g) (\p. lift(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p))))`
    ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfru_q; ns_pfru_mzt; VECTOR_2] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | (fstcart p)$3 < &1}` THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_QPHYS_SMOOTH] THEN
    REWRITE_TAC[SUBSET; ns_creg; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_SB_SMOOTH_FST_COMP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SM_DIV THEN ASM_SIMP_TAC[NS_PF_SB_SMOOTH_FST_COMP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_SM_SQRT THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_CREG_FACTS) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_CREG_FACTS) THEN
      ASM_SIMP_TAC[SQRT_POS_LT; REAL_LT_IMP_NZ]];
    REWRITE_TAC[ns_pfru_mzt; VECTOR_2] THEN ASM_SIMP_TAC[NS_PF_SB_SMOOTH_FST_COMP]]);;

let NS_PF_RANKUPD_DP_CREG = prove
 (`!(c:ns69ctx) g (Dp:real^2->real^3) k.
     ns69_fixed c /\ smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) Dp
     ==> smooth_map_on (ns_creg c g) (\p. lift(Dp (ns_pfru_mzt (fstcart p))$k))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN] THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. (Dp:real^2->real^3) (ns_pfru_mzt (fstcart p))) =
                Dp o (\p. ns_pfru_mzt (fstcart p))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `ns_pfru_reg (ns69_h c) (ns69g_n0 g)` THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN; NS_PF_RANKUPD_OPEN_REG] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_CREG_FACTS) THEN
    ASM_SIMP_TAC[ns_pfru_on];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfru_mzt] THEN MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR2 THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN; NS_PF_SB_SMOOTH_FST_COMP]);;

let NS_PF_RANKUPD_ONE_PLUS_SQ = prove
 (`!x. &0 < &1 + x pow 2 /\ ~(&1 + x pow 2 = &0)`,
  GEN_TAC THEN MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* A decomposition tactic for smooth lifted real expressions on an open set; *)
(* side conditions are left to the given tactic.                              *)
let NS_PFRU_SM_TAC side_tac =
  REPEAT(FIRST
   [CONJ_TAC;
    MATCH_ACCEPT_TAC NS_PF_SB_SM_CONST;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_MP_TAC NS_PF_SB_SM_ADD;
    MATCH_MP_TAC NS_PF_SB_SM_SUB;
    MATCH_MP_TAC NS_PF_SB_SM_DIV;
    MATCH_MP_TAC NS_PF_SB_SM_MUL;
    MATCH_MP_TAC NS_PF_SB_SM_INV;
    MATCH_MP_TAC NS_PF_SB_SM_POW;
    MATCH_MP_TAC NS_PF_SB_SM_SQRT;
    MATCH_MP_TAC NS_PF_SB_SM_RPOW;
    side_tac]);;

let NS_PF_RANKUPD_PCOEF_SMOOTH = prove
 (`!(c:ns69ctx) g m (Dp:real^2->real^3) j.
     ns69_fixed c /\ smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) Dp
     ==> smooth_map_on (ns_creg c g) (\p. lift(ns_pfru_pcoef c m Dp j (ns_pfru_mzt (fstcart p))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_RANKUPD_CREG_SMOOTH_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (ns_creg c g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN ns_creg c g ==> &0 < ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p))`
    ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_RANKUPD_CREG_FACTS]; ALL_TAC] THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `Dp:real^2->real^3`; k]
                        NS_PF_RANKUPD_DP_CREG)) [`1`; `2`; `3`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ns_pfru_pcoef; ns_pfru_amp] THEN
  NS_PFRU_SM_TAC
   (X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum` o
      check (is_forall o concl)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT; SQRT_POS_LT; REAL_POW_LT; REAL_ENTIRE; REAL_LT_INV_EQ;
                 REAL_ARITH `&0 < &2`; NS_PF_RANKUPD_ONE_PLUS_SQ;
                 REAL_INV_EQ_0; REAL_POW_EQ_0; SQRT_EQ_0; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT] THEN
    REWRITE_TAC[NS_PF_RANKUPD_ONE_PLUS_SQ] THEN TRY ASM_REAL_ARITH_TAC));;

let NS_PF_RANKUPD_INCR_SMOOTH = prove
 (`!(c:ns69ctx) g eta m (Dp:real^2->real^3).
     ns69_fixed c /\ ns_pfru_frc c eta m /\
     smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) Dp
     ==> smooth_map_on (ns_creg c g) (ns_pfru_dv c (ns69g_n0 g) eta m Dp) /\
         smooth_map_on (ns_creg c g) (ns_pfru_gd c (ns69g_n0 g) eta m Dp) /\
         smooth_map_on (ns_creg c g) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_RANKUPD_CREG_SMOOTH_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (ns_creg c g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on (ns_creg c g)
                      (\p. lift(ns_pfru_pcoef c m Dp j (ns_pfru_mzt (fstcart p))))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_PCOEF_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on (ns_creg c g)
                      (\p. lift((eta:num->real->real) j
                             ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p))))))`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_SM_COMP1 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pfru_frc c eta m` THEN SIMP_TAC[ns_pfru_frc];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on (ns_creg c g)
                      (\p. lift(ns_pfru_E eta j
                             ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p))))))`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_SM_COMPPOS THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RANKUPD_E_SMOOTH THEN
      UNDISCH_TAC `ns_pfru_frc c eta m` THEN SIMP_TAC[ns_pfru_frc];
      ASM_MESON_TAC[NS_PF_RANKUPD_CREG_FACTS]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THENL
   [EXISTS_TAC `\p:real^(3,2)finite_sum.
                  lift(ns_pfru_pcoef c m Dp 0 (ns_pfru_mzt (fstcart p)) *
                       eta 0 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))) +
                       ns_pfru_pcoef c m Dp 1 (ns_pfru_mzt (fstcart p)) *
                       eta 1 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))) +
                       ns_pfru_pcoef c m Dp 2 (ns_pfru_mzt (fstcart p)) *
                       eta 2 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))))`;
    EXISTS_TAC `\p:real^(3,2)finite_sum.
                  lift(ns_pfru_pcoef c m Dp 3 (ns_pfru_mzt (fstcart p)) *
                       eta 3 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))) +
                       ns_pfru_pcoef c m Dp 4 (ns_pfru_mzt (fstcart p)) *
                       eta 4 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))))`;
    EXISTS_TAC `\p:real^(3,2)finite_sum.
                  lift(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)) / (fstcart p)$1 *
                       (ns_pfru_pcoef c m Dp 3 (ns_pfru_mzt (fstcart p)) *
                        ns_pfru_E eta 3 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p)))) +
                        ns_pfru_pcoef c m Dp 4 (ns_pfru_mzt (fstcart p)) *
                        ns_pfru_E eta 4 ((fstcart p)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart p))))))`] THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
     MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_CREG_FACTS) THEN
     ASM_SIMP_TAC[ns_pfru_dv; ns_pfru_gd; ns_pfru_dpsi];
     ALL_TAC]) THEN
  NS_PFRU_SM_TAC
   (X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_CREG_FACTS) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ]));;

print_string "NS_PF_RANKUPD_F12_LOADED\n";;

(* ========================================================================= *)
(* Fragment f13: the new state is regular, the band views of the increments  *)
(* are smooth on ldom, and the stream-potential identity (D_r + 1/R) Psi =   *)
(* gamma_d of (8.14): the axial increment is exactly gd.                     *)
(* ========================================================================= *)

let NS_PF_RANKUPD_NEW_REGULAR = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm dPsi dv.
     ns69_fixed c /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     smooth_map_on (ns_creg c g) dPsi /\ smooth_map_on (ns_creg c g) dv /\
     (!p a. dPsi (ns_tshift a p) = dPsi p /\ dv (ns_tshift a p) = dv p)
     ==> ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_st_regular; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `open (ns_creg c g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN]; ALL_TAC] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ADD_OPEN; ETA_AX]);;

let NS_PF_RANKUPD_DPSI_LINE_DERIV = prove
 (`!(eta:num->real->real) qs x1 b3 b4.
     smooth_map_on (:real^1) (lift o eta 3 o drop) /\ smooth_map_on (:real^1) (lift o eta 4 o drop) /\
     &0 < qs /\ &0 < x1
     ==> ((\s. qs / (x1 + s) * (b3 * ns_pfru_E eta 3 ((x1 + s) / sqrt qs) +
                                b4 * ns_pfru_E eta 4 ((x1 + s) / sqrt qs)))
          has_real_derivative
          (--(qs / x1 * (b3 * ns_pfru_E eta 3 (x1 / sqrt qs) + b4 * ns_pfru_E eta 4 (x1 / sqrt qs))) / x1 +
           (b3 * eta 3 (x1 / sqrt qs) + b4 * eta 4 (x1 / sqrt qs))))
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt qs` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on (:real^1) (lift o (eta:num->real->real) j o drop)
                    ==> ((\s. ns_pfru_E eta j ((x1 + s) / sqrt qs)) has_real_derivative
                         (inv(sqrt qs) * (x1 / sqrt qs * eta j (x1 / sqrt qs)))) (atreal (&0))`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:real. &0 < x`; `\s. (x1 + s) / sqrt qs`; `ns_pfru_E eta j`]
      (INST [`\x:real. x * (eta:num->real->real) j x`,`g':real->real`; `inv(sqrt qs)`,`f':real`]
        HAS_REAL_DERIVATIVE_CHAIN)) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_E_DERIV THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `&0` o CONJUNCT2) THEN
    REWRITE_TAC[REAL_ADD_RID] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REAL_DIFF_TAC THEN UNDISCH_TAC `&0 < sqrt qs` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\s. qs / (x1 + s)) has_real_derivative (--(qs / x1) / x1)) (atreal (&0))`
    ASSUME_TAC THENL
   [REAL_DIFF_TAC THEN REWRITE_TAC[REAL_ADD_RID] THEN
    UNDISCH_TAC `&0 < x1` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. qs / (x1 + s)`; `--(qs / x1) / x1`;
                 `\s. b3 * ns_pfru_E eta 3 ((x1 + s) / sqrt qs) + b4 * ns_pfru_E eta 4 ((x1 + s) / sqrt qs)`;
                 `b3 * (inv(sqrt qs) * (x1 / sqrt qs * eta 3 (x1 / sqrt qs))) +
                  b4 * (inv(sqrt qs) * (x1 / sqrt qs * eta 4 (x1 / sqrt qs)))`; `&0`]
    HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `sqrt qs pow 2 = qs` MP_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ASSUME t)) [`&0 < sqrt qs`; `&0 < x1`] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_RANKUPD_BU_LINE = prove
 (`!(c:ns69ctx) m n Dp (x:real^3) s j.
     ns_pfru_bu c m n Dp (x + s % basis 1) j = ns_pfru_bu c m n Dp x j /\
     ns_qs (ns69_h c) (x + s % basis 1) = ns_qs (ns69_h c) x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pfru_bu; NS_PF_RANKUPD_BTGT_ZT; ns_qs; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID]);;

let NS_PF_RANKUPD_DPSI_IDENTITY = prove
 (`!(c:ns69ctx) g eta m (Dp:real^2->real^3) n p.
     ns69_fixed c /\ ns_pfru_frc c eta m /\
     smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) Dp /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> drop(ns_cop_r (ns69_h c) n
                (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) p) +
         drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp) p) /
         (fstcart p)$1 =
         drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp) p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  ABBREV_TAC `f = ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)` THEN
  SUBGOAL_THEN `(f:real^(3,2)finite_sum->real^1) differentiable at p` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN EXPAND_TAC "f" THEN
    MATCH_MP_TAC NS_PF_RANKUPD_VIEW_SMOOTH THEN EXISTS_TAC `g:ns69geo` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `eta:num->real->real`; `m:num->num->real`;
                  `Dp:real^2->real^3`] NS_PF_RANKUPD_INCR_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `x = fstcart (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `H = sndcart (p:real^(3,2)finite_sum)` THEN
  SUBGOAL_THEN `p = pastecart (x:real^3) (H:real^2)` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "H"] THEN REWRITE_TAC[PASTECART_FST_SND]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:real^3) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `pastecart (x:real^3) (H:real^2) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1 /\ &0 < ns_qs (ns69_h c) x` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!q b. ns_pfru_dpsi c (ns69g_n0 g) eta m Dp (ns_tshift b q) =
                      ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_RANKUPD_INCR_TSHIFT]; ALL_TAC] THEN
  (* the torus derivatives vanish *)
  SUBGOAL_THEN `partial_derivative 4 (f:real^(3,2)finite_sum->real^1) (pastecart x H) = vec 0 /\
                partial_derivative 5 f (pastecart x H) = vec 0` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LIFT_NUM] THEN CONJ_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
    ASM_REWRITE_TAC[NS_PF_RANKUPD_LINE_SLOT; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    EXPAND_TAC "f" THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\s:real. drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                            (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp) (pastecart x H))` THEN
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; HAS_REAL_DERIVATIVE_CONST] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_VIEW_YINDEP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `eta:num->real->real`; `m:num->num->real`;
                `Dp:real^2->real^3`; `n:num`; `x:real^3`; `H:real^2`] NS_PF_RANKUPD_VIEW_DPSI) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `eta:num->real->real`; `m:num->num->real`;
                `Dp:real^2->real^3`; `n:num`; `x:real^3`; `H:real^2`] NS_PF_RANKUPD_VIEW_GD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `qs = ns_qs (ns69_h c) x` THEN
  ABBREV_TAC `b3 = ns_pfru_bu c m n Dp x 3` THEN ABBREV_TAC `b4 = ns_pfru_bu c m n Dp x 4` THEN
  (* the radial derivative *)
  SUBGOAL_THEN
   `partial_derivative 1 (f:real^(3,2)finite_sum->real^1) (pastecart x H) =
    lift(--(qs / x$1 * (b3 * ns_pfru_E eta 3 (x$1 / sqrt qs) + b4 * ns_pfru_E eta 4 (x$1 / sqrt qs))) / x$1 +
         (b3 * eta 3 (x$1 / sqrt qs) + b4 * eta 4 (x$1 / sqrt qs)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_PD_LINE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\s. qs / ((x:real^3)$1 + s) * (b3 * ns_pfru_E eta 3 ((x$1 + s) / sqrt qs) +
                                               b4 * ns_pfru_E eta 4 ((x$1 + s) / sqrt qs))` THEN
    EXISTS_TAC `(x:real^3)$1` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC NS_PF_RANKUPD_DPSI_LINE_DERIV THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ns_pfru_frc c eta m` THEN SIMP_TAC[ns_pfru_frc]] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    REWRITE_TAC[NS_PF_RANKUPD_LINE_SLOT; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    SUBGOAL_THEN `(x:real^3) + s % basis 1 IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN
      REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN
      REWRITE_TAC[NS_PF_RANKUPD_BU_LINE] THEN
      SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "f" THEN
    MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `eta:num->real->real`; `m:num->num->real`;
                  `Dp:real^2->real^3`; `n:num`; `(x:real^3) + s % basis 1`; `H:real^2`]
      NS_PF_RANKUPD_VIEW_DPSI) THEN
    ASM_REWRITE_TAC[NS_PF_RANKUPD_BU_LINE; LIFT_DROP] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
    REWRITE_TAC[REAL_MUL_RID] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_cop_r; ns_tdir; VECTOR_MUL_RZERO; VECTOR_ADD_RID; LIFT_DROP; DROP_ADD] THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_RANKUPD_F13_LOADED\n";;

(* ========================================================================= *)
(* Fragment f14: the bumps vanish off the reserved patch (hence off the     *)
(* shell), and the band views of the increments dv, gd are band functions.  *)
(* ========================================================================= *)

let NS_PF_RANKUPD_BUMP_OFFSHELL = prove
 (`!(c:ns69ctx) eta m j (x:real^3).
     ns69_fixed c /\ ns_pfru_frc c eta m /\ &0 < x$1 /\ &0 < ns_qs (ns69_h c) x /\
     ~(ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c)
     ==> eta j (x$1 / sqrt(ns_qs (ns69_h c) x)) = &0`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_pfru_frc c eta m` THEN REWRITE_TAC[ns_pfru_frc] THEN
  DISCH_THEN(MP_TAC o SPEC `(x:real^3)$1 / sqrt(ns_qs (ns69_h c) x)` o CONJUNCT2 o
             SPEC `j:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_qs (ns69_h c) x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc (ns69_h c) x = ((x:real^3)$1 / sqrt(ns_qs (ns69_h c) x)) pow 2 / &2`
    SUBST_ALL_TAC THENL
   [REWRITE_TAC[ns_Xc; REAL_POW_DIV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `&0 < ns_qs (ns69_h c) x` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `u = (x:real^3)$1 / sqrt(ns_qs (ns69_h c) x)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * ns69_m1 c)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * ns69_m1 c < u pow 2 /\ u pow 2 < &2 * ns69_m2 c` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `sqrt(&2 * ns69_m1 c) pow 2 = &2 * ns69_m1 c /\
                  sqrt(&2 * ns69_m2 c) pow 2 = &2 * ns69_m2 c` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH] THEN ASM_SIMP_TAC[SQRT_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `~(ns69_Xa c < u pow 2 / &2 /\ u pow 2 / &2 < ns69_Xb c)` THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_RANKUPD_BF_INCR = prove
 (`!(c:ns69ctx) g eta m (Dp:real^2->real^3) n.
     ns69_fixed c /\ ns_pfru_frc c eta m /\
     smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) Dp /\ ns69g_n0 g <= n
     ==> ns_pfru_bf c (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp)) /\
         ns_pfru_bf c (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `eta:num->real->real`; `m:num->num->real`;
                `Dp:real^2->real^3`] NS_PF_RANKUPD_INCR_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pfru_bf] THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC NS_PF_RANKUPD_VIEW_SMOOTH THEN EXISTS_TAC `g:ns69geo` THEN ASM_REWRITE_TAC[] THEN
      NO_TAC) THEN
  TRY(REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_VIEW_TSHIFT THEN
      REWRITE_TAC[NS_PF_RANKUPD_INCR_TSHIFT] THEN NO_TAC) THEN
  (X_GEN_TAC `p:real^(3,2)finite_sum` THEN
   REWRITE_TAC[ns_ldom; ns_cshell; ns_shell; IN_ELIM_THM] THEN STRIP_TAC THEN
   SUBGOAL_THEN `&0 < (fstcart (p:real^(3,2)finite_sum))$1 /\ &0 < ns_qs (ns69_h c) (fstcart p)`
     STRIP_ASSUME_TAC THENL
    [UNDISCH_TAC `fstcart (p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` THEN
     REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN `~(ns69_Xa c < ns_Xc (ns69_h c) (fstcart (p:real^(3,2)finite_sum)) /\
                   ns_Xc (ns69_h c) (fstcart p) < ns69_Xb c)` ASSUME_TAC THENL
    [ASM_MESON_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `!j. (eta:num->real->real) j ((fstcart (p:real^(3,2)finite_sum))$1 /
                                               sqrt(ns_qs (ns69_h c) (fstcart p))) = &0`
     ASSUME_TAC THENL
    [GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_BUMP_OFFSHELL THEN
     EXISTS_TAC `m:num->num->real` THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `eta:num->real->real`; `m:num->num->real`;
                 `Dp:real^2->real^3`; `n:num`; `fstcart (p:real^(3,2)finite_sum)`;
                 `sndcart (p:real^(3,2)finite_sum)`] NS_PF_RANKUPD_VIEW_DV) THEN
   MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `eta:num->real->real`; `m:num->num->real`;
                 `Dp:real^2->real^3`; `n:num`; `fstcart (p:real^(3,2)finite_sum)`;
                 `sndcart (p:real^(3,2)finite_sum)`] NS_PF_RANKUPD_VIEW_GD) THEN
   ASM_REWRITE_TAC[PASTECART_FST_SND; REAL_MUL_RZERO; REAL_ADD_RID; LIFT_NUM] THEN
   REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]));;

print_string "NS_PF_RANKUPD_F14_LOADED\n";;

(* ========================================================================= *)
(* Fragment f15: the S_alpha to M_alpha transfer (paper, proof of Lemma      *)
(* 8.7): a band S_alpha family of (Z, T), lifted to ldom, times a fixed      *)
(* profile P(R, Z, q) supported in a closed sub-shell X1 <= X <= X2 is in    *)
(* M_alpha.  Uses the L8.2 class tools of ns_pf_radial_l82.ml.               *)
(* ========================================================================= *)

let NS_PF_RANKUPD_ZT_LINEAR = prove
 (`linear (ns_zt:real^(3,2)finite_sum->real^2)`,
  REWRITE_TAC[linear; ns_zt; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT]);;

let NS_PF_RANKUPD_ZT_BASIS = prove
 (`ns_zt (basis 1:real^(3,2)finite_sum) = vec 0 /\
   ns_zt (basis 2:real^(3,2)finite_sum) = basis 1 /\
   ns_zt (basis 3:real^(3,2)finite_sum) = basis 2 /\
   ns_zt (basis 4:real^(3,2)finite_sum) = vec 0 /\
   ns_zt (basis 5:real^(3,2)finite_sum) = vec 0`,
  REWRITE_TAC[ns_zt; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT] THEN
  SIMP_TAC[fstcart; LAMBDA_BETA; DIMINDEX_3; ARITH; BASIS_COMPONENT; DIMINDEX_FINITE_SUM;
           DIMINDEX_2]);;

(* Partial derivatives of a function of (Z, T) lifted to the chart space.   *)
let NS_PF_RANKUPD_ZT_PARTIAL = prove
 (`!(G:real^2->real^N) (p:real^(3,2)finite_sum).
     G differentiable at (ns_zt p)
     ==> partial_derivative 1 (\q. G(ns_zt q)) p = vec 0 /\
         partial_derivative 2 (\q. G(ns_zt q)) p = partial_derivative 1 G (ns_zt p) /\
         partial_derivative 3 (\q. G(ns_zt q)) p = partial_derivative 2 G (ns_zt p) /\
         partial_derivative 4 (\q. G(ns_zt q)) p = vec 0 /\
         partial_derivative 5 (\q. G(ns_zt q)) p = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[partial_derivative] THEN
  SUBGOAL_THEN `frechet_derivative (\q. (G:real^2->real^N) (ns_zt q)) (at p) =
                frechet_derivative G (at (ns_zt p)) o ns_zt` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
    SUBGOAL_THEN `(\q. (G:real^2->real^N) (ns_zt q)) = G o ns_zt` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[NS_PF_RANKUPD_ZT_LINEAR];
      ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM; NS_PF_RANKUPD_ZT_BASIS] THEN
  SUBGOAL_THEN `linear (frechet_derivative (G:real^2->real^N) (at (ns_zt p)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]; ALL_TAC] THEN
  MP_TAC(ISPEC `frechet_derivative (G:real^2->real^N) (at (ns_zt p))` LINEAR_0) THEN
  ASM_SIMP_TAC[]);;

(* Iterated partials of a lifted function of (Z, T).                         *)
let NS_PF_RANKUPD_ZT_ITER = prove
 (`!l hh (G:real^2->real^N).
     &0 < hh /\ hh < &1 / &2 /\ smooth_map_on (ns_ztdom hh) G /\ ALL (\i. 1 <= i /\ i <= 5) l
     ==> !p. p IN ns_ldom hh
             ==> iterated_partial l (\q. G(ns_zt q)) p =
                 (if ALL (\i. i = 2 \/ i = 3) l
                  then iterated_partial (MAP (\i. i - 1) l) G (ns_zt p) else vec 0)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[iterated_partial; ALL; MAP]; ALL_TAC] THEN
  REWRITE_TAC[iterated_partial; ALL; MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`hh:real`; `G:real^2->real^N`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`[h:num]`; `ns_ldom hh`;
                 `iterated_partial t (\q:real^(3,2)finite_sum. (G:real^2->real^N) (ns_zt q))`;
                 `\q:real^(3,2)finite_sum. if ALL (\i. i = 2 \/ i = 3) t
                                           then iterated_partial (MAP (\i. i - 1) t) (G:real^2->real^N) (ns_zt q)
                                           else vec 0`;
                 `p:real^(3,2)finite_sum`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ASM_SIMP_TAC[iterated_partial; NS_PF_MEANFIX_OPEN_LDOM] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `ALL (\i. i = 2 \/ i = 3) (t:num list)` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`iterated_partial (MAP (\i. i - 1) t) (G:real^2->real^N)`;
                   `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_ZT_PARTIAL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ztdom hh` THEN
      ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTDOM; SMOOTH_MAP_ON_ITERATED_PARTIAL;
                   NS_PF_RADIAL_LDOM_ZTDOM];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `h = 1 \/ h = 2 \/ h = 3 \/ h = 4 \/ h = 5` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[partial_derivative; FRECHET_DERIVATIVE_CONST_AT]]);;

(* The torus components of a vector family are scalar families.             *)
let NS_PF_RANKUPD_PD_LIFTCOMP = prove
 (`!i (g:real^M->real^N) k x.
     g differentiable at x
     ==> partial_derivative i (\y. lift(g y$k)) x = lift((partial_derivative i g x)$k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  SUBGOAL_THEN `frechet_derivative (\y. lift((g:real^M->real^N) y$k)) (at x) =
                (\v:real^N. lift(v$k)) o frechet_derivative g (at x)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
    SUBGOAL_THEN `(\y. lift((g:real^M->real^N) y$k)) = (\v:real^N. lift(v$k)) o g` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    REWRITE_TAC[o_THM]]);;

let NS_PF_RANKUPD_IP_LIFTCOMP = prove
 (`!l s (f:real^M->real^N) k.
     open s /\ smooth_map_on s f
     ==> !x. x IN s ==> iterated_partial l (\y. lift(f y$k)) x = lift((iterated_partial l f x)$k)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[iterated_partial]; ALL_TAC] THEN
  REWRITE_TAC[iterated_partial] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `f:real^M->real^N`; `k:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`[h:num]`; `s:real^M->bool`; `iterated_partial t (\y. lift((f:real^M->real^N) y$k))`;
                 `\y. lift((iterated_partial t (f:real^M->real^N) y)$k)`; `x:real^M`]
    NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ASM_SIMP_TAC[iterated_partial] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NS_PF_RANKUPD_PD_LIFTCOMP THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]);;

let NS_PF_RANKUPD_SCLS_COMPONENT = prove
 (`!hh n0 alpha (G:num->real^2->real^N) k.
     &0 < hh /\ hh < &1 / &2 /\ ns_scls hh n0 alpha G
     ==> ns_scls hh n0 alpha (\n y. lift(G n y$k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls; ns_wbound] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTDOM; ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `ns_ztdom hh`; `(G:num->real^2->real^N) n`; `k:num`]
    NS_PF_RANKUPD_IP_LIFTCOMP) THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTDOM] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(iterated_partial l ((G:num->real^2->real^N) n) y)` THEN
  REWRITE_TAC[NORM_LIFT; COMPONENT_LE_NORM] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:real^2`]) THEN ASM_REWRITE_TAC[]);;

(* A positive lower bound for the flat weight on a closed sub-shell.         *)
let NS_PF_RANKUPD_FLATW_MID = prove
 (`!aa ab Xa Xb X1 X2 X.
     &0 <= aa /\ &0 <= ab /\ &0 < Xa /\ Xa < X1 /\ X1 <= X /\ X <= X2 /\ X2 < Xb
     ==> exp(--(aa / log(X1 / Xa) pow 2) - ab / log(Xb / X2) pow 2) <= ns_flatw aa ab Xa Xb X`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_flatw] THEN
  SUBGOAL_THEN `Xa < X /\ X < Xb` (fun th -> REWRITE_TAC[th]) THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `&0 < log(X1 / Xa) /\ log(X1 / Xa) <= log(X / Xa) /\
                &0 < log(Xb / X2) /\ log(Xb / X2) <= log(Xb / X)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_DIV2_EQ]];
      MATCH_MP_TAC LOG_POS_LT THEN
      SUBGOAL_THEN `&0 < X2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      SUBGOAL_THEN `&0 < X2 /\ &0 < X` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a x y. &0 <= a /\ &0 < x /\ x <= y ==> a / y pow 2 <= a / x pow 2`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a' <= a /\ b' <= b ==> --a - b <= --a' - b'`) THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_RANKUPD_F15A_LOADED\n";;

let NS_PF_RANKUPD_ZT_COMP_SMOOTH = prove
 (`!hh (G:real^2->real^N).
     &0 < hh /\ hh < &1 / &2 /\ smooth_map_on (ns_ztdom hh) G
     ==> smooth_map_on (ns_ldom hh) (\p. G(ns_zt p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. (G:real^2->real^N) (ns_zt p)) = G o ns_zt` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ztdom hh` THEN
  ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_RANKUPD_OPEN_ZTDOM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REWRITE_TAC[NS_PF_RADIAL_LDOM_ZTDOM];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_RANKUPD_ZT_LINEAR]]);;

let NS_PF_RANKUPD_SM_ALG = prove
 (`!(v:real^N) C E S d w c0 b.
     norm v <= C * E * (S * &1) pow b * &1 /\ &0 < c0 /\ c0 <= w /\ &0 <= E /\ &0 <= S /\ &1 <= d
     ==> norm v <= abs C / c0 * E * (S * d) pow b * w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `C * E * (S * &1) pow b * &1` THEN ASM_REWRITE_TAC[REAL_MUL_RID] THEN
  SUBGOAL_THEN `&0 <= S pow b /\ S pow b <= (S * d) pow b` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= w / c0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `abs C / c0 * E * (S * d) pow b * w = (abs C * E * (S * d) pow b) * (w / c0)`
    SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < c0` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs C * E * (S * d) pow b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs C * E * S pow b` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

(* The transfer.                                                             *)
let NS_PF_RANKUPD_SM_TRANSFER = prove
 (`!(c:ns69ctx) n0 alpha X1 X2 (D:num->real^2->real^1) (P:real^3->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_scls (ns69_h c) n0 alpha D /\
     ns69_Xa c < X1 /\ X1 <= X2 /\ X2 < ns69_Xb c /\
     smooth_map_on (ns_pfrad_W (ns69_h c)) P /\
     (!p. p IN ns_ldom (ns69_h c) /\
          (ns_Xc (ns69_h c) (fstcart p) < X1 \/ X2 < ns_Xc (ns69_h c) (fstcart p))
          ==> P (ns_pfrad_gam (ns69_h c) p) = vec 0)
     ==> ns_mcls c n0 alpha (\n p. drop(P (ns_pfrad_gam (ns69_h c) p)) % D n (ns_zt p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2 /\ ns69_h c < &1 / &72` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `open (ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. n0 <= n ==> smooth_map_on (ns_ztdom (ns69_h c)) ((D:num->real^2->real^1) n)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `ns_scls (ns69_h c) n0 alpha (D:num->real^2->real^1)` THEN
    SIMP_TAC[ns_scls]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) ((P:real^3->real^1) o ns_pfrad_gam (ns69_h c))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pfrad_W (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_W; NS_PF_RADIAL_GAM_LDOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
      (\n. ns_shelld c) (\n p. &1) (&0) (\n:num. (P:real^3->real^1) o ns_pfrad_gam (ns69_h c))`
    ASSUME_TAC THENL
   [REWRITE_TAC[ns_wbound; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `P:real^3->real^1`; `l:num list`]
      NS_PF_RADIAL_COEFF_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `0`] THEN
    REWRITE_TAC[RPOW_0; real_pow; REAL_MUL_RID] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; ns_cshell] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c0 = exp(--(ns69_aa c / log(X1 / ns69_Xa c) pow 2) - ns69_ab c / log(ns69_Xb c / X2) pow 2)` THEN
  SUBGOAL_THEN `&0 < c0 /\
                !p. p IN ns_cshell c /\ X1 <= ns_Xc (ns69_h c) (fstcart p) /\
                    ns_Xc (ns69_h c) (fstcart p) <= X2 ==> c0 <= ns_shellw c p`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "c0" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_shellw] THEN EXPAND_TAC "c0" THEN
    MATCH_MP_TAC NS_PF_RANKUPD_FLATW_MID THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `S1 = \n:num. if n0 <= n
                            then {p:real^(3,2)finite_sum | p IN ns_cshell c /\
                                                           X1 <= ns_Xc (ns69_h c) (fstcart p) /\
                                                           ns_Xc (ns69_h c) (fstcart p) <= X2}
                            else {}` THEN
  SUBGOAL_THEN
   `ns_wbound S1 (ns_beps (ns69_h c)) ns_bS (\n. ns_shelld c) (\n. ns_shellw c) alpha
      (\n p. (D:num->real^2->real^1) n (ns_zt p))`
    ASSUME_TAC THENL
   [UNDISCH_TAC `ns_scls (ns69_h c) n0 alpha (D:num->real^2->real^1)` THEN
    REWRITE_TAC[ns_scls; ns_wbound] THEN STRIP_TAC THEN
    X_GEN_TAC `l:num list` THEN
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN DISCH_TAC THEN
    ASM_CASES_TAC `ALL (\i. i = 2 \/ i = 3) (l:num list)` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `MAP (\i. i - 1) (l:num list)`) THEN ANTS_TAC THENL
       [REWRITE_TAC[ALL_MAP; o_DEF; DIMINDEX_2] THEN
        UNDISCH_TAC `ALL (\i. i = 2 \/ i = 3) (l:num list)` THEN
        MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN BETA_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
      MAP_EVERY EXISTS_TAC [`abs C / c0`; `b:num`] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN EXPAND_TAC "S1" THEN
      COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:num list`; `ns69_h c`; `(D:num->real^2->real^1) n`] NS_PF_RANKUPD_ZT_ITER) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC NS_PF_RANKUPD_SM_ALG THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_POS_LE; NS_PF_CLASSES_BEPS] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `ns_zt (p:real^(3,2)finite_sum)`]) THEN
        ASM_SIMP_TAC[NS_PF_RADIAL_LDOM_ZTDOM];
        REWRITE_TAC[ns_bS] THEN SIMP_TAC[REAL_POW_LE; REAL_POS];
        ASM_MESON_TAC[NS_PF_CLASSES_SHELL]];
      MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN EXPAND_TAC "S1" THEN
      COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:num list`; `ns69_h c`; `(D:num->real^2->real^1) n`] NS_PF_RANKUPD_ZT_ITER) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[NORM_0; REAL_MUL_LZERO; REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `S1:num->real^(3,2)finite_sum->bool`;
                 `{p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ ns_Xc (ns69_h c) (fstcart p) < X1} UNION
                  {p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ X2 < ns_Xc (ns69_h c) (fstcart p)}`;
                 `(P:real^3->real^1) o ns_pfrad_gam (ns69_h c)`;
                 `\n p. (D:num->real^2->real^1) n (ns_zt p)`] NS_PF_RADIAL_WB_CUTPROD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_UNION THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_XBAND];
      GEN_TAC THEN EXPAND_TAC "S1" THEN COND_CASES_TAC THEN
      SIMP_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY];
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET]; ALL_TAC] THEN
      UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN S1 (n:num))` THEN EXPAND_TAC "S1" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNION; DE_MORGAN_THM; REAL_NOT_LE];
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; o_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_ZT_COMP_SMOOTH THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_mcls] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `smooth_map_on (ns_ldom (ns69_h c)) ((P:real^3->real^1) o ns_pfrad_gam (ns69_h c))` THEN
      REWRITE_TAC[o_DEF];
      MATCH_MP_TAC NS_PF_RANKUPD_ZT_COMP_SMOOTH THEN ASM_SIMP_TAC[ETA_AX]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `fstcart (ns_tshift a (p:real^(3,2)finite_sum)) = fstcart p` ASSUME_TAC THENL
     [REWRITE_TAC[ns_tshift; FSTCART_PASTECART]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_zt; ns_pfrad_gam];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(P:real^3->real^1) (ns_pfrad_gam (ns69_h c) p) = vec 0`
      (fun th -> REWRITE_TAC[th; DROP_VEC; VECTOR_MUL_LZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_cshell c)` THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN
    SIMP_TAC[] THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_RANKUPD_F15B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f16: the M classes of the increments.  The band views of dv and  *)
(* gamma_d are sums of the band targets (S_alpha by chart compatibility)     *)
(* times fixed profiles of (R, Z, q) supported in the reserved patch, so the *)
(* transfer of f15 puts them in M_alpha (paper, Lemma 8.7: S_alpha to        *)
(* M_alpha).                                                                 *)
(* ========================================================================= *)

let NS_PF_RANKUPD_SUPP_OFFPATCH = prove
 (`!h (b:real->real) m1 m2 (x:real^3).
     &0 < m1 /\ m1 < m2 /\
     (!u. ~(b u = &0) ==> sqrt(&2 * m1) < u /\ u < sqrt(&2 * m2)) /\
     &0 < x$1 /\ &0 < ns_qs h x /\ (ns_Xc h x < m1 \/ m2 < ns_Xc h x)
     ==> b (x$1 / sqrt(ns_qs h x)) = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th
    (ASSUME `~((b:real->real) ((x:real^3)$1 / sqrt(ns_qs h x)) = &0)`))) THEN
  SUBGOAL_THEN `&0 < sqrt(ns_qs h x)` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc h x = ((x:real^3)$1 / sqrt(ns_qs h x)) pow 2 / &2` SUBST_ALL_TAC THENL
   [REWRITE_TAC[ns_Xc; REAL_POW_DIV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `&0 < ns_qs h x` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `u = (x:real^3)$1 / sqrt(ns_qs h x)` THEN
  TRY(REWRITE_TAC[TAUT `~(a /\ b) <=> a ==> b ==> F`]) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * m1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * m1 < u pow 2 /\ u pow 2 < &2 * m2` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `sqrt(&2 * m1) pow 2 = &2 * m1 /\ sqrt(&2 * m2) pow 2 = &2 * m2`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH] THEN ASM_SIMP_TAC[SQRT_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `u pow 2 / &2 < m1 \/ m2 < u pow 2 / &2` THEN ASM_REAL_ARITH_TAC);;

(* The coefficient weights of Lemma 8.7 as functions of w = (R, Z, q).       *)
let ns_pfru_wt = new_definition
 `ns_pfru_wt (c:ns69ctx) k (w:real^3) =
    (if k = 2 then inv(sqrt(w$3) pow 3) else if k = 3 then inv(sqrt(w$3) pow 2) else &1) /
    (w$3 rpow (--(ns_aexp (ns69_h c))) * ns_pfru_amp c (w$2 / w$3 rpow ns_dexp (ns69_h c)))`;;

let ns_pfru_pdv = new_definition
 `ns_pfru_pdv (c:ns69ctx) (eta:num->real->real) (m:num->num->real) k (w:real^3) =
    lift((m 0 k * eta 0 (w$1 / sqrt(w$3)) + m 1 k * eta 1 (w$1 / sqrt(w$3)) +
          m 2 k * eta 2 (w$1 / sqrt(w$3))) * ns_pfru_wt c k w)`;;

let ns_pfru_pgd = new_definition
 `ns_pfru_pgd (c:ns69ctx) (eta:num->real->real) (m:num->num->real) k (w:real^3) =
    lift((m 3 k * eta 3 (w$1 / sqrt(w$3)) + m 4 k * eta 4 (w$1 / sqrt(w$3))) * ns_pfru_wt c k w)`;;

let NS_PF_RANKUPD_AMP_POS = prove
 (`!(c:ns69ctx) x. ns69_fixed c ==> &0 < ns_pfru_amp c x`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  REWRITE_TAC[ns_pfru_amp] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[RPOW_POS_LT; REAL_ARITH `&0 < &2`; REAL_LT_INV_EQ; NS_PF_RANKUPD_ONE_PLUS_SQ]);;

let NS_PF_RANKUPD_WT_SMOOTH = prove
 (`!(c:ns69ctx) k. ns69_fixed c
     ==> smooth_map_on (ns_pfrad_W (ns69_h c)) (\w. lift(ns_pfru_wt c k w))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  SUBGOAL_THEN `open (ns_pfrad_W (ns69_h c))` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_RADIAL_OPEN_W]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^3. w IN ns_pfrad_W (ns69_h c) ==> &0 < w$3` ASSUME_TAC THENL
   [SIMP_TAC[ns_pfrad_W; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfrad_W (ns69_h c)) (\w:real^3. lift(w$3)) /\
                smooth_map_on (ns_pfrad_W (ns69_h c)) (\w:real^3. lift(w$2))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfru_wt; ns_pfru_amp] THEN
  ASM_CASES_TAC `k = 2` THEN ASM_REWRITE_TAC[] THEN
  TRY(ASM_CASES_TAC `k = 3` THEN ASM_REWRITE_TAC[]) THEN
  NS_PFRU_SM_TAC
   (X_GEN_TAC `w:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^3` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT; SQRT_POS_LT; REAL_POW_LT; REAL_ENTIRE; REAL_LT_INV_EQ;
                 REAL_ARITH `&0 < &2`; NS_PF_RANKUPD_ONE_PLUS_SQ;
                 REAL_INV_EQ_0; REAL_POW_EQ_0; SQRT_EQ_0; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT] THEN
    REWRITE_TAC[NS_PF_RANKUPD_ONE_PLUS_SQ] THEN TRY ASM_REAL_ARITH_TAC));;

let NS_PF_RANKUPD_ETAW_SMOOTH = prove
 (`!(c:ns69ctx) (eta:num->real->real) m j.
     ns69_fixed c /\ ns_pfru_frc c eta m
     ==> smooth_map_on (ns_pfrad_W (ns69_h c)) (\w:real^3. lift(eta j (w$1 / sqrt(w$3))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_SM_COMP1 THEN
  REWRITE_TAC[NS_PF_RADIAL_OPEN_W] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ns_pfru_frc c eta m` THEN SIMP_TAC[ns_pfru_frc]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_SM_DIV THEN
  SIMP_TAC[NS_PF_RADIAL_OPEN_W; SMOOTH_MAP_ON_LIFT_COORDINATE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SM_SQRT THEN
    SIMP_TAC[NS_PF_RADIAL_OPEN_W; SMOOTH_MAP_ON_LIFT_COORDINATE; ns_pfrad_W; IN_ELIM_THM];
    SIMP_TAC[ns_pfrad_W; IN_ELIM_THM; SQRT_EQ_0; REAL_LT_IMP_NZ]]);;

let NS_PF_RANKUPD_PROF_SMOOTH = prove
 (`!(c:ns69ctx) (eta:num->real->real) m k.
     ns69_fixed c /\ ns_pfru_frc c eta m
     ==> smooth_map_on (ns_pfrad_W (ns69_h c)) (\w. ns_pfru_pdv c eta m k w) /\
         smooth_map_on (ns_pfrad_W (ns69_h c)) (\w. ns_pfru_pgd c eta m k w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `k:num`] NS_PF_RANKUPD_WT_SMOOTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun j -> MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; j]
                        NS_PF_RANKUPD_ETAW_SMOOTH)) [`0`; `1`; `2`; `3`; `4`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `open (ns_pfrad_W (ns69_h c))` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_RADIAL_OPEN_W]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfru_pdv; ns_pfru_pgd] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC NS_PF_SB_SM_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_SB_SM_CONST]);;

print_string "NS_PF_RANKUPD_F16A_LOADED\n";;

(* The band views of dv and gamma_d as sums of targets times profiles.       *)
let NS_PF_RANKUPD_DV_DECOMP = prove
 (`!(c:ns69ctx) n0 eta m (Dp:real^2->real^3) n (p:real^(3,2)finite_sum).
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ n0 <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp) p =
         drop(ns_pfru_pdv c eta m 1 (ns_pfrad_gam (ns69_h c) p)) %
           lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$1) +
         drop(ns_pfru_pdv c eta m 2 (ns_pfrad_gam (ns69_h c) p)) %
           lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$2) +
         drop(ns_pfru_pdv c eta m 3 (ns_pfrad_gam (ns69_h c) p)) %
           lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$3) /\
         ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp) p =
         drop(ns_pfru_pgd c eta m 1 (ns_pfrad_gam (ns69_h c) p)) %
           lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$1) +
         drop(ns_pfru_pgd c eta m 2 (ns_pfrad_gam (ns69_h c) p)) %
           lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$2) +
         drop(ns_pfru_pgd c eta m 3 (ns_pfrad_gam (ns69_h c) p)) %
           lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart (p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `eta:num->real->real`; `m:num->num->real`; `Dp:real^2->real^3`;
                `n:num`; `fstcart (p:real^(3,2)finite_sum)`; `sndcart (p:real^(3,2)finite_sum)`]
    NS_PF_RANKUPD_VIEW_DV) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `eta:num->real->real`; `m:num->num->real`; `Dp:real^2->real^3`;
                `n:num`; `fstcart (p:real^(3,2)finite_sum)`; `sndcart (p:real^(3,2)finite_sum)`]
    NS_PF_RANKUPD_VIEW_GD) THEN
  ASM_REWRITE_TAC[PASTECART_FST_SND] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ns_pfru_bu; ns_pfru_ucoef; ns_pfru_pdv; ns_pfru_pgd; ns_pfru_wt; ns_pfrad_gam; ns_zt;
              VECTOR_2; VECTOR_3; NS_PF_RANKUPD_BTGT_ZT; ns_qs; LIFT_DROP] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ; real_div] THEN
  CONJ_TAC THEN CONV_TAC REAL_RING);;

(* The band targets of the physical defect field form an S_alpha family.      *)
let NS_PF_RANKUPD_BTGT_SCLS = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm alpha.
     ns_pfru_comp c g us Hs wpot wpr Psi vth pm /\
     ns_scls (ns69_h c) (ns69g_n0 g) alpha (ns_st_defects c g us Hs wpot wpr Psi vth)
     ==> ns_scls (ns69_h c) (ns69g_n0 g) alpha
           (\n y. ns_pfru_btgt c n (ns_pfru_dphys c g us Hs wpot wpr Psi vth) (vector[&0; y$1; y$2]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfru_comp; ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_PF_RADIAL_SCLS_LOCAL THEN
  EXISTS_TAC `ns_st_defects c g us Hs wpot wpr Psi vth` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `y:real^2`] NS_PF_RANKUPD_DEFECT_COMPAT) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ns_pfru_comp c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_pfru_comp] THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_RANKUPD_BTGT_ZT; VECTOR_3; ns_pfru_zphys]);;

let NS_PF_RANKUPD_PROF_OFFPATCH = prove
 (`!(c:ns69ctx) eta m k (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_pfru_frc c eta m /\ p IN ns_ldom (ns69_h c) /\
     (ns_Xc (ns69_h c) (fstcart p) < ns69_m1 c \/ ns69_m2 c < ns_Xc (ns69_h c) (fstcart p))
     ==> ns_pfru_pdv c eta m k (ns_pfrad_gam (ns69_h c) p) = vec 0 /\
         ns_pfru_pgd c eta m k (ns_pfrad_gam (ns69_h c) p) = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  SUBGOAL_THEN `&0 < ns69_m1 c` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (fstcart (p:real^(3,2)finite_sum))$1 /\ &0 < ns_qs (ns69_h c) (fstcart p)`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (eta:num->real->real) j ((fstcart (p:real^(3,2)finite_sum))$1 /
                                              sqrt(ns_qs (ns69_h c) (fstcart p))) = &0`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_SUPP_OFFPATCH THEN
    MAP_EVERY EXISTS_TAC [`ns69_m1 c`; `ns69_m2 c`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pfru_frc c eta m` THEN REWRITE_TAC[ns_pfru_frc] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfru_pdv; ns_pfru_pgd; ns_pfrad_gam; VECTOR_3] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_LZERO; LIFT_NUM]);;

let NS_PF_RANKUPD_MCLS_ADD3 = prove
 (`!(c:ns69ctx) n0 alpha (f1:num->real^(3,2)finite_sum->real^N) f2 f3.
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 alpha f1 /\ ns_mcls c n0 alpha f2 /\ ns_mcls c n0 alpha f3
     ==> ns_mcls c n0 alpha (\n p. f1 n p + f2 n p + f3 n p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `f2:num->real^(3,2)finite_sum->real^N`;
                 `f3:num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_MCLS_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `f1:num->real^(3,2)finite_sum->real^N`;
                 `\n p. (f2:num->real^(3,2)finite_sum->real^N) n p + f3 n p`] NS_PF_CLASSES_MCLS_ADD) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_RANKUPD_INCR_MCLS = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm alpha eta m.
     ns_pfru_comp c g us Hs wpot wpr Psi vth pm /\ ns_pfru_frc c eta m /\
     ns_scls (ns69_h c) (ns69g_n0 g) alpha (ns_st_defects c g us Hs wpot wpr Psi vth)
     ==> ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha
           (ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)) /\
         ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha
           (ns_pfru_gd c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_setup c g us` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfru_comp]; ALL_TAC] THEN
  SUBGOAL_THEN `ns69_fixed c /\ 4 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup; NS_PF_LABELS_GEO_BASE_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  ABBREV_TAC `Dp = ns_pfru_dphys c g us Hs wpot wpr Psi vth` THEN
  ABBREV_TAC `n0 = ns69g_n0 g` THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [EXPAND_TAC "n0" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `alpha:real`] NS_PF_RANKUPD_BTGT_SCLS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. ns_scls (ns69_h c) n0 alpha
          (\n y. lift((ns_pfru_btgt c n Dp (vector[&0; (y:real^2)$1; y$2]))$k))`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_SCLS_COMPONENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ns_mcls c n0 alpha
          (\n p. drop(ns_pfru_pdv c eta m k (ns_pfrad_gam (ns69_h c) p)) %
                 lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$k)) /\
        ns_mcls c n0 alpha
          (\n p. drop(ns_pfru_pgd c eta m k (ns_pfrad_gam (ns69_h c) p)) %
                 lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$k))`
    ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `k:num`]
      NS_PF_RANKUPD_PROF_SMOOTH) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN CONJ_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `ns69_m1 c`; `ns69_m2 c`;
                   `\n (y:real^2). lift((ns_pfru_btgt c n Dp (vector[&0; y$1; y$2]))$k)`]
      NS_PF_RANKUPD_SM_TRANSFER) THENL
     [DISCH_THEN(MP_TAC o SPEC `ns_pfru_pdv c eta m k`);
      DISCH_THEN(MP_TAC o SPEC `ns_pfru_pgd c eta m k`)] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    (ANTS_TAC THENL
      [REPEAT STRIP_TAC THEN
       MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `k:num`;
                     `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_PROF_OFFPATCH) THEN
       ASM_SIMP_TAC[];
       REWRITE_TAC[]]);
    ALL_TAC] THEN
  REWRITE_TAC[ns_Mcls] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THENL
   [EXISTS_TAC
     `\n p. drop(ns_pfru_pdv c eta m 1 (ns_pfrad_gam (ns69_h c) p)) %
              lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$1) +
            drop(ns_pfru_pdv c eta m 2 (ns_pfrad_gam (ns69_h c) p)) %
              lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$2) +
            drop(ns_pfru_pdv c eta m 3 (ns_pfrad_gam (ns69_h c) p)) %
              lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$3)`;
    EXISTS_TAC
     `\n p. drop(ns_pfru_pgd c eta m 1 (ns_pfrad_gam (ns69_h c) p)) %
              lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$1) +
            drop(ns_pfru_pgd c eta m 2 (ns_pfrad_gam (ns69_h c) p)) %
              lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$2) +
            drop(ns_pfru_pgd c eta m 3 (ns_pfrad_gam (ns69_h c) p)) %
              lift((ns_pfru_btgt c n Dp (vector[&0; (ns_zt p)$1; (ns_zt p)$2]))$3)`] THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC NS_PF_RANKUPD_MCLS_ADD3 THEN ASM_REWRITE_TAC[];
     REPEAT STRIP_TAC THEN
     MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `eta:num->real->real`; `m:num->num->real`;
                   `Dp:real^2->real^3`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_DV_DECOMP) THEN
     ASM_SIMP_TAC[]]));;

print_string "NS_PF_RANKUPD_F16B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f17: rows 1-2 as moments of the increment views; the view of     *)
(* dPsi is the stream potential T_1 of the view of gamma_d (8.14), so the    *)
(* gd part of Proposition 8.3 (ns_pf_radial_l82.ml) gives the classes        *)
(* of dPsi, of -D_z dPsi (in M_(alpha+1)) and of (D_r + 1/R) dPsi.           *)
(* ========================================================================= *)

let NS_PF_RANKUPD_INCR_YMEAN = prove
 (`!h n a (c:ns69ctx) n0 eta m Dp (x:real^3).
     ns_ymean (ns_view h n a (ns_pfru_dv c n0 eta m Dp)) x =
       ns_view h n a (ns_pfru_dv c n0 eta m Dp) (pastecart x (vec 0)) /\
     ns_ymean (ns_view h n a (ns_pfru_gd c n0 eta m Dp)) x =
       ns_view h n a (ns_pfru_gd c n0 eta m Dp) (pastecart x (vec 0)) /\
     ns_ymean (ns_view h n a (ns_pfru_dpsi c n0 eta m Dp)) x =
       ns_view h n a (ns_pfru_dpsi c n0 eta m Dp) (pastecart x (vec 0))`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_YMEAN_YCONST THEN
  GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_VIEW_YINDEP THEN REWRITE_TAC[NS_PF_RANKUPD_INCR_TSHIFT]);;

let NS_PF_RANKUPD_ROW_MOMENTS = prove
 (`!(c:ns69ctx) eta m n0 Dp n (y:real^2).
     ns69_fixed c /\ ns_pfru_frc c eta m /\ n0 <= n /\ y IN ns_ztdom (ns69_h c)
     ==> ns_rmom 2 (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp)) y = &0 /\
         ns_rmom 1 (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp)) y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `n0:num`; `Dp:real^2->real^3`;
                `n:num`; `y:real^2`; `vec 0:real^2`] NS_PF_RANKUPD_VIEW_ROWS) THEN
  ASM_REWRITE_TAC[ns_five_rows] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_rmom; NS_PF_RANKUPD_INCR_YMEAN; REAL_POW_1]);;

let NS_PF_RANKUPD_BU_ZT = prove
 (`!(c:ns69ctx) m n Dp (x:real^3) s j.
     ns_pfru_bu c m n Dp (vector[s; x$2; x$3]) j = ns_pfru_bu c m n Dp x j`,
  REWRITE_TAC[ns_pfru_bu; NS_PF_RANKUPD_BTGT_ZT; VECTOR_3]);;

(* The integrals of s eta_j(s / sg): stretched primitives.                   *)
let NS_PF_RANKUPD_E_STRETCH = prove
 (`!(c:ns69ctx) eta m j sg R.
     ns69_fixed c /\ ns_pfru_frc c eta m /\ &0 < sg /\ &0 <= R
     ==> real_integral (real_interval[&0,R]) (\s. s * eta j (s / sg)) =
         sg pow 2 * ns_pfru_E eta j (R / sg) /\
         (\s. s * eta j (s / sg)) real_integrable_on real_interval[&0,R]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o (eta:num->real->real) j o drop) /\
                (!x. ~(eta j x = &0) ==> sqrt(&2 * ns69_m1 c) < x /\ x < sqrt(&2 * ns69_m2 c))`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfru_frc c eta m` THEN REWRITE_TAC[ns_pfru_frc] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_ETA_CONT) THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * ns69_m1 c) /\ sqrt(&2 * ns69_m1 c) < sqrt(&2 * ns69_m2 c)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. u * (eta:num->real->real) j u`; `\s. s * (eta:num->real->real) j (s / sg)`;
                 `sg:real`; `sg:real`; `sqrt(&2 * ns69_m1 c)`; `sqrt(&2 * ns69_m2 c)`; `R / sg`]
    NS_PF_RANKUPD_STRETCH_LINE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(eta:num->real->real) j s = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(sg * s) / sg = s` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < sg` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `sg * R / sg = R` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < sg` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[ns_pfru_E] THEN CONJ_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
  SUBGOAL_THEN `(\s. (eta:num->real->real) j (s / sg)) = (\u. eta j u) o (\s. inv sg * s)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; real_div; REAL_MUL_SYM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
  SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
  REWRITE_TAC[SUBSET_UNIV; REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV; ETA_AX] THEN
  FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON o
    check (fun th -> is_comb(concl th) && can (find_term ((=) `drop`)) (concl th))));;

print_string "NS_PF_RANKUPD_F17A_LOADED\n";;

let NS_PF_RANKUPD_GD_PROFILE = prove
 (`!(c:ns69ctx) n0 eta m Dp n (p:real^(3,2)finite_sum) s.
     ns69_fixed c /\ n0 <= n /\ p IN ns_ldom (ns69_h c) /\ &0 <= s
     ==> s * drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp)
                    (pastecart (vector[s; (fstcart p)$2; (fstcart p)$3]) (vec 0))) =
         ns_pfru_bu c m n Dp (fstcart p) 3 * (s * eta 3 (s / sqrt(ns_qs (ns69_h c) (fstcart p)))) +
         ns_pfru_bu c m n Dp (fstcart p) 4 * (s * eta 4 (s / sqrt(ns_qs (ns69_h c) (fstcart p))))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_CASES_TAC `s = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID]; ALL_TAC] THEN
  SUBGOAL_THEN `vector[s; (fstcart (p:real^(3,2)finite_sum))$2; (fstcart p)$3]:real^3 IN ns_cdom (ns69_h c)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM; ns_qs; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `eta:num->real->real`; `m:num->num->real`; `Dp:real^2->real^3`;
                `n:num`; `vector[s; (fstcart (p:real^(3,2)finite_sum))$2; (fstcart p)$3]:real^3`;
                `vec 0:real^2`] NS_PF_RANKUPD_VIEW_GD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_3; NS_PF_RANKUPD_BU_ZT] THEN
  REWRITE_TAC[ns_qs; VECTOR_3] THEN CONV_TAC REAL_RING);;

(* (8.14): the view of dPsi is T_1 of the view of gamma_d.                   *)
let NS_PF_RANKUPD_STREAMPOT_DPSI = prove
 (`!(c:ns69ctx) (g:ns69geo) eta m n0 Dp n (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_pfru_frc c eta m /\ n0 <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_streampot c g n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp)) p =
         ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c n0 eta m Dp) p`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `fstcart (p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (fstcart (p:real^(3,2)finite_sum))$1 /\ &0 < ns_qs (ns69_h c) (fstcart p)`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `fstcart (p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` THEN
    REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `gv = ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp)` THEN
  ABBREV_TAC `sg = sqrt(ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum)))` THEN
  SUBGOAL_THEN `&0 < sg /\ sg pow 2 = ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ABBREV_TAC `b3 = ns_pfru_bu c m n Dp (fstcart (p:real^(3,2)finite_sum)) 3` THEN
  ABBREV_TAC `b4 = ns_pfru_bu c m n Dp (fstcart (p:real^(3,2)finite_sum)) 4` THEN
  SUBGOAL_THEN `!s. drop((gv:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s)) =
                    drop(gv (pastecart (vector[s; (fstcart p)$2; (fstcart p)$3]) (vec 0)))`
    ASSUME_TAC THENL
   [GEN_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "gv" THEN REWRITE_TAC[ns_rshift] THEN
    MATCH_MP_TAC NS_PF_RANKUPD_VIEW_YINDEP THEN REWRITE_TAC[NS_PF_RANKUPD_INCR_TSHIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. &0 <= s
        ==> s * drop((gv:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s)) =
            b3 * (s * eta 3 (s / sg)) + b4 * (s * eta 4 (s / sg))`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["gv"; "b3"; "b4"; "sg"] THEN
    MATCH_MP_TAC NS_PF_RANKUPD_GD_PROFILE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral {s | &0 <= s} (\s. s * drop((gv:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s))) =
    &0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `n0:num`; `Dp:real^2->real^3`;
                  `n:num`; `vector[(fstcart (p:real^(3,2)finite_sum))$2; (fstcart p)$3]:real^2`;
                  `vec 0:real^2`] NS_PF_RANKUPD_VIEW_ROWS) THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_LDOM_ZT] THEN REWRITE_TAC[ns_five_rows; VECTOR_2] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,(fstcart (p:real^(3,2)finite_sum))$1])
      (\s. s * drop((gv:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s))) =
    b3 * (sg pow 2 * ns_pfru_E eta 3 ((fstcart p)$1 / sg)) +
    b4 * (sg pow 2 * ns_pfru_E eta 4 ((fstcart p)$1 / sg))` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[&0,(fstcart (p:real^(3,2)finite_sum))$1])
                  (\s. b3 * (s * eta 3 (s / sg)) + b4 * (s * eta 4 (s / sg)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY (fun j -> MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; j;
                                      `sg:real`; `(fstcart (p:real^(3,2)finite_sum))$1`]
                          NS_PF_RANKUPD_E_STRETCH)) [`3`; `4`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL];
    ALL_TAC] THEN
  REWRITE_TAC[ns_streampot; ns_Te; ns_rIc; ns_rI; ns_rJ; NS_PF_RANKUPD_RSHIFT_FST; VECTOR_3;
              DROP_CMUL; REAL_POW_1] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `eta:num->real->real`; `m:num->num->real`; `Dp:real^2->real^3`;
                `n:num`; `fstcart (p:real^(3,2)finite_sum)`; `sndcart (p:real^(3,2)finite_sum)`]
    NS_PF_RANKUPD_VIEW_DPSI) THEN
  ASM_REWRITE_TAC[PASTECART_FST_SND] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN
  SUBGOAL_THEN `sqrt(ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))) = sg` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = `sg pow 2 = ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))`)) THEN
  UNDISCH_TAC `&0 < (fstcart (p:real^(3,2)finite_sum))$1` THEN CONV_TAC REAL_FIELD);;

print_string "NS_PF_RANKUPD_F17B_LOADED\n";;

let NS_PF_RANKUPD_COP_LOCAL = prove
 (`!h n (f:real^(3,2)finite_sum->real^N) g p.
     &0 < h /\ h < &1 / &2 /\ (!q. q IN ns_ldom h ==> f q = g q) /\ p IN ns_ldom h
     ==> ns_cop_r h n f p = ns_cop_r h n g p /\ ns_cop_z h n f p = ns_cop_z h n g p /\
         ns_cop_t h n f p = ns_cop_t h n g p /\ f p = g p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^(3,2)finite_sum->real^N) p = partial_derivative i g p`
    ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`[i:num]`; `ns_ldom h`; `f:real^(3,2)finite_sum->real^N`;
                   `g:real^(3,2)finite_sum->real^N`; `p:real^(3,2)finite_sum`]
      NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
    ASM_SIMP_TAC[iterated_partial; NS_PF_MEANFIX_OPEN_LDOM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_cop_r; ns_cop_z; ns_cop_t; ns_tdir]);;

(* The classes of dPsi and of its curl components (8.14), via Prop 8.3.      *)
let NS_PF_RANKUPD_DPSI_CLASSES = prove
 (`!(c:ns69ctx) g us alpha eta m Dp.
     ns69_setup c g us /\ ns_geo_mean c g /\ ns_pfru_frc c eta m /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha (ns_pfru_gd c (ns69g_n0 g) eta m Dp)
     ==> ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) alpha (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp) /\
         ns_mcls c (ns69g_n0 g) (alpha + &1)
           (\n p. --(ns_cop_z (ns69_h c) n
                       (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) p)) /\
         ns_mcls c (ns69g_n0 g) alpha
           (\n p. ns_cop_r (ns69_h c) n
                    (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) p +
                  inv((fstcart p)$1) %
                  ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 4 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup; NS_PF_LABELS_GEO_BASE_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `\n. ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)`]
    (CONJUNCT2 NS_PROP_8_3)) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha (ns_pfru_gd c (ns69g_n0 g) eta m Dp)` THEN
    ASM_REWRITE_TAC[ns_Mcls] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `ns69g_n0 g`;
                  `Dp:real^2->real^3`; `n:num`; `y:real^2`] NS_PF_RANKUPD_ROW_MOMENTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_streampot c g n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)) p =
              ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp) p`
    (LABEL_TAC "sp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_STREAMPOT_DPSI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_cop_r (ns69_h c) n
                (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) p =
              ns_cop_r (ns69_h c) n
                (ns_streampot c g n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp))) p /\
              ns_cop_z (ns69_h c) n
                (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) p =
              ns_cop_z (ns69_h c) n
                (ns_streampot c g n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp))) p`
    (LABEL_TAC "cops") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`;
                   `ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)`;
                   `ns_streampot c g n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp))`;
                   `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_COP_LOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
                    USE_THEN "sp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_Mcls] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THENL
   [EXISTS_TAC `\n. ns_streampot c g n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp))`;
    EXISTS_TAC `\n p. --(ns_cop_z (ns69_h c) n
                       (ns_streampot c g n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp))) p)`;
    EXISTS_TAC `\n p. ns_cop_r (ns69_h c) n
                       (ns_streampot c g n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp))) p +
                     inv((fstcart p)$1) %
                     ns_streampot c g n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)) p`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REMOVE_THEN "cops" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
  REMOVE_THEN "sp" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

print_string "NS_PF_RANKUPD_F17C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f18: chart transfer.  A mean class of the band views of one      *)
(* global lifted field makes the field smooth and Z^2-periodic on ns_creg.   *)
(* A renamed copy of NS_PF_CORE_MCLS_CREG and its helpers from               *)
(* ns_pf_cycle_core.ml, copied so that this unit does not load that file's   *)
(* unrelated prerequisites (pulse, covariance, phase); used for the          *)
(* regularity of the new state with pm'.                                     *)
(* ========================================================================= *)

(* Linear maps are smooth on open sets.                                      *)
let NS_PF_RANKUPD_CT_SM_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. x`; `f:real^M->real^N`] SMOOTH_MAP_ON_LINEAR_O) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]);;

(* The band-n chart map of the lifted global space, inverse to the view.    *)
let NS_PF_RANKUPD_CT_CHARTMAP_SMOOTH = prove
 (`!h n k (s:real^(3,2)finite_sum->bool).
     open s
     ==> smooth_map_on s (\P. pastecart (ns_chart h n (fstcart P)) (ns_Jpow k (sndcart P)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\P:real^(3,2)finite_sum. pastecart (ns_chart h n (fstcart P)) (ns_Jpow k (sndcart P))) =
    (\P. (\P. pastecart (vector[(fstcart P)$1 * inv(sqrt(ns_bQ n));
                                (fstcart P)$2 * inv(ns_bQ n rpow ns_dexp h);
                                --((fstcart P)$3) * inv(ns_bQ n)]:real^3)
                        (ns_Jpow k (sndcart P))) P +
         pastecart (vector[&0; &0; inv(ns_bQ n)]:real^3) (vec 0:real^2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; PASTECART_ADD; VECTOR_ADD_RID] THEN GEN_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ns_chart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; real_div] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_CT_SM_LINEAR THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LINEAR_PASTECART THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL] THEN
    REPEAT STRIP_TAC THEN CONV_TAC REAL_RING;
    SUBGOAL_THEN `(\P:real^(3,2)finite_sum. ns_Jpow k (sndcart P)) = ns_Jpow k o sndcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_SNDCART; NS_PF_CLASSES_JPOW_LINEAR]]);;

let NS_PF_RANKUPD_CT_VIEW_CHARTMAP = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) P.
     ns_view h n a G (pastecart (ns_chart h n (fstcart P)) (ns_Jpow (ns_clev h n) (sndcart P))) =
     ns_bQ n rpow a % G P`,
  REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_LABELS_UNCHART;
              NS_PF_SB_JIPOW_JPOW; PASTECART_FST_SND]);;

let NS_PF_RANKUPD_CT_FROM_VIEW = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) P.
     G P = inv(ns_bQ n rpow a) %
           ns_view h n a G (pastecart (ns_chart h n (fstcart P)) (ns_Jpow (ns_clev h n) (sndcart P)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_RANKUPD_CT_VIEW_CHARTMAP; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN `inv(ns_bQ n rpow a) * ns_bQ n rpow a = &1` (fun th -> REWRITE_TAC[th; VECTOR_MUL_LID]) THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  SIMP_TAC[RPOW_POS_LT; NS_PF_LABELS_BQ_POS]);;

(* Every point of the chart region union lies in some band chart, n >= n0. *)
let NS_PF_RANKUPD_CT_CREG_COVER = prove
 (`!(c:ns69ctx) (g:ns69geo) (P:real^(3,2)finite_sum).
     ns69_fixed c /\ P IN ns_creg c g
     ==> ?n. ns69g_n0 g <= n /\ ns_chart (ns69_h c) n (fstcart P) IN ns_cdom (ns69_h c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_creg; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `x = fstcart (P:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `z0 = pastecart (vector[(x:real^3)$1; &0; x$2]:real^3) (lift(x$3)):real^(3,1)finite_sum` THEN
  SUBGOAL_THEN `ns_rr2 (z0:real^(3,1)finite_sum) = (x:real^3)$1 pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN REWRITE_TAC[ns_rr2; FSTCART_PASTECART; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_mer (z0:real^(3,1)finite_sum) = x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_mer] THEN ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
    EXPAND_TAC "z0" THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP; CART_EQ; DIMINDEX_3; FORALL_3];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(sndcart (z0:real^(3,1)finite_sum)) = (x:real^3)$3 /\
                ns_qq (ns69_h c) z0 = ns_q (ns69_h c) (x$2) (&1 - x$3)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN REWRITE_TAC[ns_qq; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?n. ns69g_n0 g <= n /\ ns_bQ n / &4 < ns_qq (ns69_h c) z0 /\ ns_qq (ns69_h c) z0 < &4 * ns_bQ n`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `ns_qq (ns69_h c) z0 < ns_bQ (ns69g_n0 g) / &2` THENL
     [MP_TAC(SPECL [`ns69_h c`; `ns69g_n0 g`; `z0:real^(3,1)finite_sum`] NS_PF_SB_COVER) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `ns69g_n0 g` THEN REWRITE_TAC[LE_REFL] THEN
      MP_TAC(SPEC `ns69g_n0 g` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_chart (ns69_h c) n x = ns_chart (ns69_h c) n (ns_mer (z0:real^(3,1)finite_sum))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_SB_CDOM_CHART] THEN ASM_SIMP_TAC[REAL_POW_LT]);;

let NS_PF_RANKUPD_CT_CHARTMAP_OPEN = prove
 (`!h n k (S:real^(3,2)finite_sum->bool).
     open S ==> open {P:real^(3,2)finite_sum | pastecart (ns_chart h n (fstcart P)) (ns_Jpow k (sndcart P)) IN S}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:real^(3,2)finite_sum` THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `k:num`; `(:real^(3,2)finite_sum)`] NS_PF_RANKUPD_CT_CHARTMAP_SMOOTH) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

(* The band-n chart region of the lifted global space.                      *)
let ns_pfru_U = new_definition
 `ns_pfru_U (c:ns69ctx) n =
    {P:real^(3,2)finite_sum | pastecart (ns_chart (ns69_h c) n (fstcart P))
                                        (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P)) IN ns_ldom (ns69_h c)}`;;

let NS_PF_RANKUPD_CT_U_OPEN = prove
 (`!(c:ns69ctx) n. ns69_fixed c ==> open(ns_pfru_U c n)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_pfru_U] THEN MATCH_MP_TAC NS_PF_RANKUPD_CT_CHARTMAP_OPEN THEN
  MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]);;

(* Chart transfer: a mean class of views of one global field makes the field *)
(* smooth and torus-periodic on the chart region.                            *)
let NS_PF_RANKUPD_CT_MCLS_CREG = prove
 (`!(c:ns69ctx) (g:ns69geo) a alpha (G:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ ns_Mcls c (ns69g_n0 g) a alpha G
     ==> smooth_map_on (ns_creg c g) G /\
         (!p k. p IN ns_creg c g /\ ns_zvec k ==> G (ns_tshift k p) = G p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Mcls; ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "views") (K ALL_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_creg c g SUBSET UNIONS {ns_pfru_U c n | ns69g_n0 g <= n}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN X_GEN_TAC `P:real^(3,2)finite_sum` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `P:real^(3,2)finite_sum`] NS_PF_RANKUPD_CT_CREG_COVER) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_pfru_U; IN_ELIM_THM; ns_ldom; FSTCART_PASTECART];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `UNIONS {ns_pfru_U c n | ns69g_n0 g <= n}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[NS_PF_RANKUPD_CT_U_OPEN];
      ALL_TAC] THEN
    X_GEN_TAC `P:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ns_pfru_U c n` THEN
    EXISTS_TAC `\P:real^(3,2)finite_sum. inv(ns_bQ n rpow a) %
                  ns_view (ns69_h c) n a (G:real^(3,2)finite_sum->real^N)
                          (pastecart (ns_chart (ns69_h c) n (fstcart P))
                                     (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P)))` THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_CT_U_OPEN] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN X_GEN_TAC `Q:real^(3,2)finite_sum` THEN
      DISCH_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_RANKUPD_CT_U_OPEN] THEN
      MP_TAC(ISPECL [`ns_pfru_U c n`; `ns_ldom (ns69_h c)`;
                     `\P:real^(3,2)finite_sum. pastecart (ns_chart (ns69_h c) n (fstcart P))
                                                         (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P))`;
                     `ns_view (ns69_h c) n a (G:real^(3,2)finite_sum->real^N)`] SMOOTH_MAP_ON_COMPOSE_OPEN) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_RANKUPD_CT_U_OPEN] THEN
      ASM_SIMP_TAC[NS_PF_RANKUPD_CT_CHARTMAP_SMOOTH; NS_PF_RANKUPD_CT_U_OPEN] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_pfru_U; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[GSYM NS_PF_RANKUPD_CT_FROM_VIEW]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `P:real^(3,2)finite_sum`] NS_PF_RANKUPD_CT_CREG_COVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[SPECL [`ns69_h c`; `n:num`; `a:real`] NS_PF_RANKUPD_CT_FROM_VIEW] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MP_TAC(ISPEC `ns_clev (ns69_h c) n` NS_PF_CLASSES_JPOW_LINEAR) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP LINEAR_ADD th]) THEN
  USE_THEN "views" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MP (ASSUME `ns69g_n0 g <= n`) o SPEC `n:num`) THEN
  DISCH_THEN(MP_TAC o SPECL [`pastecart (ns_chart (ns69_h c) n (fstcart (P:real^(3,2)finite_sum)))
                                        (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P))`;
                             `ns_Jpow (ns_clev (ns69_h c) n) k`]) THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; SIMP_TAC[]]);;

(* Lowering the wave exponent for the actual envelope (truncation trick).   *)

print_string "NS_PF_RANKUPD_F18_LOADED\n";;

(* ========================================================================= *)
(* Fragment f19: the exact new defects (8.27).  Generic radial-moment       *)
(* identities: for band functions, the base-linear parts of the recomputed   *)
(* defects are cancelled by rows 3-5 of (8.25), leaving the quadratic terms  *)
(* and R_g = g_r,new - g_r - (2 V / R) Delta v.                              *)
(* ========================================================================= *)

let NS_PF_RANKUPD_RMOM_SPLIT2 = prove
 (`!(c:ns69ctx) e (f:real^(3,2)finite_sum->real^1) f1 f2 (y:real^2).
     ns69_fixed c /\ ns_pfru_bf c f1 /\ ns_pfru_bf c f2 /\ y IN ns_ztdom (ns69_h c) /\
     (!p. p IN ns_ldom (ns69_h c) ==> f p = f1 p + f2 p)
     ==> ns_rmom e f y = ns_rmom e f1 y + ns_rmom e f2 y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ns_rmom e (\p. (f1:real^(3,2)finite_sum->real^1) p + f2 p) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `e:num`; `f1:real^(3,2)finite_sum->real^1`;
                   `f2:real^(3,2)finite_sum->real^1`; `y:real^2`] NS_PF_RANKUPD_RMOM_ADD) THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_RANKUPD_RMOM_SPLIT3 = prove
 (`!(c:ns69ctx) e (f:real^(3,2)finite_sum->real^1) f1 f2 f3 (y:real^2).
     ns69_fixed c /\ ns_pfru_bf c f1 /\ ns_pfru_bf c f2 /\ ns_pfru_bf c f3 /\
     y IN ns_ztdom (ns69_h c) /\
     (!p. p IN ns_ldom (ns69_h c) ==> f p = f1 p + f2 p + f3 p)
     ==> ns_rmom e f y = ns_rmom e f1 y + ns_rmom e f2 y + ns_rmom e f3 y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `e:num`; `f:real^(3,2)finite_sum->real^1`;
                 `f1:real^(3,2)finite_sum->real^1`;
                 `\p. (f2:real^(3,2)finite_sum->real^1) p + f3 p`; `y:real^2`] NS_PF_RANKUPD_RMOM_SPLIT2) THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_BF_ADD] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `e:num`; `f2:real^(3,2)finite_sum->real^1`;
                 `f3:real^(3,2)finite_sum->real^1`; `y:real^2`] NS_PF_RANKUPD_RMOM_ADD) THEN
  ASM_REWRITE_TAC[]);;

(* Radial moments of Y-independent functions.                               *)
let NS_PF_RANKUPD_RMOM_YIND = prove
 (`!e (f:real^(3,2)finite_sum->real^1) (y:real^2).
     (!x H H'. f(pastecart x H) = f(pastecart x H'))
     ==> ns_rmom e f y =
         real_integral {s | &0 <= s}
           (\s. s pow e * drop(f(pastecart (vector[s; y$1; y$2]) (vec 0))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rmom] THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_PF_RANKUPD_YMEAN_YCONST THEN ASM_MESON_TAC[]);;

(* (C1): the pressure defect.                                                *)
let NS_PF_RANKUPD_NEWDEF_P = prove
 (`!(c:ns69ctx) (gr:real^(3,2)finite_sum->real^1) gr' (Vb:real^3->real) dv Pt (y:real^2).
     ns69_fixed c /\ y IN ns_ztdom (ns69_h c) /\
     ns_pfru_bf c gr /\ ns_pfru_bf c gr' /\
     ns_pfru_bf c (\p. (&2 * Vb (fstcart p) / (fstcart p)$1) % dv p) /\
     (!x H H'. (dv:real^(3,2)finite_sum->real^1) (pastecart x H) = dv (pastecart x H')) /\
     real_integral {s | &0 <= s}
       (\s. &2 * Vb (vector[s; y$1; y$2]) / s * drop(dv (pastecart (vector[s; y$1; y$2]) (vec 0)))) = --Pt /\
     ns_rmom 0 gr y = Pt
     ==> ns_rmom 0 gr' y =
         ns_rmom 0 (\p. gr' p - gr p - (&2 * Vb (fstcart p) / (fstcart p)$1) % dv p) y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_rmom 0 (\p. (&2 * (Vb:real^3->real) (fstcart p) / (fstcart p)$1) %
                   (dv:real^(3,2)finite_sum->real^1) p) y = --Pt` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`0`; `\p. (&2 * (Vb:real^3->real) (fstcart p) / (fstcart p)$1) %
                             (dv:real^(3,2)finite_sum->real^1) p`; `y:real^2`] NS_PF_RANKUPD_RMOM_YIND) THEN
    ANTS_TAC THENL [REWRITE_TAC[FSTCART_PASTECART] THEN ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[FSTCART_PASTECART; VECTOR_3; DROP_CMUL] THEN
    REWRITE_TAC[real_pow; REAL_MUL_LID] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `0`; `\p. (gr':real^(3,2)finite_sum->real^1) p - gr p -
                                        (&2 * (Vb:real^3->real) (fstcart p) / (fstcart p)$1) % dv p`;
                 `gr':real^(3,2)finite_sum->real^1`; `\p. --((gr:real^(3,2)finite_sum->real^1) p)`;
                 `\p. --((&2 * (Vb:real^3->real) (fstcart p) / (fstcart p)$1) % (dv:real^(3,2)finite_sum->real^1) p)`;
                 `y:real^2`] NS_PF_RANKUPD_RMOM_SPLIT3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `\p:real^(3,2)finite_sum. vec 0:real^1`; `gr:real^(3,2)finite_sum->real^1`]
        NS_PF_RANKUPD_BF_SUB) THEN
      ASM_REWRITE_TAC[VECTOR_SUB_LZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[ns_pfru_bf; SMOOTH_MAP_ON_CONST];
      MP_TAC(ISPECL [`c:ns69ctx`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
                     `\p. (&2 * (Vb:real^3->real) (fstcart p) / (fstcart p)$1) % (dv:real^(3,2)finite_sum->real^1) p`]
        NS_PF_RANKUPD_BF_SUB) THEN
      ASM_REWRITE_TAC[VECTOR_SUB_LZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[ns_pfru_bf; SMOOTH_MAP_ON_CONST];
      REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `0`; `\p:real^(3,2)finite_sum. vec 0:real^1`; `gr:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RANKUPD_RMOM_SUB) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `0`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
                 `\p. (&2 * (Vb:real^3->real) (fstcart p) / (fstcart p)$1) % (dv:real^(3,2)finite_sum->real^1) p`;
                 `y:real^2`] NS_PF_RANKUPD_RMOM_SUB) THEN
  ASM_REWRITE_TAC[VECTOR_SUB_LZERO] THEN
  SUBGOAL_THEN `ns_pfru_bf c (\p:real^(3,2)finite_sum. vec 0:real^1)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ns_pfru_bf; SMOOTH_MAP_ON_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_rmom 0 (\p:real^(3,2)finite_sum. vec 0:real^1) y = &0` SUBST1_TAC THENL
   [REWRITE_TAC[ns_rmom; ns_ymean; INTEGRAL_0; DROP_VEC; REAL_MUL_RZERO; REAL_INTEGRAL_0]; ALL_TAC] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

print_string "NS_PF_RANKUPD_F19A_LOADED\n";;

let NS_PF_RANKUPD_RMOM_YIND_INT = prove
 (`!(c:ns69ctx) e (f:real^(3,2)finite_sum->real^1) (y:real^2).
     ns69_fixed c /\ ns_pfru_bf c f /\ y IN ns_ztdom (ns69_h c) /\
     (!x H H'. f(pastecart x H) = f(pastecart x H'))
     ==> (\s. s pow e * drop(f(pastecart (vector[s; y$1; y$2]) (vec 0)))) real_integrable_on {s | &0 <= s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `e:num`; `f:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RANKUPD_BF_RMOM_INT) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real` THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_PF_RANKUPD_YMEAN_YCONST THEN ASM_MESON_TAC[]);;

(* (C2): the azimuthal flux defect.                                          *)
let NS_PF_RANKUPD_NEWDEF_J = prove
 (`!(c:ns69ctx) (B2:real^3->real) B3 (m2:real^(3,2)finite_sum->real) m3 w dv dg Jth (y:real^2).
     ns69_fixed c /\ y IN ns_ztdom (ns69_h c) /\
     ns_pfru_bf c (\p. lift(B3 (fstcart p) * m2 p + B2 (fstcart p) * m3 p + m3 p * m2 p + w p)) /\
     ns_pfru_bf c (\p. lift(B3 (fstcart p) * dv p + B2 (fstcart p) * dg p)) /\
     ns_pfru_bf c (\p. lift(m3 p * dv p + dg p * m2 p + dg p * dv p)) /\
     (!x H H'. dv (pastecart x H) = dv (pastecart x H') /\ dg (pastecart x H) = dg (pastecart x H')) /\
     real_integral {s | &0 <= s}
       (\s. s pow 2 * (B3 (vector[s; y$1; y$2]) * dv (pastecart (vector[s; y$1; y$2]) (vec 0)) +
                       B2 (vector[s; y$1; y$2]) * dg (pastecart (vector[s; y$1; y$2]) (vec 0)))) = --Jth /\
     ns_rmom 2 (\p. lift(B3 (fstcart p) * m2 p + B2 (fstcart p) * m3 p + m3 p * m2 p + w p)) y = Jth
     ==> ns_rmom 2 (\p. lift(B3 (fstcart p) * (m2 p + dv p) + B2 (fstcart p) * (m3 p + dg p) +
                             (m3 p + dg p) * (m2 p + dv p) + w p)) y =
         ns_rmom 2 (\p. lift(m3 p * dv p + dg p * m2 p + dg p * dv p)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `2`;
                 `\p. lift((B3:real^3->real) (fstcart p) * ((m2:real^(3,2)finite_sum->real) p + dv p) +
                           (B2:real^3->real) (fstcart p) * (m3 p + dg p) + (m3 p + dg p) * (m2 p + dv p) + w p)`;
                 `\p. lift((B3:real^3->real) (fstcart p) * (m2:real^(3,2)finite_sum->real) p +
                           (B2:real^3->real) (fstcart p) * m3 p + m3 p * m2 p + w p)`;
                 `\p. lift((B3:real^3->real) (fstcart p) * (dv:real^(3,2)finite_sum->real) p +
                           (B2:real^3->real) (fstcart p) * dg p)`;
                 `\p. lift((m3:real^(3,2)finite_sum->real) p * (dv:real^(3,2)finite_sum->real) p +
                           dg p * (m2:real^(3,2)finite_sum->real) p + dg p * dv p)`;
                 `y:real^2`] NS_PF_RANKUPD_RMOM_SPLIT3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ] THEN CONV_TAC REAL_RING;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ns_rmom 2 (\p. lift((B3:real^3->real) (fstcart p) * (dv:real^(3,2)finite_sum->real) p +
                        (B2:real^3->real) (fstcart p) * dg p)) y = --Jth` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`2`; `\p. lift((B3:real^3->real) (fstcart p) * (dv:real^(3,2)finite_sum->real) p +
                                  (B2:real^3->real) (fstcart p) * dg p)`; `y:real^2`] NS_PF_RANKUPD_RMOM_YIND) THEN
    ANTS_TAC THENL [REWRITE_TAC[FSTCART_PASTECART] THEN ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[LIFT_DROP; FSTCART_PASTECART] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_rmom 2 (\p. lift((B3:real^3->real) (fstcart p) * (m2:real^(3,2)finite_sum->real) p +
                                   (B2:real^3->real) (fstcart p) * m3 p + m3 p * m2 p +
                                   (w:real^(3,2)finite_sum->real) p)) y = Jth` THEN
  REAL_ARITH_TAC);;

let NS_PF_RANKUPD_INT_COMB = prove
 (`!(f1:real->real) f2 s k.
     f1 real_integrable_on s /\ f2 real_integrable_on s
     ==> real_integral s f1 - k * real_integral s f2 = real_integral s (\x. f1 x - k * f2 x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_SUB; REAL_INTEGRABLE_LMUL; REAL_INTEGRAL_LMUL]);;

(* (C3): the axial flux defect.                                              *)
let NS_PF_RANKUPD_NEWDEF_Z = prove
 (`!(c:ns69ctx) (B2:real^3->real) B3 (m3:real^(3,2)finite_sum->real) w dv dg
    (gr:real^(3,2)finite_sum->real^1) gr' Jz (y:real^2).
     ns69_fixed c /\ y IN ns_ztdom (ns69_h c) /\
     ns_pfru_bf c (\p. lift(&2 * B3 (fstcart p) * m3 p + m3 p pow 2 + w p)) /\
     ns_pfru_bf c (\p. lift(&2 * B3 (fstcart p) * dg p)) /\
     ns_pfru_bf c (\p. lift(&2 * m3 p * dg p + dg p pow 2)) /\
     ns_pfru_bf c gr /\ ns_pfru_bf c gr' /\
     ns_pfru_bf c (\p. lift(&2 * B2 (fstcart p) / (fstcart p)$1 * dv p)) /\
     (!x H H'. dv (pastecart x H) = dv (pastecart x H') /\ dg (pastecart x H) = dg (pastecart x H')) /\
     real_integral {s | &0 <= s}
       (\s. &2 * s * B3 (vector[s; y$1; y$2]) * dg (pastecart (vector[s; y$1; y$2]) (vec 0)) -
            s * B2 (vector[s; y$1; y$2]) * dv (pastecart (vector[s; y$1; y$2]) (vec 0))) = --Jz /\
     ns_rmom 1 (\p. lift(&2 * B3 (fstcart p) * m3 p + m3 p pow 2 + w p)) y - &1 / &2 * ns_rmom 2 gr y = Jz
     ==> ns_rmom 1 (\p. lift(&2 * B3 (fstcart p) * (m3 p + dg p) + (m3 p + dg p) pow 2 + w p)) y -
         &1 / &2 * ns_rmom 2 gr' y =
         ns_rmom 1 (\p. lift(&2 * m3 p * dg p + dg p pow 2)) y -
         &1 / &2 * ns_rmom 2 (\p. gr' p - gr p - lift(&2 * B2 (fstcart p) / (fstcart p)$1 * dv p)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `1`;
                 `\p. lift(&2 * (B3:real^3->real) (fstcart p) * ((m3:real^(3,2)finite_sum->real) p + dg p) +
                           (m3 p + dg p) pow 2 + (w:real^(3,2)finite_sum->real) p)`;
                 `\p. lift(&2 * (B3:real^3->real) (fstcart p) * (m3:real^(3,2)finite_sum->real) p +
                           m3 p pow 2 + (w:real^(3,2)finite_sum->real) p)`;
                 `\p. lift(&2 * (B3:real^3->real) (fstcart p) * (dg:real^(3,2)finite_sum->real) p)`;
                 `\p. lift(&2 * (m3:real^(3,2)finite_sum->real) p * (dg:real^(3,2)finite_sum->real) p +
                           dg p pow 2)`;
                 `y:real^2`] NS_PF_RANKUPD_RMOM_SPLIT3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ] THEN CONV_TAC REAL_RING;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ns_rmom 2 (\p. (gr':real^(3,2)finite_sum->real^1) p - gr p -
                         lift(&2 * (B2:real^3->real) (fstcart p) / (fstcart p)$1 * (dv:real^(3,2)finite_sum->real) p)) y =
                ns_rmom 2 gr' y - ns_rmom 2 gr y - ns_rmom 2 (\p:real^(3,2)finite_sum. lift(&2 * (B2:real^3->real) (fstcart p) / (fstcart p)$1 * (dv:real^(3,2)finite_sum->real) p)) y` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `2`; `\p. (gr':real^(3,2)finite_sum->real^1) p - gr p`;
                   `(\p:real^(3,2)finite_sum. lift(&2 * (B2:real^3->real) (fstcart p) / (fstcart p)$1 * (dv:real^(3,2)finite_sum->real) p))`; `y:real^2`] NS_PF_RANKUPD_RMOM_SUB) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `2`; `gr':real^(3,2)finite_sum->real^1`;
                   `gr:real^(3,2)finite_sum->real^1`; `y:real^2`] NS_PF_RANKUPD_RMOM_SUB) THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_BF_SUB; ETA_AX] THEN
    UNDISCH_TAC `ns_pfru_bf c (\p. lift (&2 * (B2:real^3->real) (fstcart p) / fstcart p$1 *
                                         (dv:real^(3,2)finite_sum->real) p))` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_rmom 1 (\p. lift(&2 * (B3:real^3->real) (fstcart p) * (dg:real^(3,2)finite_sum->real) p)) y -
    &1 / &2 * ns_rmom 2 (\p:real^(3,2)finite_sum. lift(&2 * (B2:real^3->real) (fstcart p) / (fstcart p)$1 * (dv:real^(3,2)finite_sum->real) p)) y = --Jz` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`1`; `\p. lift(&2 * (B3:real^3->real) (fstcart p) * (dg:real^(3,2)finite_sum->real) p)`;
                   `y:real^2`] NS_PF_RANKUPD_RMOM_YIND) THEN
    MP_TAC(ISPECL [`2`; `(\p:real^(3,2)finite_sum. lift(&2 * (B2:real^3->real) (fstcart p) / (fstcart p)$1 * (dv:real^(3,2)finite_sum->real) p))`; `y:real^2`] NS_PF_RANKUPD_RMOM_YIND) THEN
    REWRITE_TAC[FSTCART_PASTECART] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `1`; `\p. lift(&2 * (B3:real^3->real) (fstcart p) * (dg:real^(3,2)finite_sum->real) p)`;
                   `y:real^2`] NS_PF_RANKUPD_RMOM_YIND_INT) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `2`; `\p:real^(3,2)finite_sum. lift(&2 * (B2:real^3->real) (fstcart p) / (fstcart p)$1 *
                                                               (dv:real^(3,2)finite_sum->real) p)`;
                   `y:real^2`] NS_PF_RANKUPD_RMOM_YIND_INT) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_INT_COMB] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral {s | &0 <= s}
       (\s. &2 * s * (B3:real^3->real) (vector[s; (y:real^2)$1; y$2]) *
            (dg:real^(3,2)finite_sum->real) (pastecart (vector[s; y$1; y$2]) (vec 0)) -
            s * (B2:real^3->real) (vector[s; y$1; y$2]) *
            (dv:real^(3,2)finite_sum->real) (pastecart (vector[s; y$1; y$2]) (vec 0)))` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP; FSTCART_PASTECART; VECTOR_3] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN ASM_CASES_TAC `s = &0` THEN
    ASM_REWRITE_TAC[] THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN UNDISCH_TAC
   `ns_rmom 1 (\p. lift(&2 * (B3:real^3->real) (fstcart p) * (m3:real^(3,2)finite_sum->real) p +
                        m3 p pow 2 + (w:real^(3,2)finite_sum->real) p)) y - &1 / &2 * ns_rmom 2 gr y = Jz` THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_RANKUPD_F19B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f20: class helpers for the assembly: the zero class, regularity  *)
(* of the new state with the new pressure, torus derivatives of             *)
(* Y-independent fields, cop_t of Y-independent families, S classes of      *)
(* vector families from their components.                                    *)
(* ========================================================================= *)

let NS_PF_RANKUPD_MCLS_ZERO = prove
 (`!(c:ns69ctx) n0 alpha. ns_mcls c n0 alpha (\n p. vec 0:real^N)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_mcls; ns_wbound; SMOOTH_MAP_ON_CONST; NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NORM_0; REAL_MUL_LZERO; REAL_LE_REFL]);;

let NS_PF_RANKUPD_NEW_REGULAR_PM = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm (pm':real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     smooth_map_on (ns_creg c g) (\p. pm' p - pm p) /\
     (!p k. p IN ns_creg c g /\ ns_zvec k ==> pm' (ns_tshift k p) - pm (ns_tshift k p) = pm' p - pm p)
     ==> ns_st_regular c g us Hs wpot wpr Psi vth pm'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_st_regular; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!p. pm' p = (pm:real^(3,2)finite_sum->real^1) p + (pm' p - pm p)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `pm' = \p. (pm:real^(3,2)finite_sum->real^1) p + (pm' p - pm p)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN; ETA_AX];
    REPEAT STRIP_TAC THEN ONCE_ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]);;

(* Torus derivatives of Y-independent fields vanish.                        *)
let NS_PF_RANKUPD_YIND_PD45 = prove
 (`!(f:real^(3,2)finite_sum->real^1) p.
     f differentiable at p /\ (!x H H'. f(pastecart x H) = f(pastecart x H'))
     ==> partial_derivative 4 f p = vec 0 /\ partial_derivative 5 f p = vec 0 /\
         ns_tdir ns_vt f p = vec 0 /\ ns_tdir ns_vr f p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative 4 (f:real^(3,2)finite_sum->real^1) p = vec 0 /\
                partial_derivative 5 f p = vec 0` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LIFT_NUM] THEN CONJ_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
    ASM_REWRITE_TAC[NS_PF_RANKUPD_LINE_SLOT] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\s:real. drop((f:real^(3,2)finite_sum->real^1) p)` THEN
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01; HAS_REAL_DERIVATIVE_CONST] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_tdir; VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

(* cop_t of a Y-independent M_alpha family is in M_(alpha+1).                 *)
let NS_PF_RANKUPD_COPT_YIND = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 alpha f /\
     (!n x H H'. n0 <= n ==> f n (pastecart x H) = f n (pastecart x H'))
     ==> ns_mcls c n0 (alpha + &1) (\n p. ns_cop_t (ns69_h c) n (f n) p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `f:num->real^(3,2)finite_sum->real^1`]
    NS_PF_CLASSES_MCLS_OPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
  EXISTS_TAC `\n p. --(ns_beps (ns69_h c) n) % partial_derivative 3 ((f:num->real^(3,2)finite_sum->real^1) n) p` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cop_t] THEN
  MP_TAC(ISPECL [`(f:num->real^(3,2)finite_sum->real^1) n`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_YIND_PD45) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN
    UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls] THEN ASM_SIMP_TAC[];
    SIMP_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID]]);;

(* S classes of vector families from their components.                      *)
let NS_PF_RANKUPD_COMP_BOUND = prove
 (`!x C E S b SB.
     abs x <= C * E * S pow b * &1 /\ &0 < E /\ &0 <= S pow b /\ S pow b <= SB
     ==> abs x <= abs C * E * SB`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C * E * S pow b` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[REAL_MUL_RID]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs C * E * S pow b` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_PF_RANKUPD_SCLS_VEC3 = prove
 (`!hh n0 beta (G:num->real^2->real^3).
     &0 < hh /\ hh < &1 / &2 /\ 1 <= n0 /\
     ns_scls hh n0 beta (\n y. lift(G n y$1)) /\ ns_scls hh n0 beta (\n y. lift(G n y$2)) /\
     ns_scls hh n0 beta (\n y. lift(G n y$3))
     ==> ns_scls hh n0 beta G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. n0 <= n ==> smooth_map_on (ns_ztdom hh) ((G:num->real^2->real^3) n)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(G:num->real^2->real^3) n = \y. vector[G n y$1; G n y$2; G n y$3]` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTDOM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_scls]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_scls] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_scls hh n0 beta (\n y. lift((G:num->real^2->real^3) n y$1))` THEN
  UNDISCH_TAC `ns_scls hh n0 beta (\n y. lift((G:num->real^2->real^3) n y$2))` THEN
  UNDISCH_TAC `ns_scls hh n0 beta (\n y. lift((G:num->real^2->real^3) n y$3))` THEN
  REWRITE_TAC[ns_scls; ns_wbound] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (X_CHOOSE_TAC `b3:num`)) THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `b2:num`)) THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_TAC `b1:num`)) THEN
  MAP_EVERY EXISTS_TAC [`abs C1 + abs C2 + abs C3`; `b1 + b2 + b3:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:real^2`] o
                        check (fun th -> can (find_term ((=) t)) (concl th))))
    [`C1:real`; `C2:real`; `C3:real`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_ztdom hh`; `(G:num->real^2->real^3) n`] NS_PF_RANKUPD_IP_LIFTCOMP) THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTDOM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th; NORM_LIFT]) THEN
  ABBREV_TAC `v = iterated_partial l ((G:num->real^2->real^3) n) y` THEN
  ABBREV_TAC `E = ns_beps hh n rpow beta` THEN
  ABBREV_TAC `S = ns_bS n * &1` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < E /\ &1 <= S` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E"; "S"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
      REWRITE_TAC[ns_bS; REAL_MUL_RID] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. b <= b1 + b2 + b3 ==> &0 <= S pow b /\ S pow b <= S pow (b1 + b2 + b3)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((v:real^3)$1) <= abs C1 * E * S pow (b1 + b2 + b3) /\
                abs((v:real^3)$2) <= abs C2 * E * S pow (b1 + b2 + b3) /\
                abs((v:real^3)$3) <= abs C3 * E * S pow (b1 + b2 + b3)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_COMP_BOUND THENL
     [EXISTS_TAC `S:real` THEN EXISTS_TAC `b1:num`;
      EXISTS_TAC `S:real` THEN EXISTS_TAC `b2:num`;
      EXISTS_TAC `S:real` THEN EXISTS_TAC `b3:num`] THEN
    ASM_SIMP_TAC[ARITH_RULE `(b1:num) <= b1 + b2 + b3 /\ (b2:num) <= b1 + b2 + b3 /\ (b3:num) <= b1 + b2 + b3`];
    ALL_TAC] THEN
  MP_TAC(ISPEC `v:real^3` NORM_LE_L1) THEN REWRITE_TAC[DIMINDEX_3; SUM_3; REAL_MUL_RID] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_RANKUPD_F20A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f21: the supports of the increments.  dv and dPsi vanish off     *)
(* ns_creg and off the physical shell Xa < r^2 / (2 q) < Xb; beyond the     *)
(* patch the primitives E_j are the full moments M_j and row 2 of (8.25)    *)
(* (zero axial flux) kills sum_j U_j M_j.                                    *)
(* ========================================================================= *)

let NS_PF_RANKUPD_REG_PHYS = prove
 (`!h n0 (w:real^2).
     &0 < h /\ h < &1 / &2 /\ w IN ns_pfru_reg h n0
     ==> w$2 < &1 /\ &0 < ns_pfru_q h w /\ ns_pfru_q h w < &4 * ns_bQ n0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_reg; IN_ELIM_THM] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pfru_zt h n w IN ns_ztdom h` THEN
  REWRITE_TAC[ns_pfru_zt; ns_ztdom; IN_ELIM_THM; VECTOR_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_bQ n /\ &0 < ns_bQ n rpow ns_dexp h` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_RANKUPD_BQ_POS; NS_PF_RANKUPD_BQ_RPOW_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfru_q h w = ns_bQ n * ns_q h ((w:real^2)$1 / ns_bQ n rpow ns_dexp h) ((&1 - w$2) / ns_bQ n)`
    SUBST1_TAC THENL
   [REWRITE_TAC[ns_pfru_q] THEN
    MP_TAC(SPECL [`h:real`; `ns_bQ n`; `(w:real^2)$1 / ns_bQ n rpow ns_dexp h`; `(&1 - (w:real^2)$2) / ns_bQ n`]
      NS_PF_MEANFIX_Q_SIM) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_bQ n rpow (&1 / &2 - h) * (w:real^2)$1 / ns_bQ n rpow ns_dexp h = w$1 /\
                  ns_bQ n * (&1 - w$2) / ns_bQ n = &1 - w$2` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ns_dexp] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_DIV_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT; NS_PF_RANKUPD_BQ_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bQ n <= ns_bQ n0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_BQ_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `&0 < (&1 - (w:real^2)$2) / ns_bQ n` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&4 * ns_bQ n` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `&4 * ns_bQ n = ns_bQ n * &4` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_LMUL_EQ]];
      ASM_REAL_ARITH_TAC]]);;

let NS_PF_RANKUPD_ON_CREG = prove
 (`!(c:ns69ctx) g (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_pfru_on (ns69_h c) (ns69g_n0 g) p ==> p IN ns_creg c g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_on] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns69g_n0 g`; `ns_pfru_mzt (fstcart (p:real^(3,2)finite_sum))`]
    NS_PF_RANKUPD_REG_PHYS) THEN
  ASM_REWRITE_TAC[ns_pfru_q; ns_pfru_mzt; VECTOR_2; ns_creg; IN_ELIM_THM] THEN SIMP_TAC[]);;

let NS_PF_RANKUPD_INCR_OFF_CREG = prove
 (`!(c:ns69ctx) g eta m Dp (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ~(p IN ns_creg c g)
     ==> ns_pfru_dv c (ns69g_n0 g) eta m Dp p = vec 0 /\
         ns_pfru_gd c (ns69g_n0 g) eta m Dp p = vec 0 /\
         ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~ns_pfru_on (ns69_h c) (ns69g_n0 g) (p:real^(3,2)finite_sum)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_RANKUPD_ON_CREG]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pfru_dv; ns_pfru_gd; ns_pfru_dpsi]);;

(* The primitives below and beyond the patch.                                *)
let NS_PF_RANKUPD_PSI_SUPPORT = prove
 (`!(c:ns69ctx) eta m j u.
     ns69_fixed c /\ ns_pfru_frc c eta m /\ ~(u IN real_interval[sqrt(&2 * ns69_m1 c),sqrt(&2 * ns69_m2 c)])
     ==> u * eta j u = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `u <= &0` THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `j:num`; `u:real`]
      NS_PF_RANKUPD_FRC_ETA_NONPOS) THEN ASM_SIMP_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(eta:num->real->real) j u = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_pfru_frc c eta m` THEN REWRITE_TAC[ns_pfru_frc] THEN
  DISCH_THEN(MP_TAC o SPEC `u:real` o CONJUNCT2 o SPEC `j:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(u IN real_interval[sqrt(&2 * ns69_m1 c),sqrt(&2 * ns69_m2 c)])` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_E_LOW_HIGH = prove
 (`!(c:ns69ctx) eta m j x.
     ns69_fixed c /\ ns_pfru_frc c eta m
     ==> (x <= sqrt(&2 * ns69_m1 c) ==> ns_pfru_E eta j x = &0) /\
         (sqrt(&2 * ns69_m2 c) <= x
          ==> ns_pfru_E eta j x = real_integral {s | &0 <= s} (\u. u * eta j u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  ABBREV_TAC `lo = sqrt(&2 * ns69_m1 c)` THEN ABBREV_TAC `hi = sqrt(&2 * ns69_m2 c)` THEN
  SUBGOAL_THEN `&0 < lo /\ lo < hi` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. ~(u IN real_interval[lo,hi]) ==> u * (eta:num->real->real) j u = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_PSI_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `m:num->num->real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o (eta:num->real->real) j o drop)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfru_frc c eta m` THEN SIMP_TAC[ns_pfru_frc]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_ETA_CONT) THEN
  SUBGOAL_THEN `((\u. u * (eta:num->real->real) j u) has_real_integral
                 real_integral (real_interval[lo,hi]) (\u. u * eta j u)) (real_interval[lo,hi])`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[ns_pfru_E] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `real_integral (real_interval[&0,x]) (\u:real. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
    MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{lo:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN REWRITE_TAC[ns_pfru_E] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[lo,hi]) (\u. u * (eta:num->real->real) j u)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_ON_SUPERSET THEN EXISTS_TAC `real_interval[lo,hi]` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]; REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]]]);;

print_string "NS_PF_RANKUPD_F21A_LOADED\n";;

let NS_PF_RANKUPD_E_STRETCH_HALF = prove
 (`!(c:ns69ctx) eta m j sg.
     ns69_fixed c /\ ns_pfru_frc c eta m /\ &0 < sg
     ==> real_integral {s | &0 <= s} (\s. s * eta j (s / sg)) =
         sg pow 2 * real_integral {s | &0 <= s} (\u. u * eta j u) /\
         (\s. s * eta j (s / sg)) real_integrable_on {s | &0 <= s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  ABBREV_TAC `lo = sqrt(&2 * ns69_m1 c)` THEN ABBREV_TAC `hi = sqrt(&2 * ns69_m2 c)` THEN
  SUBGOAL_THEN `&0 < lo /\ lo < hi` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. ~(u IN real_interval[lo,hi]) ==> u * (eta:num->real->real) j u = &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_PSI_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `m:num->num->real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o (eta:num->real->real) j o drop)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfru_frc c eta m` THEN SIMP_TAC[ns_pfru_frc]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_ETA_CONT) THEN
  SUBGOAL_THEN `(\s. s * (eta:num->real->real) j (s / sg)) real_continuous_on (:real)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
    SUBGOAL_THEN `(\s. (eta:num->real->real) j (s / sg)) = (\u. eta j u) o (\s. inv sg * s)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; real_div; REAL_MUL_SYM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\u. u * (eta:num->real->real) j u`; `\s. s * (eta:num->real->real) j (s / sg)`;
                   `sg:real`; `sg:real`; `lo:real`; `hi:real`; `&0`] NS_PF_RANKUPD_STRETCH_LINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LE_REFL] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
        ASM_REWRITE_TAC[SUBSET_UNIV];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `(sg * s) / sg = s` SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < sg` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
        REAL_ARITH_TAC];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[REAL_POW_2; REAL_MUL_ASSOC]];
    MP_TAC(ISPECL [`\s. s * (eta:num->real->real) j (s / sg)`; `sg * lo:real`; `sg * hi:real`; `&0`]
      NS_PF_RANKUPD_LINE_INT) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s / sg) * (eta:num->real->real) j (s / sg) = &0` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ENTIRE] THEN STRIP_TAC THENL
       [UNDISCH_TAC `s / sg = &0` THEN ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_LT_IMP_NZ] THEN
        ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[REAL_MUL_RZERO]]]]);;

(* Row 2 of (8.25) in physical coefficients: sum_j U_j M_j = 0 (j = 3, 4).   *)
let NS_PF_RANKUPD_ROW2_PHYS = prove
 (`!(c:ns69ctx) eta m n0 (Dp:real^2->real^3) (w:real^2).
     ns69_fixed c /\ ns_pfru_frc c eta m /\ w IN ns_pfru_reg (ns69_h c) n0
     ==> ns_pfru_pcoef c m Dp 3 w * real_integral {s | &0 <= s} (\u. u * eta 3 u) +
         ns_pfru_pcoef c m Dp 4 w * real_integral {s | &0 <= s} (\u. u * eta 4 u) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `(w:real^2) IN ns_pfru_reg (ns69_h c) n0` THEN REWRITE_TAC[ns_pfru_reg; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `y = ns_pfru_zt (ns69_h c) n w` THEN
  MP_TAC(SPECL [`ns69_h c`; `y:real^2`] NS_PF_RADIAL_ZTDOM_POINT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = pastecart (vector[&1; (y:real^2)$1; y$2]:real^3) (vec 0:real^2)` THEN
  SUBGOAL_THEN `fstcart (p:real^(3,2)finite_sum) = vector[&1; (y:real^2)$1; y$2]` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `sg = sqrt(ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum)))` THEN
  SUBGOAL_THEN `&0 < sg` ASSUME_TAC THENL [EXPAND_TAC "sg" THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `n0:num`; `Dp:real^2->real^3`;
                `n:num`; `y:real^2`; `vec 0:real^2`] NS_PF_RANKUPD_VIEW_ROWS) THEN
  ASM_REWRITE_TAC[ns_five_rows] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `real_integral {s | &0 <= s}
      (\s. s * drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp)
                      (pastecart (vector[s; (y:real^2)$1; y$2]) (vec 0)))) =
    real_integral {s | &0 <= s}
      (\s. ns_pfru_bu c m n Dp (fstcart (p:real^(3,2)finite_sum)) 3 * (s * eta 3 (s / sg)) +
           ns_pfru_bu c m n Dp (fstcart p) 4 * (s * eta 4 (s / sg)))` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `s:real` THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `eta:num->real->real`; `m:num->num->real`; `Dp:real^2->real^3`;
                  `n:num`; `p:real^(3,2)finite_sum`; `s:real`] NS_PF_RANKUPD_GD_PROFILE) THEN
    ASM_REWRITE_TAC[VECTOR_3];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ns_pfru_bu c m n Dp (fstcart (p:real^(3,2)finite_sum)) j =
                    ns_bQ n rpow ns_aexp (ns69_h c) * ns_pfru_pcoef c m Dp j w` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pfru_bu; ns_pfru_btgt] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `m:num->num->real`; `Dp:real^2->real^3`; `n:num`;
                  `vector[&1; (y:real^2)$1; y$2]:real^3`; `j:num`] NS_PF_RANKUPD_COEF_SCALE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[VECTOR_3] THEN
      UNDISCH_TAC `&0 < ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))` THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(y:real^2) IN ns_ztdom (ns69_h c)` THEN REWRITE_TAC[ns_ztdom; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[VECTOR_3] THEN
    SUBGOAL_THEN `ns_pfru_mzt (ns_unchart (ns69_h c) n (vector[&1; (y:real^2)$1; y$2])) = w` SUBST1_TAC THENL
     [REWRITE_TAC[NS_PF_RANKUPD_MZT_UNCHART; VECTOR_3] THEN
      MP_TAC(SPECL [`ns69_h c`; `n:num`; `y:real^2`; `w:real^2`] NS_PF_RANKUPD_ZT_ZPHYS) THEN
      ASM_REWRITE_TAC[ns_pfru_zphys] THEN SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun j -> MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; j; `sg:real`]
                        NS_PF_RANKUPD_E_STRETCH_HALF)) [`3`; `4`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_LMUL; REAL_INTEGRABLE_LMUL] THEN
  SUBGOAL_THEN `&0 < ns_bQ n rpow ns_aexp (ns69_h c) * sg pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[NS_PF_RANKUPD_BQ_RPOW_POS; REAL_POW_LT]; ALL_TAC] THEN
  ABBREV_TAC `k = ns_bQ n rpow ns_aexp (ns69_h c)` THEN
  ABBREV_TAC `M3 = real_integral {s | &0 <= s} (\u. u * (eta:num->real->real) 3 u)` THEN
  ABBREV_TAC `M4 = real_integral {s | &0 <= s} (\u. u * (eta:num->real->real) 4 u)` THEN
  ABBREV_TAC `P3 = ns_pfru_pcoef c m Dp 3 w` THEN ABBREV_TAC `P4 = ns_pfru_pcoef c m Dp 4 w` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(k * sg pow 2) * (P3 * M3 + P4 * M4) = &0` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `~(k * sg pow 2 = &0)` MP_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONV_TAC REAL_RING);;

print_string "NS_PF_RANKUPD_F21B_LOADED\n";;

let NS_PF_RANKUPD_SQRT_COMPARE = prove
 (`!u a. &0 < u /\ &0 <= a ==> (u < sqrt a <=> u pow 2 < a) /\ (sqrt a < u <=> a < u pow 2) /\
                               (u <= sqrt a <=> u pow 2 <= a) /\ (sqrt a <= u <=> a <= u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `u = sqrt(u pow 2)` (fun th -> GEN_REWRITE_TAC (BINOP_CONV o ONCE_DEPTH_CONV) [th] THEN
                                              GEN_REWRITE_TAC (RAND_CONV o BINOP_CONV o ONCE_DEPTH_CONV) [th] THEN
                                              GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o BINOP_CONV o ONCE_DEPTH_CONV) [th] THEN
                                              GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV o BINOP_CONV o ONCE_DEPTH_CONV) [th]) THENL
   [ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_MONO_LT_EQ; SQRT_MONO_LE_EQ; REAL_LE_POW_2; SQRT_POW_2] THEN
  ASM_SIMP_TAC[REAL_LE_POW_2; SQRT_POW_2]);;

let NS_PF_RANKUPD_INCR_OFF_SHELL = prove
 (`!(c:ns69ctx) g eta m Dp (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_pfru_frc c eta m /\
     ~(&0 < (fstcart p)$1 /\ (fstcart p)$3 < &1 /\
       ns69_Xa c < (fstcart p)$1 pow 2 / (&2 * ns_q (ns69_h c) ((fstcart p)$2) (&1 - (fstcart p)$3)) /\
       (fstcart p)$1 pow 2 / (&2 * ns_q (ns69_h c) ((fstcart p)$2) (&1 - (fstcart p)$3)) < ns69_Xb c)
     ==> ns_pfru_dv c (ns69g_n0 g) eta m Dp p = vec 0 /\
         ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  ASM_CASES_TAC `ns_pfru_on (ns69_h c) (ns69g_n0 g) (p:real^(3,2)finite_sum)` THENL
   [ALL_TAC; ASM_REWRITE_TAC[ns_pfru_dv; ns_pfru_dpsi]] THEN
  UNDISCH_TAC `ns_pfru_on (ns69_h c) (ns69g_n0 g) (p:real^(3,2)finite_sum)` THEN
  REWRITE_TAC[ns_pfru_on] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns69g_n0 g`; `ns_pfru_mzt (fstcart (p:real^(3,2)finite_sum))`]
    NS_PF_RANKUPD_REG_PHYS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `q = ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart (p:real^(3,2)finite_sum)))` THEN
  ABBREV_TAC `r = (fstcart (p:real^(3,2)finite_sum))$1` THEN
  SUBGOAL_THEN `ns_q (ns69_h c) ((fstcart (p:real^(3,2)finite_sum))$2) (&1 - (fstcart p)$3) = q /\
                (fstcart p)$3 < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN UNDISCH_TAC `(ns_pfru_mzt (fstcart (p:real^(3,2)finite_sum)))$2 < &1` THEN
    REWRITE_TAC[ns_pfru_q; ns_pfru_mzt; VECTOR_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns69_Xa c < r pow 2 / (&2 * q) /\ r pow 2 / (&2 * q) < ns69_Xb c)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
                                            can (find_term ((=) `ns69_Xb c`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `u = r / sqrt q` THEN
  SUBGOAL_THEN `&0 < sqrt q /\ &0 < u /\ r pow 2 / (&2 * q) = u pow 2 / &2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT] THEN EXPAND_TAC "u" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_DIV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `u pow 2 < &2 * ns69_m1 c \/ &2 * ns69_m2 c < u pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `~(ns69_Xa c < r pow 2 / (&2 * q) /\ r pow 2 / (&2 * q) < ns69_Xb c)` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ~((eta:num->real->real) j u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfru_frc c eta m` THEN REWRITE_TAC[ns_pfru_frc] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. (eta:num->real->real) j u = &0` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`u:real`; `&2 * ns69_m1 c`] NS_PF_RANKUPD_SQRT_COMPARE) THEN
    MP_TAC(SPECL [`u:real`; `&2 * ns69_m2 c`] NS_PF_RANKUPD_SQRT_COMPARE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ns_pfru_dv; ns_pfru_on] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; LIFT_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pfru_dpsi; ns_pfru_on] THEN
  REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `3`; `u:real`] NS_PF_RANKUPD_E_LOW_HIGH) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `4`; `u:real`] NS_PF_RANKUPD_E_LOW_HIGH) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`u:real`; `&2 * ns69_m1 c`] NS_PF_RANKUPD_SQRT_COMPARE) THEN
  MP_TAC(SPECL [`u:real`; `&2 * ns69_m2 c`] NS_PF_RANKUPD_SQRT_COMPARE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT DISCH_TAC THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `ns69g_n0 g`; `Dp:real^2->real^3`;
                  `ns_pfru_mzt (fstcart (p:real^(3,2)finite_sum))`] NS_PF_RANKUPD_ROW2_PHYS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_RING `x = &0 ==> a * x = &0`) THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_RANKUPD_F21C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f22: the new defects of the updated state, (8.27), and their     *)
(* S class.  Band-function bookkeeping for the increment pieces, the S class *)
(* of linear combinations, and the state-level identity.                    *)
(* ========================================================================= *)

let NS_PF_RANKUPD_BF_LIFT_ADD = prove
 (`!(c:ns69ctx) (f:real^(3,2)finite_sum->real) g.
     ns69_fixed c /\ ns_pfru_bf c (\p. lift(f p)) /\ ns_pfru_bf c (\p. lift(g p))
     ==> ns_pfru_bf c (\p. lift(f p + g p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `\p:real^(3,2)finite_sum. lift((f:real^(3,2)finite_sum->real) p)`;
                 `\p:real^(3,2)finite_sum. lift((g:real^(3,2)finite_sum->real) p)`] NS_PF_RANKUPD_BF_ADD) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_RANKUPD_BF_LIFT_MULBF = prove
 (`!(c:ns69ctx) (a:real^(3,2)finite_sum->real) m.
     ns69_fixed c /\ ns_pfru_bf c (\p. lift(a p)) /\ ns_pfru_bf c (\p. lift(m p))
     ==> ns_pfru_bf c (\p. lift(a p * m p))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_BF_MUL_REAL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_BF_LIFTED THEN ASM_REWRITE_TAC[]);;

(* The multiplier 2 V / R.                                                    *)
let NS_PF_RANKUPD_VR_MULT = prove
 (`!(c:ns69ctx) n.
     ns69_fixed c
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(&2 * ns_bchart c n (fstcart p)$2 / (fstcart p)$1)) /\
         (!p k. p IN ns_ldom (ns69_h c) /\ ns_zvec k
                ==> lift(&2 * ns_bchart c n (fstcart (ns_tshift k p))$2 / (fstcart (ns_tshift k p))$1) =
                    lift(&2 * ns_bchart c n (fstcart p)$2 / (fstcart p)$1))`,
  REPEAT STRIP_TAC THENL [ALL_TAC; REWRITE_TAC[ns_tshift; FSTCART_PASTECART]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `2`] NS_PF_RANKUPD_BCHART_COMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST] THEN
  MATCH_MP_TAC NS_PF_SB_SM_DIV THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SMOOTH_FST_COMP] THEN
  REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RANKUPD_INCR_PIECES_BF = prove
 (`!(c:ns69ctx) n (m2:real^(3,2)finite_sum->real) m3 dv dg.
     ns69_fixed c /\ ns_pfru_bf c (\p. lift(m2 p)) /\ ns_pfru_bf c (\p. lift(m3 p)) /\
     ns_pfru_bf c (\p. lift(dv p)) /\ ns_pfru_bf c (\p. lift(dg p))
     ==> ns_pfru_bf c (\p. lift(ns_bchart c n (fstcart p)$3 * dv p + ns_bchart c n (fstcart p)$2 * dg p)) /\
         ns_pfru_bf c (\p. lift(m3 p * dv p + dg p * m2 p + dg p * dv p)) /\
         ns_pfru_bf c (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * dg p)) /\
         ns_pfru_bf c (\p. lift(&2 * m3 p * dg p + dg p pow 2)) /\
         ns_pfru_bf c (\p. lift(&2 * ns_bchart c n (fstcart p)$2 / (fstcart p)$1 * dv p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `3`] NS_PF_RANKUPD_BCHART_COMP) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `2`] NS_PF_RANKUPD_BCHART_COMP) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`] NS_PF_RANKUPD_VR_MULT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(&2 * ns_bchart c n (fstcart p)$3))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(&2 * (m3:real^(3,2)finite_sum->real) p)) /\
                (!p k. p IN ns_ldom (ns69_h c) /\ ns_zvec k ==> lift(&2 * m3 (ns_tshift k p)) = lift(&2 * m3 p))`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `m3:real^(3,2)finite_sum->real`] NS_PF_RANKUPD_BF_LIFTED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:real^(3,2)finite_sum`; `k:real^2`] o
        check (fun th -> can (find_term ((=) `m3:real^(3,2)finite_sum->real`)) (concl th) &&
                         is_forall (concl th))) THEN
      ASM_REWRITE_TAC[LIFT_EQ] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_BF_LIFT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_BF_MUL_REAL THEN ASM_REWRITE_TAC[];
    REPEAT(MATCH_MP_TAC NS_PF_RANKUPD_BF_LIFT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
    MATCH_MP_TAC NS_PF_RANKUPD_BF_LIFT_MULBF THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_PF_RANKUPD_BF_MUL_REAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART];
    REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC NS_PF_RANKUPD_BF_LIFT_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_PF_RANKUPD_BF_MUL_REAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RANKUPD_BF_LIFT_MULBF THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_PF_RANKUPD_BF_MUL_REAL THEN ASM_REWRITE_TAC[]]);;

(* S classes of linear combinations of scalar families.                     *)
let NS_PF_RANKUPD_SCLS_LIN2 = prove
 (`!hh n0 beta (A:num->real^2->real) B k.
     &0 < hh /\ hh < &1 / &2 /\ 1 <= n0 /\
     ns_scls hh n0 beta (\n y. lift(A n y)) /\ ns_scls hh n0 beta (\n y. lift(B n y))
     ==> ns_scls hh n0 beta (\n y. lift(A n y - k * B n y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_SUB THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTDOM] THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTDOM; NS_PF_SB_SM_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\n y. lift((A:num->real^2->real) n y - k * B n y)) =
                (\n y. (\n y. lift(A n y)) n y + (\n:num. --k) n % (\n y. lift(B n y)) n y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_SUB; LIFT_CMUL] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `U = \n:num. if n0 <= n then ns_ztdom hh else {}` THEN
  SUBGOAL_THEN `!j. open ((U:num->real^2->bool) j) /\ (if n0 <= j then ns_ztdom hh else {}) SUBSET U j`
    ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "U" THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTDOM; OPEN_EMPTY; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on ((U:num->real^2->bool) j) (\y. lift((A:num->real^2->real) j y)) /\
                    smooth_map_on (U j) (\y. lift((B:num->real^2->real) j y))` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "U" THEN COND_CASES_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_SMOOTH_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!j x. x IN (if n0 <= j then ns_ztdom hh else {}) ==> &1 <= ns_bS j * (\(n:num) (y:real^2). &1) j x /\
                                                                   &0 <= (\(n:num) (y:real^2). &1) j x) /\
                (!j. &0 < ns_beps hh j)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; REAL_MUL_RID; REAL_POS] THEN
      DISCH_TAC THEN REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_ztdom hh else {}`; `U:num->real^2->bool`;
                 `ns_beps hh`; `ns_bS`; `\(n:num) (y:real^2). &1`; `\(n:num) (y:real^2). &1`; `beta:real`; `&0`;
                 `\n:num. --k`; `abs k`; `\n y. lift((B:num->real^2->real) n y)`] NS_PF_CLASSES_WB_CMUL) THEN
  ASM_SIMP_TAC[RPOW_0; REAL_MUL_RID; REAL_ABS_NEG; REAL_LE_REFL; REAL_ADD_RID; ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_ztdom hh else {}`; `U:num->real^2->bool`;
                 `ns_beps hh`; `ns_bS`; `\(n:num) (y:real^2). &1`; `\(n:num) (y:real^2). &1`; `beta:real`;
                 `\n y. lift((A:num->real^2->real) n y)`;
                 `\n y. (\n:num. --k) n % (\n y. lift((B:num->real^2->real) n y)) n y`] NS_PF_CLASSES_WB_ADD) THEN
  ASM_SIMP_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[ETA_AX]);;

print_string "NS_PF_RANKUPD_F22A_LOADED\n";;

(* The new mean correction in components (MEANC_CHANGE and (8.14)).          *)
let NS_PF_RANKUPD_MEANC_NEW = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm eta m (Dp:real^2->real^3) n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                   (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) pm /\
     ns_pfru_frc c eta m /\ smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) Dp /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_meanc c g us Hs wpot (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                     (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) n p$1 =
         ns_st_meanc c g us Hs wpot Psi vth n p$1 -
         drop(ns_cop_z (ns69_h c) n
                (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) p) /\
         ns_st_meanc c g us Hs wpot (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                     (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) n p$2 =
         ns_st_meanc c g us Hs wpot Psi vth n p$2 +
         drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp) p) /\
         ns_st_meanc c g us Hs wpot (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                     (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) n p$3 =
         ns_st_meanc c g us Hs wpot Psi vth n p$3 +
         drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pfru_dpsi c (ns69g_n0 g) eta m (Dp:real^2->real^3)`;
                 `ns_pfru_dv c (ns69g_n0 g) eta m (Dp:real^2->real^3)`;
                 `n:num`; `p:real^(3,2)finite_sum`] NS_PF_STATE_MEANC_CHANGE) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_3] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `eta:num->real->real`; `m:num->num->real`; `Dp:real^2->real^3`;
                `n:num`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_DPSI_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

print_string "NS_PF_RANKUPD_F22B_LOADED\n";;

(* The new defects of the updated state, (8.27).                             *)
let NS_PF_RANKUPD_NEW_DEFECTS = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm eta m n (y:real^2).
     ns_pfru_comp c g us Hs wpot wpr Psi vth pm /\ ns_pfru_frc c eta m /\
     smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) (ns_pfru_dphys c g us Hs wpot wpr Psi vth) /\
     ns_st_regular c g us Hs wpot wpr
       (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
       (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q) pm /\
     (?mu. ns_mcls c (ns69g_n0 g) mu
             (ns_st_gr c g us Hs wpot wpr
                (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
                (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q))) /\
     ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
     ==> let Dp = ns_pfru_dphys c g us Hs wpot wpr Psi vth in
         let Psi' = \q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q
         and vth' = \q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q
         and vdv = ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp)
         and vgd = ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)
         and mc = ns_st_meanc c g us Hs wpot Psi vth n in
         let Rg = \p. ns_st_gr c g us Hs wpot wpr Psi' vth' n p - ns_st_gr c g us Hs wpot wpr Psi vth n p -
                      (&2 * (ns_bchart c n (fstcart p))$2 / (fstcart p)$1) % vdv p in
         ns_st_defects c g us Hs wpot wpr Psi' vth' n y =
         vector[ns_rmom 0 Rg y;
                ns_rmom 2 (\p. lift(mc p$3 * drop(vdv p) + drop(vgd p) * mc p$2 + drop(vgd p) * drop(vdv p))) y;
                ns_rmom 1 (\p. lift(&2 * mc p$3 * drop(vgd p) + drop(vgd p) pow 2)) y -
                &1 / &2 * ns_rmom 2 Rg y]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  UNDISCH_TAC `ns_pfru_comp c g us Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns_pfru_comp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `a2:real`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `a3:real`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b2:real`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b3:real`)
   (X_CHOOSE_TAC `mu0:real`))))))) THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `Dp = ns_pfru_dphys c g us Hs wpot wpr Psi vth` THEN
  ABBREV_TAC `n0 = ns69g_n0 g` THEN
  ABBREV_TAC `vdv = ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp)` THEN
  ABBREV_TAC `vgd = ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp)` THEN
  ABBREV_TAC `mc = ns_st_meanc c g us Hs wpot Psi vth n` THEN
  ABBREV_TAC `gr0 = ns_st_gr c g us Hs wpot wpr Psi vth n` THEN
  ABBREV_TAC `gr1 = ns_st_gr c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c n0 eta m Dp q)
                                              (\q. vth q + ns_pfru_dv c n0 eta m Dp q) n` THEN
  (* band functions *)
  SUBGOAL_THEN `ns_pfru_bf c (gr0:real^(3,2)finite_sum->real^1) /\ ns_pfru_bf c (gr1:real^(3,2)finite_sum->real^1) /\
                ns_pfru_bf c (\p. lift((mc:real^(3,2)finite_sum->real^3) p$2)) /\
                ns_pfru_bf c (\p. lift((mc:real^(3,2)finite_sum->real^3) p$3)) /\
                ns_pfru_bf c (ns_st_cov c g us Hs wpot Psi vth n 3 2) /\
                ns_pfru_bf c (ns_st_cov c g us Hs wpot Psi vth n 3 3) /\
                ns_pfru_bf c (\p. lift(drop((vdv:real^(3,2)finite_sum->real^1) p))) /\
                ns_pfru_bf c (\p. lift(drop((vgd:real^(3,2)finite_sum->real^1) p)))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MAP_EVERY EXPAND_TAC ["gr0"; "gr1"; "mc"; "vdv"; "vgd"] THEN
    MAP_EVERY (fun (a,f) -> MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `n0:num`; a; f; `n:num`] NS_PF_RANKUPD_MCLS_BF)))
      [`mu0:real`, `ns_st_gr c g us Hs wpot wpr Psi vth`;
       `mu:real`, `ns_st_gr c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c n0 eta m Dp q)
                                          (\q. vth q + ns_pfru_dv c n0 eta m Dp q)`;
       `a2:real`, `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)`;
       `a3:real`, `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)`;
       `b2:real`, `\n. ns_st_cov c g us Hs wpot Psi vth n 3 2`;
       `b3:real`, `\n. ns_st_cov c g us Hs wpot Psi vth n 3 3`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `eta:num->real->real`; `m:num->num->real`;
                  `Dp:real^2->real^3`; `n:num`] NS_PF_RANKUPD_BF_INCR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the old defects are the band targets *)
  SUBGOAL_THEN `ns_pfru_btgt c n Dp (vector[&0; (y:real^2)$1; y$2]) =
                ns_st_defects c g us Hs wpot wpr Psi vth n y` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `n:num`; `y:real^2`] NS_PF_RANKUPD_DEFECT_COMPAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_PF_RANKUPD_BTGT_ZT; VECTOR_3; ns_pfru_zphys];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_st_defects c g us Hs wpot wpr Psi vth n y =
    vector[ns_rmom 0 gr0 y;
           ns_rmom 2 (\p. lift(ns_bchart c n (fstcart p)$3 * (mc:real^(3,2)finite_sum->real^3) p$2 +
                               ns_bchart c n (fstcart p)$2 * mc p$3 + mc p$3 * mc p$2 +
                               drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))) y;
           ns_rmom 1 (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * mc p$3 + mc p$3 pow 2 +
                               drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))) y -
           &1 / &2 * ns_rmom 2 gr0 y]` (LABEL_TAC "old") THENL
   [REWRITE_TAC[ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* rows 3-5 *)
  MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `n0:num`; `Dp:real^2->real^3`;
                `n:num`; `y:real^2`; `vec 0:real^2`] NS_PF_RANKUPD_VIEW_ROWS) THEN
  ASM_REWRITE_TAC[ns_five_rows] THEN STRIP_TAC THEN
  (* Y-independence of the increment views *)
  SUBGOAL_THEN `!x H H'. (vdv:real^(3,2)finite_sum->real^1) (pastecart x H) = vdv (pastecart x H') /\
                         (vgd:real^(3,2)finite_sum->real^1) (pastecart x H) = vgd (pastecart x H')`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MAP_EVERY EXPAND_TAC ["vdv"; "vgd"] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_VIEW_YINDEP THEN REWRITE_TAC[NS_PF_RANKUPD_INCR_TSHIFT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `\p. (mc:real^(3,2)finite_sum->real^3) p$2`;
                `\p. (mc:real^(3,2)finite_sum->real^3) p$3`;
                `\p. drop((vdv:real^(3,2)finite_sum->real^1) p)`;
                `\p. drop((vgd:real^(3,2)finite_sum->real^1) p)`] NS_PF_RANKUPD_INCR_PIECES_BF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the new mean correction and covariances on ldom *)
  SUBGOAL_THEN
   `!p. p IN ns_ldom (ns69_h c)
        ==> ns_st_meanc c g us Hs wpot (\q. Psi q + ns_pfru_dpsi c n0 eta m Dp q)
                        (\q. vth q + ns_pfru_dv c n0 eta m Dp q) n p$2 =
            (mc:real^(3,2)finite_sum->real^3) p$2 + drop((vdv:real^(3,2)finite_sum->real^1) p) /\
            ns_st_meanc c g us Hs wpot (\q. Psi q + ns_pfru_dpsi c n0 eta m Dp q)
                        (\q. vth q + ns_pfru_dv c n0 eta m Dp q) n p$3 =
            mc p$3 + drop((vgd:real^(3,2)finite_sum->real^1) p) /\
            ns_st_cov c g us Hs wpot (\q. Psi q + ns_pfru_dpsi c n0 eta m Dp q)
                      (\q. vth q + ns_pfru_dv c n0 eta m Dp q) n 3 2 p =
            ns_st_cov c g us Hs wpot Psi vth n 3 2 p /\
            ns_st_cov c g us Hs wpot (\q. Psi q + ns_pfru_dpsi c n0 eta m Dp q)
                      (\q. vth q + ns_pfru_dv c n0 eta m Dp q) n 3 3 p =
            ns_st_cov c g us Hs wpot Psi vth n 3 3 p` (LABEL_TAC "chg") THENL
   [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `eta:num->real->real`; `m:num->num->real`;
                  `Dp:real^2->real^3`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_MEANC_NEW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                    `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                    `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                    `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                    `pm:real^(3,2)finite_sum->real^1`; `ns_pfru_dpsi c n0 eta m (Dp:real^2->real^3)`;
                    `ns_pfru_dv c n0 eta m (Dp:real^2->real^3)`; `n:num`; `p:real^(3,2)finite_sum`;
                    `3`; `2`] NS_PF_STATE_COV_INVARIANT);
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                    `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                    `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                    `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                    `pm:real^(3,2)finite_sum->real^1`; `ns_pfru_dpsi c n0 eta m (Dp:real^2->real^3)`;
                    `ns_pfru_dv c n0 eta m (Dp:real^2->real^3)`; `n:num`; `p:real^(3,2)finite_sum`;
                    `3`; `3`] NS_PF_STATE_COV_INVARIANT)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REMOVE_THEN "old" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VECTOR_3]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_NEWDEF_P THEN
    EXISTS_TAC `c:ns69ctx` THEN EXISTS_TAC `ns_rmom 0 gr0 y` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(\p. (&2 * ns_bchart c n (fstcart p)$2 / (fstcart p)$1) %
                         (vdv:real^(3,2)finite_sum->real^1) p) =
                    (\p. lift(&2 * ns_bchart c n (fstcart p)$2 / (fstcart p)$1 * drop(vdv p)))`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
          REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC;
          ASM_REWRITE_TAC[]];
      ASM_MESON_TAC[]];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ns_rmom 2 (\p. lift(ns_bchart c n (fstcart p)$3 *
                                    ((mc:real^(3,2)finite_sum->real^3) p$2 + drop((vdv:real^(3,2)finite_sum->real^1) p)) +
                                    ns_bchart c n (fstcart p)$2 * (mc p$3 + drop((vgd:real^(3,2)finite_sum->real^1) p)) +
                                    (mc p$3 + drop(vgd p)) * (mc p$2 + drop(vdv p)) +
                                    drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))) y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "chg" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)`)]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `\x:real^3. (ns_bchart c n x)$2`; `\x:real^3. (ns_bchart c n x)$3`;
                   `\p. (mc:real^(3,2)finite_sum->real^3) p$2`; `\p. (mc:real^(3,2)finite_sum->real^3) p$3`;
                   `\p. drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p)`;
                   `\p. drop((vdv:real^(3,2)finite_sum->real^1) p)`;
                   `\p. drop((vgd:real^(3,2)finite_sum->real^1) p)`;
                   `ns_rmom 2 (\p. lift(ns_bchart c n (fstcart p)$3 * (mc:real^(3,2)finite_sum->real^3) p$2 +
                                        ns_bchart c n (fstcart p)$2 * mc p$3 + mc p$3 * mc p$2 +
                                        drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))) y`;
                   `y:real^2`] NS_PF_RANKUPD_NEWDEF_J) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC NS_PF_RANKUPD_ITH_BF THEN ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC) THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ns_rmom 1 (\p. lift(&2 * ns_bchart c n (fstcart p)$3 *
                                    ((mc:real^(3,2)finite_sum->real^3) p$3 + drop((vgd:real^(3,2)finite_sum->real^1) p)) +
                                    (mc p$3 + drop(vgd p)) pow 2 +
                                    drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))) y -
                &1 / &2 * ns_rmom 2 gr1 y` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "chg" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)`)]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `\x:real^3. (ns_bchart c n x)$2`; `\x:real^3. (ns_bchart c n x)$3`;
                   `\p. (mc:real^(3,2)finite_sum->real^3) p$3`;
                   `\p. drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p)`;
                   `\p. drop((vdv:real^(3,2)finite_sum->real^1) p)`;
                   `\p. drop((vgd:real^(3,2)finite_sum->real^1) p)`;
                   `gr0:real^(3,2)finite_sum->real^1`; `gr1:real^(3,2)finite_sum->real^1`;
                   `ns_rmom 1 (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * (mc:real^(3,2)finite_sum->real^3) p$3 +
                                        mc p$3 pow 2 + drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))) y -
                    &1 / &2 * ns_rmom 2 gr0 y`;
                   `y:real^2`] NS_PF_RANKUPD_NEWDEF_Z) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC NS_PF_RANKUPD_IZ_BF THEN ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f23: the class gains of Lemma 8.8: the new defects in            *)
(* S_(alpha+0.9-2k) (from (8.27), R_g in M_(alpha+0.9-2k) and the quadratic *)
(* increment terms in M_(alpha+0.9)), the mean-correction changes, the mean *)
(* residual changes and the moments of the new mean correction.             *)
(* ========================================================================= *)

(* Products of mean-class families of real scalars.                          *)
let NS_PF_RANKUPD_MCLS_PROD = prove
 (`!(c:ns69ctx) n0 a b (f:num->real^(3,2)finite_sum->real) g.
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a (\n p. lift(f n p)) /\ ns_mcls c n0 b (\n p. lift(g n p))
     ==> ns_mcls c n0 (a + b) (\n p. lift(f n p * g n p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `b:real`; `\n p. lift((f:num->real^(3,2)finite_sum->real) n p)`;
                 `\n p. lift((g:num->real^(3,2)finite_sum->real) n p)`] NS_PF_CLASSES_MCLS_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL]);;

let NS_PF_RANKUPD_MCLS_DROPS = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^1).
     ns_mcls c n0 a f ==> ns_mcls c n0 a (\n p. lift(drop(f n p)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_PF_RANKUPD_MCLS_WEAKEN = prove
 (`!(c:ns69ctx) n0 a b (f:num->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a f /\ b <= a ==> ns_mcls c n0 b f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN
  EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[]);;

let NS_PF_RANKUPD_KAP_POS = prove
 (`&0 <= ns_kap /\ ns_kap < &1 / &100`,
  REWRITE_TAC[ns_kap] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

(* The quadratic increment families of (8.27).                               *)
let NS_PF_RANKUPD_QUAD_MCLS = prove
 (`!(c:ns69ctx) n0 alpha (m2:num->real^(3,2)finite_sum->real) m3 dv dg.
     ns69_fixed c /\ 1 <= n0 /\ &9 / &10 <= alpha /\
     ns_mcls c n0 (&9 / &10) (\n p. lift(m2 n p)) /\ ns_mcls c n0 (&9 / &10) (\n p. lift(m3 n p)) /\
     ns_mcls c n0 alpha (\n p. lift(dv n p)) /\ ns_mcls c n0 alpha (\n p. lift(dg n p))
     ==> ns_mcls c n0 (alpha + &9 / &10 - &2 * ns_kap)
           (\n p. lift(m3 n p * dv n p + dg n p * m2 n p + dg n p * dv n p)) /\
         ns_mcls c n0 (alpha + &9 / &10 - &2 * ns_kap)
           (\n p. lift(&2 * m3 n p * dg n p + dg n p pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC NS_PF_RANKUPD_KAP_POS THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a (f:num->real^(3,2)finite_sum->real) g.
      ns_mcls c n0 a (\n p. lift(f n p * g n p)) /\ alpha + &9 / &10 - &2 * ns_kap <= a
      ==> ns_mcls c n0 (alpha + &9 / &10 - &2 * ns_kap) (\n p. lift(f n p * g n p))`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_MCLS_WEAKEN THEN
    EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_mcls c n0 (alpha + &9 / &10 - &2 * ns_kap) (\n p. lift(m3 n p * dv n p)) /\
    ns_mcls c n0 (alpha + &9 / &10 - &2 * ns_kap) (\n p. lift(dg n p * m2 n p)) /\
    ns_mcls c n0 (alpha + &9 / &10 - &2 * ns_kap) (\n p. lift(dg n p * dv n p)) /\
    ns_mcls c n0 (alpha + &9 / &10 - &2 * ns_kap) (\n p. lift(m3 n p * dg n p)) /\
    ns_mcls c n0 (alpha + &9 / &10 - &2 * ns_kap) (\n p. lift(dg n p * dg n p))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [EXISTS_TAC `&9 / &10 + alpha`; EXISTS_TAC `alpha + &9 / &10`; EXISTS_TAC `alpha + alpha`;
      EXISTS_TAC `&9 / &10 + alpha`; EXISTS_TAC `alpha + alpha`] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC NS_PF_RANKUPD_MCLS_PROD THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha + &9 / &10 - &2 * ns_kap`;
                   `\n p. lift((m3:num->real^(3,2)finite_sum->real) n p * dv n p)`;
                   `\n p. lift((dg:num->real^(3,2)finite_sum->real) n p * m2 n p)`;
                   `\n p. lift((dg:num->real^(3,2)finite_sum->real) n p * dv n p)`] NS_PF_RANKUPD_MCLS_ADD3) THEN
    ASM_REWRITE_TAC[GSYM LIFT_ADD];
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha + &9 / &10 - &2 * ns_kap`;
                   `\n p. lift((m3:num->real^(3,2)finite_sum->real) n p * dg n p)`;
                   `\n p. lift((m3:num->real^(3,2)finite_sum->real) n p * dg n p)`;
                   `\n p. lift((dg:num->real^(3,2)finite_sum->real) n p * dg n p)`] NS_PF_RANKUPD_MCLS_ADD3) THEN
    ASM_REWRITE_TAC[GSYM LIFT_ADD] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC]);;

print_string "NS_PF_RANKUPD_F23A_LOADED\n";;

let NS_PF_RANKUPD_L88_DEFECTS = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm alpha eta m.
     ns_pfru_comp c g us Hs wpot wpr Psi vth pm /\ ns_pfru_frc c eta m /\ &9 / &10 <= alpha /\
     smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) (ns_pfru_dphys c g us Hs wpot wpr Psi vth) /\
     ns_st_regular c g us Hs wpot wpr
       (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
       (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q) pm /\
     (?mu. ns_mcls c (ns69g_n0 g) mu
             (ns_st_gr c g us Hs wpot wpr
                (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
                (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q))) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha
       (ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha
       (ns_pfru_gd c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)) /\
     ns_mcls c (ns69g_n0 g) (alpha + &9 / &10 - &2 * ns_kap)
       (\n p. ns_st_gr c g us Hs wpot wpr
                (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
                (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q) n p -
              ns_st_gr c g us Hs wpot wpr Psi vth n p -
              (&2 * (ns_bchart c n (fstcart p))$2 / (fstcart p)$1) %
              ns_view (ns69_h c) n (ns_aexp (ns69_h c))
                (ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)) p)
     ==> ns_scls (ns69_h c) (ns69g_n0 g) (alpha + &9 / &10 - &2 * ns_kap)
           (ns_st_defects c g us Hs wpot wpr
              (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
              (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_setup c g us` ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfru_comp]; ALL_TAC] THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup; NS_PF_LABELS_GEO_BASE_PARTS; ARITH_RULE `4 <= n ==> 1 <= n`]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `Dp = ns_pfru_dphys c g us Hs wpot wpr Psi vth` THEN
  ABBREV_TAC `n0 = ns69g_n0 g` THEN
  ABBREV_TAC `beta = alpha + &9 / &10 - &2 * ns_kap` THEN
  ABBREV_TAC `Rg = \n p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c n0 eta m Dp q)
                                  (\q. vth q + ns_pfru_dv c n0 eta m Dp q) n p -
                         ns_st_gr c g us Hs wpot wpr Psi vth n p -
                         (&2 * (ns_bchart c n (fstcart p))$2 / (fstcart p)$1) %
                         ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp) p` THEN
  ABBREV_TAC `Q2 = \n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3 *
                             drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp) p) +
                             drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp) p) *
                             ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                             drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp) p) *
                             drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp) p))` THEN
  ABBREV_TAC `Q3 = \n p. lift(&2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 *
                             drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp) p) +
                             drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp) p) pow 2)` THEN
  SUBGOAL_THEN `ns_mcls c n0 beta (Q2:num->real^(3,2)finite_sum->real^1) /\
                ns_mcls c n0 beta (Q3:num->real^(3,2)finite_sum->real^1)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q2"; "Q3"; "beta"] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
                   `\n p. ns_st_meanc c g us Hs wpot Psi vth n p$2`;
                   `\n p. ns_st_meanc c g us Hs wpot Psi vth n p$3`;
                   `\n p. drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c n0 eta m Dp) p)`;
                   `\n p. drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c n0 eta m Dp) p)`]
      NS_PF_RANKUPD_QUAD_MCLS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_Mcls]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SCLS_LOCAL THEN
  EXISTS_TAC `\n y. vector[ns_rmom 0 ((Rg:num->real^(3,2)finite_sum->real^1) n) y;
                           ns_rmom 2 ((Q2:num->real^(3,2)finite_sum->real^1) n) y;
                           ns_rmom 1 ((Q3:num->real^(3,2)finite_sum->real^1) n) y - &1 / &2 * ns_rmom 2 (Rg n) y]:real^3` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_SCLS_VEC3 THEN ASM_REWRITE_TAC[VECTOR_3] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `beta:real`; `0`; `Rg:num->real^(3,2)finite_sum->real^1`]
      NS_PF_RADIAL_SCLS_RMOM) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `beta:real`; `2`; `Rg:num->real^(3,2)finite_sum->real^1`]
      NS_PF_RADIAL_SCLS_RMOM) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `beta:real`; `2`; `Q2:num->real^(3,2)finite_sum->real^1`]
      NS_PF_RADIAL_SCLS_RMOM) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `beta:real`; `1`; `Q3:num->real^(3,2)finite_sum->real^1`]
      NS_PF_RADIAL_SCLS_RMOM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RANKUPD_SCLS_LIN2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `eta:num->real->real`; `m:num->num->real`;
                `n:num`; `y:real^2`] NS_PF_RANKUPD_NEW_DEFECTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY EXPAND_TAC ["Rg"; "Q2"; "Q3"] THEN REWRITE_TAC[]);;

print_string "NS_PF_RANKUPD_F23B_LOADED\n";;

(* The mean-correction changes (the conclusions on meanc).                   *)
let NS_PF_RANKUPD_L88_MEANC = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm alpha eta m (Dp:real^2->real^3).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                   (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) pm /\
     ns_pfru_frc c eta m /\ smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) Dp /\
     ns_mcls c (ns69g_n0 g) (alpha + &1)
       (\n p. --(ns_cop_z (ns69_h c) n
                   (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) p)) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha (ns_pfru_dv c (ns69g_n0 g) eta m Dp) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha (ns_pfru_gd c (ns69g_n0 g) eta m Dp)
     ==> ns_mcls c (ns69g_n0 g) (alpha + &1)
           (\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                         (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$1 -
                       ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
         ns_mcls c (ns69g_n0 g) alpha
           (\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                         (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$2 -
                       ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
         ns_mcls c (ns69g_n0 g) alpha
           (\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                         (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$3 -
                       ns_st_meanc c g us Hs wpot Psi vth n p$3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup; NS_PF_LABELS_GEO_BASE_PARTS; ARITH_RULE `4 <= n ==> 1 <= n`]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_Mcls]) THEN
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                     (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$1 -
                   ns_st_meanc c g us Hs wpot Psi vth n p$1) =
              --(ns_cop_z (ns69_h c) n
                   (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) p) /\
              lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                     (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$2 -
                   ns_st_meanc c g us Hs wpot Psi vth n p$2) =
              ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp) p /\
              lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                     (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$3 -
                   ns_st_meanc c g us Hs wpot Psi vth n p$3) =
              ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp) p`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `eta:num->real->real`; `m:num->num->real`;
                  `Dp:real^2->real^3`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_MEANC_NEW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `(a - b) - a = --b /\ (a + b) - a = b`; LIFT_NEG; LIFT_DROP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THENL
   [EXISTS_TAC `\n p. --(ns_cop_z (ns69_h c) n
                   (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) p)`;
    EXISTS_TAC `\n. ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp)`;
    EXISTS_TAC `\n. ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)`] THEN
  ASM_SIMP_TAC[]);;

(* The mean-residual changes.                                                *)
let NS_PF_RANKUPD_L88_MRES = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm pm' alpha eta m (Dp:real^2->real^3).
     ns69_fixed c /\ 4 <= ns69g_n0 g /\ ns_pfru_frc c eta m /\
     smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) Dp /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha (ns_pfru_dv c (ns69g_n0 g) eta m Dp) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha (ns_pfru_gd c (ns69g_n0 g) eta m Dp) /\
     ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
       (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                     (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) pm' n p$2 -
                   ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2) -
              ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp)) p) /\
     ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
       (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                     (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) pm' n p$3 -
                   ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3) -
              ns_cop_t (ns69_h c) n
                (\q. ns_cop_r (ns69_h c) n
                       (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) q +
                     inv((fstcart q)$1) %
                     ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp) q) p)
     ==> ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
           (\n p. lift(ns_st_mres c g us Hs wpot wpr (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                         (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) pm' n p$2 -
                       ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) /\
         ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
           (\n p. lift(ns_st_mres c g us Hs wpot wpr (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                         (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) pm' n p$3 -
                       ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC NS_PF_RANKUPD_KAP_POS THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_Mcls]) THEN
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
      (\n p. ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp)) p) /\
    ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
      (\n p. ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)) p)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_MCLS_WEAKEN THEN EXISTS_TAC `alpha + &1` THEN
    ASM_REWRITE_TAC[] THEN (CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC]) THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`;
                     `\n. ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp)`]
        NS_PF_RANKUPD_COPT_YIND);
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`;
                     `\n. ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)`]
        NS_PF_RANKUPD_COPT_YIND)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_VIEW_YINDEP THEN REWRITE_TAC[NS_PF_RANKUPD_INCR_TSHIFT];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THENL
   [EXISTS_TAC
     `\n p. (lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                  (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) pm' n p$2 -
                ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2) -
            ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp)) p) +
           ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp)) p`;
    EXISTS_TAC
     `\n p. (lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                  (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) pm' n p$3 -
                ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3) -
            ns_cop_t (ns69_h c) n
              (\q. ns_cop_r (ns69_h c) n
                     (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) q +
                   inv((fstcart q)$1) %
                   ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp) q) p) +
           ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)) p`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_ARITH `(a - b) + b:real^N = a`];
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_cop_t (ns69_h c) n
      (\q. ns_cop_r (ns69_h c) n
             (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) q +
           inv((fstcart q)$1) %
           ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp) q) p =
    ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)) p`
    SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`; `n:num`;
                   `\q. ns_cop_r (ns69_h c) n
                          (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp)) q +
                        inv((fstcart q)$1) %
                        ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (ns_pfru_dpsi c (ns69g_n0 g) eta m Dp) q`;
                   `ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)`;
                   `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_COP_LOCAL) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `eta:num->real->real`; `m:num->num->real`; `Dp:real^2->real^3`;
                  `n:num`; `q:real^(3,2)finite_sum`] NS_PF_RANKUPD_DPSI_IDENTITY) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    REWRITE_TAC[VECTOR_ARITH `(a - b) + b:real^N = a`]]);;

(* The moments of the new mean correction (rows 1-2).                        *)
let NS_PF_RANKUPD_L88_MOMENTS = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm eta m (Dp:real^2->real^3).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp q)
                   (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m Dp q) pm /\
     ns_pfru_frc c eta m /\ smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) Dp /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
     (!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
            ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) y = &0 /\
                ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) y = &0)
     ==> !n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
               ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                                          (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$2)) y = &0 /\
                   ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                                          (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$3)) y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `eta:num->real->real`; `m:num->num->real`;
                `Dp:real^2->real^3`; `n:num`] NS_PF_RANKUPD_BF_INCR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `eta:num->real->real`; `m:num->num->real`; `ns69g_n0 g`;
                `Dp:real^2->real^3`; `n:num`; `y:real^2`] NS_PF_RANKUPD_ROW_MOMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:real^2`] o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfru_bf c (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
                ns_pfru_bf c (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&9 / &10`;
      `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)`; `n:num`] NS_PF_RANKUPD_MCLS_BF)) THEN
    MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&9 / &10`;
      `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)`; `n:num`] NS_PF_RANKUPD_MCLS_BF)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `2`;
                   `\p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                               (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$2)`;
                   `\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)`;
                   `ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_dv c (ns69g_n0 g) eta m Dp)`;
                   `y:real^2`] NS_PF_RANKUPD_RMOM_SPLIT2);
    MP_TAC(ISPECL [`c:ns69ctx`; `1`;
                   `\p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + ns_pfru_dpsi c (ns69g_n0 g) eta m Dp p)
                               (\p. vth p + ns_pfru_dv c (ns69g_n0 g) eta m Dp p) n p$3)`;
                   `\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)`;
                   `ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gd c (ns69g_n0 g) eta m Dp)`;
                   `y:real^2`] NS_PF_RANKUPD_RMOM_SPLIT2)] THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ALL_TAC; SIMP_TAC[REAL_ADD_LID]]) THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `eta:num->real->real`; `m:num->num->real`;
                `Dp:real^2->real^3`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_MEANC_NEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_ADD; LIFT_DROP]);;

print_string "NS_PF_RANKUPD_F23C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f24: Lemma 8.8, the mean rank update.                             *)
(* ========================================================================= *)

let NS_LEMMA_8_8 = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ ns_geo_mean c g /\
    ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    (!m. m IN Hs ==> --m IN Hs) /\
    (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
    (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) Psi /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) vth /\
    ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm /\
    ns_mcls c (ns69g_n0 g) (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
    ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
    ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
    (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> ?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)) /\
    (!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
           ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) y = &0 /\
               ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) y = &0) /\
    (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
           ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm p =
               ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n) p) /\
    &9 / &10 <= alpha /\
    ns_scls (ns69_h c) (ns69g_n0 g) alpha (ns_st_defects c g us Hs wpot wpr Psi vth)
    ==> ?dv dPsi pm'.
          (!p a. dv (ns_tshift a p) = dv p /\ dPsi (ns_tshift a p) = dPsi p) /\
          (!p. ~(&0 < (fstcart p)$1 /\ (fstcart p)$3 < &1 /\
                 ns69_Xa c < (fstcart p)$1 pow 2 /
                             (&2 * ns_q (ns69_h c) ((fstcart p)$2) (&1 - (fstcart p)$3)) /\
                 (fstcart p)$1 pow 2 /
                 (&2 * ns_q (ns69_h c) ((fstcart p)$2) (&1 - (fstcart p)$3)) < ns69_Xb c)
               ==> dv p = vec 0 /\ dPsi p = vec 0) /\
          (!p. ~(p IN ns_creg c g) ==> dv p = vec 0 /\ dPsi p = vec 0) /\
          (!p. (fstcart p)$1 = &0 ==> pm' p = vec 0) /\
          ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha dv /\
          ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) alpha dPsi /\
          ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) alpha (\p. pm' p - pm p) /\
          ns_scls (ns69_h c) (ns69g_n0 g) (alpha + &9 / &10 - &2 * ns_kap)
            (ns_st_defects c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p)) /\
          (?mu. ns_mcls c (ns69g_n0 g) mu
                  (ns_st_gr c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p))) /\
          ns_mcls c (ns69g_n0 g) (alpha + &1)
            (\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$1 -
                        ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
          ns_mcls c (ns69g_n0 g) alpha
            (\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$2 -
                        ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
          ns_mcls c (ns69g_n0 g) alpha
            (\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$3 -
                        ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
          ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
            (\n p. lift(ns_st_mres c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' n p$2 -
                        ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) /\
          ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
            (\n p. lift(ns_st_mres c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' n p$3 -
                        ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) /\
          (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                 ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm' p =
                     ns_pmean c g n (ns_st_gr c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) n) p) /\
          (!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
                 ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$2)) y =
                     &0 /\
                     ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$3)) y =
                     &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `ns69_fixed c /\ 4 <= ns69g_n0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup; NS_PF_LABELS_GEO_BASE_PARTS; ARITH_RULE `4 <= n ==> 1 <= n`]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  SUBGOAL_THEN `ns_pfru_comp c g us Hs wpot wpr Psi vth pm` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfru_comp] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(EXISTS_TAC `&9 / &10` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `ns_st_cov`)) (concl th) &&
                                                  is_forall (concl th))) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g)) (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_DP_SMOOTH THEN EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_scls (ns69_h c) (ns69g_n0 g) alpha (ns_st_defects c g us Hs wpot wpr Psi vth)` THEN
    SIMP_TAC[ns_scls];
    ALL_TAC] THEN
  MP_TAC(SPEC `c:ns69ctx` NS_PF_RANKUPD_FRC_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:num->real->real` (X_CHOOSE_TAC `m:num->num->real`)) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `eta:num->real->real`; `m:num->num->real`;
                `ns_pfru_dphys c g us Hs wpot wpr Psi vth`] NS_PF_RANKUPD_INCR_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`;
                `ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`;
                `ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`]
    NS_PF_RANKUPD_NEW_REGULAR) THEN
  ASM_REWRITE_TAC[NS_PF_RANKUPD_INCR_TSHIFT] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `alpha:real`; `eta:num->real->real`; `m:num->num->real`]
    NS_PF_RANKUPD_INCR_MCLS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `eta:num->real->real`; `m:num->num->real`;
                `ns_pfru_dphys c g us Hs wpot wpr Psi vth`] NS_PF_RANKUPD_DPSI_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) alpha (\p. (pm:real^(3,2)finite_sum->real^1) p - pm p)`
    ASSUME_TAC THENL
   [REWRITE_TAC[ns_Mcls; VECTOR_SUB_REFL; ns_view; VECTOR_MUL_RZERO] THEN
    REWRITE_TAC[NS_PF_RANKUPD_MCLS_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`;
                 `ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_MEAN_UPDATE_CLASSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `mu0:real` o check (fun th -> is_exists(concl th) &&
                                                       can (find_term ((=) `ns_st_gr`)) (concl th))) THEN
  SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) (min mu0 alpha)
                  (ns_st_gr c g us Hs wpot wpr
                     (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
                     (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n p. ns_st_gr c g us Hs wpot wpr Psi vth n p +
                      (ns_st_gr c g us Hs wpot wpr
                         (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
                         (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q) n p -
                       ns_st_gr c g us Hs wpot wpr Psi vth n p)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `min mu0 alpha`; `ns_st_gr c g us Hs wpot wpr Psi vth`;
                   `\n p. ns_st_gr c g us Hs wpot wpr
                         (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
                         (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q) n p -
                       ns_st_gr c g us Hs wpot wpr Psi vth n p`] NS_PF_CLASSES_MCLS_ADD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `mu0:real`; EXISTS_TAC `alpha:real`] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `\q. (Psi:real^(3,2)finite_sum->real^1) q +
                      ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q`;
                 `\q. (vth:real^(3,2)finite_sum->real^1) q +
                      ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_RANKUPD_PM_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `min mu0 alpha` THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `pm':real^(3,2)finite_sum->real^1` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) alpha
                  (\p. (pm':real^(3,2)finite_sum->real^1) p - pm p)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Mcls] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                   `\n p. ns_st_gr c g us Hs wpot wpr
                         (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
                         (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q) n p -
                       ns_st_gr c g us Hs wpot wpr Psi vth n p`] (CONJUNCT1 NS_PROP_8_3)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n. ns_pmean c g n
                     ((\n p. ns_st_gr c g us Hs wpot wpr
                         (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
                         (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q) n p -
                       ns_st_gr c g us Hs wpot wpr Psi vth n p) n)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `&2 * ns_aexp (ns69_h c)`; `alpha:real`;
                 `\p. (pm':real^(3,2)finite_sum->real^1) p - pm p`] NS_PF_RANKUPD_CT_MCLS_CREG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr
                  (\q. Psi q + ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q)
                  (\q. vth q + ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth) q) pm'`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_NEW_REGULAR_PM THEN EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`;
                 `ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`;
                 `pm':real^(3,2)finite_sum->real^1`] NS_PF_MEAN_UPDATE_CLASSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `alpha:real`; `eta:num->real->real`; `m:num->num->real`;
                `ns_pfru_dphys c g us Hs wpot wpr Psi vth`] NS_PF_RANKUPD_L88_MEANC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`; `alpha:real`;
                `eta:num->real->real`; `m:num->num->real`;
                `ns_pfru_dphys c g us Hs wpot wpr Psi vth`] NS_PF_RANKUPD_L88_MRES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `eta:num->real->real`; `m:num->num->real`;
                `ns_pfru_dphys c g us Hs wpot wpr Psi vth`] NS_PF_RANKUPD_L88_MOMENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`ns_pfru_dv c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`;
                        `ns_pfru_dpsi c (ns69g_n0 g) eta m (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`;
                        `pm':real^(3,2)finite_sum->real^1`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NS_PF_RANKUPD_INCR_TSHIFT];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_INCR_OFF_SHELL THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `eta:num->real->real`; `m:num->num->real`;
                `ns_pfru_dphys c g us Hs wpot wpr Psi vth`; `p:real^(3,2)finite_sum`]
    NS_PF_RANKUPD_INCR_OFF_CREG) THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RANKUPD_L88_DEFECTS THEN EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `min mu0 alpha` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `min mu0 alpha` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_RANKUPD_F24_LOADED\n";;

