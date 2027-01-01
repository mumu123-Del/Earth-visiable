(* ========================================================================= *)
(* Unit ns_pf_bstress: the base-stress classes of the initial pre-state (the *)
(* (9.11) cancellation).                                                     *)
(*   NS_PF_BSTRESS_CLASSES: Sg_k in M_1 and Sg_k - eps T0star_k in M_2.      *)
(* Route: in band n the physical point of a chart point x is the similarity  *)
(* point of w = (Q qs(x), Xc(x), ceta(x)) (NS_PF_PHASE_PPT_SIM), so exactly  *)
(*   Sg - eps T0star = eps qs^-(1+h) err(w),                                 *)
(*   err(w) = w1^(1+h) T(sim w) - T0(w2, w3),                                *)
(* and the T-vs-T0 clause (5.43) of the base field bounds the jets of err by *)
(* w1^(2h - #q) |T0| delta^-m; rescaling w1 = Q v1 turns this into a bound   *)
(* Q^(2h) = eps^2, and the pointwise Faa di Bruno bound                      *)
(* NS_PF_COV_JET_COMPOSE_AT composes it with x -> (qs, Xc, ceta).            *)
(*                                                                           *)
(* Fragment f0: the base stress vanishes on the closed complement of the     *)
(* open shell (continuity at the edges X = Xa, X = Xb).                      *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_radial.ml";;
needs "src/ns_pf_sb_basejets.ml";;
needs "src/ns_pf_mean_update.ml";;
needs "src/ns_pf_cov_jets.ml";;

prioritize_real();;

type_invention_error := true;;

(* A continuous map that vanishes at points arbitrarily close to z vanishes  *)
(* at z.                                                                      *)
let NS_PF_BST_APPROACH = prove
 (`!(f:real^M->real^N) z.
     f continuous (at z) /\ (!d. &0 < d ==> ?z'. dist(z',z) < d /\ f z' = vec 0)
     ==> f z = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NORM_EQ_0] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN REWRITE_TAC[NORM_POS_LE] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `(f:real^M->real^N) continuous (at z)` THEN REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(MP_TAC o SPEC `norm((f:real^M->real^N) z)`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z':real^M` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z':real^M`) THEN ASM_REWRITE_TAC[DIST_0] THEN REAL_ARITH_TAC);;

(* Scaling the meridional radius of a space-time point by s.                 *)
let NS_PF_BST_RSCALE = prove
 (`!h s (z:real^(3,1)finite_sum).
     let z' = pastecart (vector[s * fstcart z$1; s * fstcart z$2; fstcart z$3]:real^3) (sndcart z) in
     sndcart z' = sndcart z /\ ns_qq h z' = ns_qq h z /\ ns_rr2 z' = s pow 2 * ns_rr2 z /\
     dist(z',z) <= abs(s - &1) * (abs(fstcart z$1) + abs(fstcart z$2))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[SNDCART_PASTECART; ns_qq; ns_rr2; FSTCART_PASTECART; VECTOR_3] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[PASTECART_SUB; VECTOR_SUB_REFL; NORM_PASTECART_0] THEN
  W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_3; SUM_3; VECTOR_SUB_COMPONENT; VECTOR_3] THEN
  MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_0; REAL_ADD_RID] THEN
  REWRITE_TAC[REAL_ARITH `s * x - x = (s - &1) * x`; REAL_ABS_MUL] THEN CONV_TAC REAL_RING);;

let NS_PF_BST_SMALL_E = prove
 (`!d S. &0 < d /\ &0 <= S ==> ?e. &0 < e /\ e <= &1 / &2 /\ e * S < d`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `min (d / &2) (&1 / &2) / (&1 + S)` THEN
  SUBGOAL_THEN `&0 < &1 + S /\ &0 < min (d / &2) (&1 / &2)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `min (d / &2) (&1 / &2) / (&1 + S) * (&1 + S)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN ASM_REAL_ARITH_TAC]);;

(* A function supported off the open shell (strictly) vanishes on the      *)
(* closed complement, by continuity.                                          *)
let NS_PF_BST_EDGE_GEN = prove
 (`!h Xa Xb (Tf:real^(3,1)finite_sum->real^1) z.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tf /\
     (!z. drop(sndcart z) < &1 /\ (ns_XX h z < Xa \/ Xb < ns_XX h z) ==> Tf z = vec 0) /\
     drop(sndcart z) < &1 /\ (ns_XX h z <= Xa \/ Xb <= ns_XX h z)
     ==> Tf z = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(Tf:real^(3,1)finite_sum->real^1) continuous (at z)` ASSUME_TAC THENL
   [SUBGOAL_THEN `open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}` ASSUME_TAC THENL
     [REWRITE_TAC[NS_PF_SB_OPEN_T1]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS) THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_SB_QQ_POS]; ALL_TAC] THEN
  (* the radial scalings stay in the space-time strip and move X by s^2 *)
  SUBGOAL_THEN
   `!s. let z' = pastecart (vector[s * fstcart z$1; s * fstcart z$2; fstcart z$3]:real^3) (sndcart z) in
        drop(sndcart z') < &1 /\ ns_XX h z' = s pow 2 * ns_XX h z /\
        dist(z',z) <= abs(s - &1) * (abs(fstcart z$1) + abs(fstcart z$2))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL [`h:real`; `s:real`; `z:real^(3,1)finite_sum`] NS_PF_BST_RSCALE) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_XX] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [ASM_CASES_TAC `ns_XX h z < Xa` THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_BST_APPROACH THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`d:real`; `abs(fstcart z$1) + abs(fstcart(z:real^(3,1)finite_sum)$2)`] NS_PF_BST_SMALL_E) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&1 - e`) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
    EXISTS_TAC `pastecart (vector[(&1 - e) * fstcart z$1; (&1 - e) * fstcart z$2; fstcart z$3]:real^3)
                          (sndcart(z:real^(3,1)finite_sum))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `abs((&1 - e) - &1) * (abs(fstcart z$1) + abs(fstcart(z:real^(3,1)finite_sum)$2))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[REAL_ARITH `abs((&1 - e) - &1) = abs e`] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`]];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    SUBGOAL_THEN `&0 < ns_XX h z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 - e) pow 2 < &1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_1_LT THEN REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_XX h z = Xa` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a * x < &1 * x ==> a * x < x`) THEN MATCH_MP_TAC REAL_LT_RMUL THEN
    ASM_REAL_ARITH_TAC;
    ASM_CASES_TAC `Xb < ns_XX h z` THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_BST_APPROACH THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`d:real`; `abs(fstcart z$1) + abs(fstcart(z:real^(3,1)finite_sum)$2)`] NS_PF_BST_SMALL_E) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&1 + e`) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
    EXISTS_TAC `pastecart (vector[(&1 + e) * fstcart z$1; (&1 + e) * fstcart z$2; fstcart z$3]:real^3)
                          (sndcart(z:real^(3,1)finite_sum))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `abs((&1 + e) - &1) * (abs(fstcart z$1) + abs(fstcart(z:real^(3,1)finite_sum)$2))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[REAL_ARITH `abs((&1 + e) - &1) = abs e`] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`]];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    SUBGOAL_THEN `&1 < (&1 + e) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT_1 THEN REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_XX h z = Xb` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&1 * x < a * x ==> x < a * x`) THEN MATCH_MP_TAC REAL_LT_RMUL THEN
    ASM_REAL_ARITH_TAC]);;

(* The base stress vanishes for X <= Xa and X >= Xb.                         *)
let NS_PF_BST_T_EDGE = prove
 (`!(c:ns69ctx) z.
     ns69_fixed c /\ drop(sndcart z) < &1 /\
     (ns_XX (ns69_h c) z <= ns69_Xa c \/ ns69_Xb c <= ns_XX (ns69_h c) z)
     ==> ns69_Tth c z = vec 0 /\ ns69_Tz c z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_BASE_T) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_BST_EDGE_GEN THEN
  MAP_EVERY EXISTS_TAC [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`] THEN
  ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_BSTRESS_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: the exact decomposition of the base stress on the chart      *)
(* domain:  Sg - eps T0star = eps qs^-(1+h) err(w),  w = (Q qs, Xc, ceta).    *)
(* ========================================================================= *)

(* The (5.43) error of the base stress, as a function of similarity          *)
(* coordinates w = (q, X, eta).                                               *)
let ns_pf_bst_errv = new_definition
 `ns_pf_bst_errv (c:ns69ctx) (w:real^3) =
    w$1 rpow (&1 + ns69_h c) %
    vector[drop(ns69_Tth c (ns_sim_point (ns69_h c) w)); drop(ns69_Tz c (ns_sim_point (ns69_h c) w))]:real^2 -
    vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$2) (w$3);
           ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (w$2) (w$3)]:real^2`;;

let NS_PF_BST_PPT_EQ = prove
 (`ns_pf_sb_ppt = ns_pf_phase_ppt`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_ppt; ns_pf_phase_ppt]);;

let NS_PF_BST_DECOMP = prove
 (`!(c:ns69ctx) n (x:real^3).
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < x$1 /\ &0 < x$3
     ==> ns_bstress c n x - ns_beps (ns69_h c) n % ns_T0star c x =
         ns_beps (ns69_h c) n %
         (inv(ns_qs (ns69_h c) x) rpow (&1 + ns69_h c) %
          ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NS_PF_RADIAL_BSTRESS_EQ; NS_PF_BST_PPT_EQ] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_PPT_SIM; GSYM ns_pf_phase_wpt] THEN
  REWRITE_TAC[ns_pf_bst_errv; ns_T0star; ns_beps; ns_aexp] THEN
  SUBGOAL_THEN `(ns_pf_phase_wpt (ns69_h c) n x)$1 = ns_bQ n * ns_qs (ns69_h c) x /\
                (ns_pf_phase_wpt (ns69_h c) n x)$2 = ns_Xc (ns69_h c) x /\
                (ns_pf_phase_wpt (ns69_h c) n x)$3 = ns_ceta (ns69_h c) x`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[ns_pf_phase_wpt; VECTOR_3]; ALL_TAC] THEN
  ABBREV_TAC `a = drop(ns69_Tth c (ns_sim_point (ns69_h c) (ns_pf_phase_wpt (ns69_h c) n x)))` THEN
  ABBREV_TAC `b = drop(ns69_Tz c (ns_sim_point (ns69_h c) (ns_pf_phase_wpt (ns69_h c) n x)))` THEN
  ABBREV_TAC `t1 = ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)` THEN
  ABBREV_TAC `t2 = ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (ns_Xc (ns69_h c) x)
                     (ns_ceta (ns69_h c) x)` THEN
  SUBGOAL_THEN `&0 < ns_qs (ns69_h c) x` ASSUME_TAC THENL
   [REWRITE_TAC[ns_qs] THEN ASM_SIMP_TAC[NS_Q_ROOT]; ALL_TAC] THEN
  ABBREV_TAC `q = ns_qs (ns69_h c) x` THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN ABBREV_TAC `Q = ns_bQ n` THEN DISCH_TAC THEN
  ABBREV_TAC `h = ns69_h c` THEN
  SUBGOAL_THEN `Q rpow h * inv q rpow (&1 + h) * (Q * q) rpow (&1 + h) = Q rpow (&2 * (&1 / &2 + h))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * (&1 / &2 + h) = h + (&1 + h)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Q:real`; `h:real`; `&1 + h`] RPOW_ADD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RPOW_MUL; REAL_LT_IMP_LE; RPOW_INV] THEN
    SUBGOAL_THEN `~(q rpow (&1 + h) = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&1 / &2 + h) + &1 / &2 = &1 + h`] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC REAL_RING);;

print_string "NS_PF_BSTRESS_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: jets of the (5.43) error.  The error is smooth for q > 0,    *)
(* X > 0, |eta| < 1; its jets are bounded by C q^(2h - #q) |T0| delta^-m on   *)
(* the open shell (the T-vs-T0 clause of the base field); after the scaling  *)
(* q = Q v1 the jets are uniformly C eps^2 zeta delta^-M on the v-box        *)
(* 1/4 < v1 < 4, Xa < v2 < Xb, |eta| < 1, for all bands n >= 4.             *)
(* ========================================================================= *)

(* The open set {q > 0, X > 0, |eta| < 1} is NS_PF_PHASE_OPEN_S0.            *)

let NS_PF_BST_ERRV_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} (ns_pf_bst_errv c)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_BASE_T) THEN
  MP_TAC NS_PF_PHASE_OPEN_S0 THEN
  ABBREV_TAC `t0 = {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!Tf:real^(3,1)finite_sum->real^1.
      smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tf
      ==> smooth_map_on t0 (\w. lift(drop(Tf(ns_sim_point (ns69_h c) w))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN `(\w. (Tf:real^(3,1)finite_sum->real^1) (ns_sim_point (ns69_h c) w)) = Tf o ns_sim_point (ns69_h c)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1] THEN CONJ_TAC THENL
     [EXPAND_TAC "t0" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[NS_PF_PHASE_SIM_T1];
      EXPAND_TAC "t0" THEN REWRITE_TAC[NS_PF_PHASE_SIM_SMOOTH]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on t0
      (\w:real^3. drop(lift(w$1 rpow (&1 + ns69_h c))) %
                  vector[drop(ns69_Tth c (ns_sim_point (ns69_h c) w));
                         drop(ns69_Tz c (ns_sim_point (ns69_h c) w))]:real^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`t0:real^3->bool`; `\w:real^3. lift(w$1)`; `&1 + ns69_h c`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      EXPAND_TAC "t0" THEN SIMP_TAC[IN_ELIM_THM];
      MATCH_MP_TAC NS_PF_COV_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on t0
      ((\v:real^2. vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (v$1) (v$2);
                          ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (v$1) (v$2)]:real^2) o
       (\w:real^3. vector[w$2; w$3]:real^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[NS_PF_COV_OPEN_POS_STRIP];
      EXPAND_TAC "t0" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2] THEN SIMP_TAC[];
      MATCH_MP_TAC NS_PF_COV_SMOOTH_VECTOR2 THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE];
      UNDISCH_TAC `ns69_fixed c` THEN REWRITE_TAC[ns69_fixed] THEN
      DISCH_THEN(MP_TAC o MATCH_MP NS_PF_COV_T0_SMOOTH o CONJUNCT1) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_bst_errv c =
    (\w. (\w:real^3. drop(lift(w$1 rpow (&1 + ns69_h c))) %
                     vector[drop(ns69_Tth c (ns_sim_point (ns69_h c) w));
                            drop(ns69_Tz c (ns_sim_point (ns69_h c) w))]:real^2) w -
         ((\v:real^2. vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (v$1) (v$2);
                             ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (v$1) (v$2)]:real^2) o
          (\w:real^3. vector[w$2; w$3]:real^2)) w)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_bst_errv; o_THM; LIFT_DROP; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX]);;

(* The T-vs-T0 clause (5.43) of the base field.                              *)
let NS_PF_BST_543 = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !l. ALL (\i. 1 <= i /\ i <= 3) l
             ==> ?C m. !w. &0 < w$1 /\ w$1 <= &1 /\ ns69_Xa c < w$2 /\ w$2 < ns69_Xb c /\ abs(w$3) < &1
                       ==> abs(drop(iterated_partial l
                              (\w. lift(w$1 rpow (&1 + ns69_h c) * drop(ns69_Tth c (ns_sim_point (ns69_h c) w)) -
                                        ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$2) (w$3))) w)) +
                           abs(drop(iterated_partial l
                              (\w. lift(w$1 rpow (&1 + ns69_h c) * drop(ns69_Tz c (ns_sim_point (ns69_h c) w)) -
                                        ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (w$2) (w$3))) w))
                           <= C * w$1 rpow (&2 * ns69_h c - &(ns_qcount l)) *
                              sqrt(ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$2) (w$3) pow 2 +
                                   ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (w$2) (w$3) pow 2) *
                              min (&1) (min (log(w$2 / ns69_Xa c)) (log(ns69_Xb c / w$2))) rpow (--(&m))`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The edge distance on the open shell.                                       *)
let NS_PF_BST_DELTA_POS = prove
 (`!Xa Xb X. &0 < Xa /\ Xa < X /\ X < Xb
             ==> &0 < ns_delta Xa Xb X /\ ns_delta Xa Xb X <= &1 /\ &1 <= inv(ns_delta Xa Xb X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(X / Xa) /\ &0 < log(Xb / X)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_delta Xa Xb X /\ ns_delta Xa Xb X <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_delta] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]);;

let NS_PF_BST_NORM2 = prove
 (`!a b. norm(vector[a; b]:real^2) = sqrt(a pow 2 + b pow 2)`,
  REWRITE_TAC[vector_norm; dot; DIMINDEX_2; SUM_2; VECTOR_2; REAL_POW_2]);;

(* Jets of the error: C q^(2h - #q) |T0| delta^-m on the open shell.        *)
let NS_PF_BST_ERRV_JETS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !l. ALL (\i. 1 <= i /\ i <= 3) l
             ==> ?C m. &0 <= C /\
                   !w. &0 < w$1 /\ w$1 <= &1 /\ ns69_Xa c < w$2 /\ w$2 < ns69_Xb c /\ abs(w$3) < &1
                       ==> norm(iterated_partial l (ns_pf_bst_errv c) w) <=
                           C * w$1 rpow (&2 * ns69_h c - &(ns_qcount l)) *
                           norm(vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$2) (w$3);
                                       ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (w$2) (w$3)]:real^2) *
                           inv(ns_delta (ns69_Xa c) (ns69_Xb c) (w$2)) pow m`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `l:num list` o MATCH_MP NS_PF_BST_543) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `m:num` (LABEL_TAC "b"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C`; `m:num`] THEN REWRITE_TAC[REAL_ABS_POS] THEN
  X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  REMOVE_THEN "b" (MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:real^3) IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. iterated_partial l (\y. lift(ns_pf_bst_errv c y$k)) w = lift(iterated_partial l (ns_pf_bst_errv c) w$k)`
  (LABEL_TAC "cmp") THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COV_ITERATED_PARTIAL_COMPONENT THEN
    EXISTS_TAC `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_OPEN_S0; NS_PF_BST_ERRV_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w. lift(w$1 rpow (&1 + ns69_h c) * drop(ns69_Tth c (ns_sim_point (ns69_h c) w)) -
              ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$2) (w$3))) =
    (\y. lift(ns_pf_bst_errv c y$1)) /\
    (\w. lift(w$1 rpow (&1 + ns69_h c) * drop(ns69_Tz c (ns_sim_point (ns69_h c) w)) -
              ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (w$2) (w$3))) =
    (\y. lift(ns_pf_bst_errv c y$2))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_bst_errv; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2];
    ALL_TAC] THEN
  USE_THEN "cmp" (fun th -> REWRITE_TAC[th; LIFT_DROP]) THEN
  SUBGOAL_THEN `&0 < ns_delta (ns69_Xa c) (ns69_Xb c) ((w:real^3)$2)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `(w:real^3)$2`] NS_PF_BST_DELTA_POS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `min (&1) (min (log((w:real^3)$2 / ns69_Xa c)) (log(ns69_Xb c / w$2))) rpow (--(&m)) =
    inv(ns_delta (ns69_Xa c) (ns69_Xb c) (w$2)) pow m`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ns_delta] THEN ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POW_INV]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_BST_NORM2] THEN
  MATCH_MP_TAC(REAL_ARITH `n <= a + b /\ x <= y ==> a + b <= x ==> n <= y`) THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
    REWRITE_TAC[DIMINDEX_2; SUM_2];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[SQRT_POS_LE; REAL_LE_ADD; REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_ARITH `C <= abs C`; RPOW_POS_LE; REAL_LT_IMP_LE; ASSUME `&0 < (w:real^3)$1`];
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]]);;

(* The order-zero stress profile T0 is O(zeta delta^-M) on the open shell.   *)
let NS_PF_BST_T0_NORM = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?C M. &0 <= C /\
           !X eta. ns69_Xa c < X /\ X < ns69_Xb c /\ abs eta < &1
                   ==> norm(vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) X eta;
                                   ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) X eta]:real^2)
                       <= C * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) X *
                          inv(ns_delta (ns69_Xa c) (ns69_Xb c) X) pow M`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0` o MATCH_MP NS_PF_COV_T0PROF_JETS) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `X:real`; `eta:real`]) THEN
  ASM_REWRITE_TAC[ALL; LENGTH; LE_REFL; iterated_partial; VECTOR_2]);;

print_string "NS_PF_BSTRESS_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the rescaled error.  For n >= 4 and v in the box             *)
(* 1/4 < v1 < 4, Xa < v2 < Xb, |v3| < 1, the jets of err(Q v1, v2, v3) are   *)
(* at most C eps^2 zeta(v2) delta(v2)^-M, uniformly in n and |l| <= m.       *)
(* ========================================================================= *)

let NS_PF_BST_CHAIN = prove
 (`!P E u R N D1 K Qa w Z D0.
     &0 <= P /\ &0 <= u /\ &0 <= R /\ &0 <= N /\ &0 <= D1 /\ &0 <= K /\ &0 <= Qa /\
     E <= u * R * N * D1 /\ P * u * R <= K * Qa /\ N <= w * Z * D0
     ==> P * E <= (K * w) * Qa * Z * (D1 * D0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `P * (u * R * N * D1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(K * Qa) * (N * D1)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `P * (u * R * N * D1) = (P * u * R) * (N * D1)` SUBST1_TAC THENL
     [CONV_TAC REAL_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(K * Qa) * ((w * Z * D0) * D1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]);;

let NS_PF_BST_BQ4 = prove
 (`!n. 4 <= n ==> &0 < ns_bQ n /\ ns_bQ n <= inv(&16)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS] THEN REWRITE_TAC[ns_bQ] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN `&16 = &2 pow 4` SUBST1_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_BST_EPS2 = prove
 (`!h n. ns_beps h n pow 2 = ns_bQ n rpow (&2 * h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_beps; REAL_POW_2] THEN
  SIMP_TAC[GSYM RPOW_ADD; NS_PF_LABELS_BQ_POS] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_BST_ERR_SCALED_ONE = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !l. ALL (\i. 1 <= i /\ i <= 3) l
             ==> ?C M. &0 <= C /\
                   !n v. 4 <= n /\ inv(&4) < v$1 /\ v$1 < &4 /\ ns69_Xa c < v$2 /\ v$2 < ns69_Xb c /\
                         abs(v$3) < &1
                         ==> norm(iterated_partial l (ns_pf_bst_errv c o ns_pf_phase_lq (ns_bQ n)) v) <=
                             C * ns_beps (ns69_h c) n pow 2 *
                             ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (v$2) *
                             inv(ns_delta (ns69_Xa c) (ns69_Xb c) (v$2)) pow M`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  FIRST_ASSUM(MP_TAC o SPEC `l:num list` o MATCH_MP NS_PF_BST_ERRV_JETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `m1:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ej")))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `M0:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t0")))
              o MATCH_MP NS_PF_BST_T0_NORM) THEN
  MAP_EVERY EXISTS_TAC
   [`(abs C1 * &4 rpow (&2 * ns69_h c) * inv(&4) rpow (--(&(ns_qcount l)))) * C0`; `(m1:num) + (M0:num)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC RPOW_POS_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `v:real^3`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_BST_BQ4) THEN
  REWRITE_TAC[NS_PF_BST_EPS2] THEN ABBREV_TAC `Q = ns_bQ n` THEN
  SUBGOAL_THEN `ns_pf_phase_lq Q v IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_lq; IN_ELIM_THM; VECTOR_3] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Q:real`; `ns_pf_bst_errv c`; `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`;
                 `l:num list`] NS_PF_PHASE_SCALE_PARTIALS) THEN
  ASM_SIMP_TAC[NS_PF_PHASE_OPEN_S0; NS_PF_BST_ERRV_SMOOTH] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `ns_pf_phase_lq Q v IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`)]) THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_POW] THEN ASM_SIMP_TAC[real_abs; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `(ns_pf_phase_lq Q v)$1 = Q * v$1 /\ (ns_pf_phase_lq Q v)$2 = v$2 /\ (ns_pf_phase_lq Q v)$3 = v$3`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[ns_pf_phase_lq; VECTOR_3]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN MATCH_MP_TAC NS_PF_BST_CHAIN THEN
  EXISTS_TAC `C1:real` THEN EXISTS_TAC `(Q * (v:real^3)$1) rpow (&2 * ns69_h c - &(ns_qcount l))` THEN
  EXISTS_TAC `norm(vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) ((v:real^3)$2) (v$3);
                          ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (v$2) (v$3)]:real^2)` THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN
    MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `(v:real^3)$2`] NS_PF_BST_DELTA_POS) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    REMOVE_THEN "ej" (MP_TAC o SPEC `ns_pf_phase_lq Q v`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&16) * &4` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_RAT_REDUCE_CONV]];
    MP_TAC(ISPECL [`Q:real`; `(v:real^3)$1`; `inv(&4)`; `&4`; `&2 * ns69_h c`; `ns_qcount l`; `C1:real`]
           NS_PF_PHASE_RPOW_SCALE_BOUND) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_ARITH `&0 <= x ==> abs x = x`]];
    USE_THEN "t0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Uniformity over the finitely many multi-indices of length <= m.          *)
let NS_PF_BST_ERR_SCALED = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !m. ?C M. &0 <= C /\
           !n l v. 4 <= n /\ ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m /\
                   inv(&4) < v$1 /\ v$1 < &4 /\ ns69_Xa c < v$2 /\ v$2 < ns69_Xb c /\ abs(v$3) < &1
                   ==> norm(iterated_partial l (ns_pf_bst_errv c o ns_pf_phase_lq (ns_bQ n)) v) <=
                       C * ns_beps (ns69_h c) n pow 2 *
                       ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (v$2) *
                       inv(ns_delta (ns69_Xa c) (ns69_Xb c) (v$2)) pow M`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(ISPECL
   [`\(l:num list) C M.
       &0 <= C /\
       !n v. 4 <= n /\ inv(&4) < v$1 /\ v$1 < &4 /\ ns69_Xa c < v$2 /\ v$2 < ns69_Xb c /\ abs(v$3) < &1
             ==> norm(iterated_partial l (ns_pf_bst_errv c o ns_pf_phase_lq (ns_bQ n)) v) <=
                 C * ns_beps (ns69_h c) n pow 2 *
                 ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (v$2) *
                 inv(ns_delta (ns69_Xa c) (ns69_Xb c) (v$2)) pow M`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m}`] NS_PF_PHASE_FINITE_UNIFORM2) THEN
  REWRITE_TAC[NS_PF_SB_PH_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num list`; `C:real`; `C':real`; `N:num`; `N':num`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `v:real^3`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `v:real^3`]) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
      MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `(v:real^3)$2`] NS_PF_BST_DELTA_POS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) ((v:real^3)$2)`
      ASSUME_TAC THENL
       [REWRITE_TAC[ns_flatw] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_EXP_POS_LE];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `l:num list` o MATCH_MP NS_PF_BST_ERR_SCALED_ONE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `M:num` (LABEL_TAC "u"))) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `M:num`] THEN CONJ_TAC THENL
   [USE_THEN "u" (MP_TAC o SPEC `[]:num list`) THEN REWRITE_TAC[ALL; LENGTH; LE_0] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`n:num`; `l:num list`; `v:real^3`] THEN STRIP_TAC THEN
    REMOVE_THEN "u" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_BSTRESS_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: composition with the chart similarity map                    *)
(*   g(x) = (qs(x), Xc(x), ceta(x)),  lq_Q(g(x)) = w(x) = (Q qs, Xc, ceta),  *)
(* and the jets of Sg - eps T0star = eps qs^-(1+h) err(w) on the open        *)
(* x-shell: C eps^3 zeta(X) delta(X)^-M (the pointwise Faa di Bruno bound    *)
(* NS_PF_COV_JET_COMPOSE_AT and the pointwise Leibniz estimate of            *)
(* ns_pf_classes).                                                           *)
(* ========================================================================= *)

let ns_pf_bst_g = new_definition
 `ns_pf_bst_g h (x:real^3) = vector[ns_qs h x; ns_Xc h x; ns_ceta h x]:real^3`;;

let NS_PF_BST_LQ_G = prove
 (`!h n x. ns_pf_phase_lq (ns_bQ n) (ns_pf_bst_g h x) = ns_pf_phase_wpt h n x`,
  REWRITE_TAC[ns_pf_phase_lq; ns_pf_bst_g; ns_pf_phase_wpt; VECTOR_3]);;

let NS_PF_BST_VBOX_OPEN = prove
 (`!a b. open {v:real^3 | inv(&4) < v$1 /\ v$1 < &4 /\ a < v$2 /\ v$2 < b /\ abs(v$3) < &1}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{v:real^3 | inv(&4) < v$1 /\ v$1 < &4 /\ a < v$2 /\ v$2 < b /\ abs(v$3) < &1} =
                {v | v$1 > inv(&4)} INTER {v | v$1 < &4} INTER {v | v$2 > a} INTER {v | v$2 < b} INTER
                {v | v$3 > --(&1)} INTER {v | v$3 < &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_PF_BST_QS_EQ = prove
 (`!h (x:real^3). &0 < ns_qs h x ==> lift(inv(ns_qs h x) rpow (--(&1))) = lift(ns_qs h x)`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_LT_INV; REAL_POW_1; REAL_INV_INV]);;

let NS_PF_BST_G_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c ==> smooth_map_on (ns_pf_cov_xsh c) (ns_pf_bst_g (ns69_h c))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_XSH_OPEN) THEN
  MP_TAC(ISPECL [`ns_pf_cov_xsh c`; `ns_pf_bst_g (ns69_h c)`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_3; ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ns_pf_bst_g; VECTOR_3] THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\x. lift(inv(ns_qs (ns69_h c) x) rpow (--(&1)))` THEN
    ASM_SIMP_TAC[NS_PF_COV_XSH_G_SMOOTH] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_BST_QS_EQ THEN
    MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL [`ns_pf_cov_xsh c`; `\x. vector[ns_Xc (ns69_h c) x; ns_ceta (ns69_h c) x]:real^2`; `1`]
           SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
    ASM_SIMP_TAC[NS_PF_COV_XSH_G_SMOOTH; VECTOR_2];
    MP_TAC(ISPECL [`ns_pf_cov_xsh c`; `\x. vector[ns_Xc (ns69_h c) x; ns_ceta (ns69_h c) x]:real^2`; `2`]
           SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
    ASM_SIMP_TAC[NS_PF_COV_XSH_G_SMOOTH; VECTOR_2]]);;

let NS_PF_BST_G_JETS = prove
 (`!c:ns69ctx m. ns69_fixed c
     ==> ?B. &0 <= B /\
             !l x. ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m /\ x IN ns_pf_cov_xsh c
                   ==> norm(iterated_partial l (ns_pf_bst_g (ns69_h c)) x) <= B`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_XSH_OPEN) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qj")) o
              SPECL [`--(&1)`; `m:num`] o MATCH_MP NS_PF_COV_XSH_QJETS) THEN
  EXISTS_TAC `&3 * B1` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REMOVE_THEN "qj" (MP_TAC o SPECL [`l:num list`; `x:real^3`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. iterated_partial l (\y. lift(ns_pf_bst_g (ns69_h c) y$k)) x =
        lift(iterated_partial l (ns_pf_bst_g (ns69_h c)) x$k)`
  (LABEL_TAC "cmp") THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COV_ITERATED_PARTIAL_COMPONENT THEN
    EXISTS_TAC `ns_pf_cov_xsh c` THEN ASM_SIMP_TAC[NS_PF_BST_G_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. iterated_partial l (\y. lift((vector[ns_Xc (ns69_h c) y; ns_ceta (ns69_h c) y]:real^2)$k)) x =
        lift(iterated_partial l (\y. vector[ns_Xc (ns69_h c) y; ns_ceta (ns69_h c) y]:real^2) x$k)`
  (LABEL_TAC "cmp2") THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COV_ITERATED_PARTIAL_COMPONENT THEN
    EXISTS_TAC `ns_pf_cov_xsh c` THEN ASM_SIMP_TAC[NS_PF_COV_XSH_G_SMOOTH];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH lhand NORM_LE_L1 o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_3; SUM_3] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= B /\ b <= B /\ c <= B ==> n <= a + b + c ==> n <= &3 * B`) THEN
  REPEAT CONJ_TAC THENL
   [(* the q-component *)
    SUBGOAL_THEN
     `iterated_partial l (ns_pf_bst_g (ns69_h c)) x$1 =
      drop(iterated_partial l (\y. lift(inv(ns_qs (ns69_h c) y) rpow (--(&1)))) x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LIFT_EQ; LIFT_DROP] THEN USE_THEN "cmp" (SUBST1_TAC o SYM o SPEC `1`) THEN
      MP_TAC(ISPECL [`l:num list`; `ns_pf_cov_xsh c`; `\y. lift(ns_pf_bst_g (ns69_h c) y$1)`;
                     `\y. lift(inv(ns_qs (ns69_h c) y) rpow (--(&1)))`] NS_JET_ITERATED_PARTIAL_LOCAL_OPEN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
        REWRITE_TAC[ns_pf_bst_g; VECTOR_3] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_BST_QS_EQ THEN
        MP_TAC(SPECL [`c:ns69ctx`; `y:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_REWRITE_TAC[] THEN
        REAL_ARITH_TAC;
        DISCH_THEN(MATCH_MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[GSYM NORM_1]];
    (* the X-component *)
    SUBGOAL_THEN
     `iterated_partial l (ns_pf_bst_g (ns69_h c)) x$2 =
      iterated_partial l (\y. vector[ns_Xc (ns69_h c) y; ns_ceta (ns69_h c) y]:real^2) x$1`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LIFT_EQ] THEN USE_THEN "cmp" (SUBST1_TAC o SYM o SPEC `2`) THEN
      USE_THEN "cmp2" (SUBST1_TAC o SYM o SPEC `1`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_pf_bst_g; VECTOR_3; VECTOR_2];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(iterated_partial l (\y. vector[ns_Xc (ns69_h c) y; ns_ceta (ns69_h c) y]:real^2) x)` THEN
      ASM_REWRITE_TAC[COMPONENT_LE_NORM]];
    (* the eta-component *)
    SUBGOAL_THEN
     `iterated_partial l (ns_pf_bst_g (ns69_h c)) x$3 =
      iterated_partial l (\y. vector[ns_Xc (ns69_h c) y; ns_ceta (ns69_h c) y]:real^2) x$2`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LIFT_EQ] THEN USE_THEN "cmp" (SUBST1_TAC o SYM o SPEC `3`) THEN
      USE_THEN "cmp2" (SUBST1_TAC o SYM o SPEC `2`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_pf_bst_g; VECTOR_3; VECTOR_2];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(iterated_partial l (\y. vector[ns_Xc (ns69_h c) y; ns_ceta (ns69_h c) y]:real^2) x)` THEN
      ASM_REWRITE_TAC[COMPONENT_LE_NORM]]]);;

(* The error along the similarity point of the chart point, on the x-shell. *)
let NS_PF_BST_WERR_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on (ns_pf_cov_xsh c) (\x. ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_XSH_OPEN) THEN
  SUBGOAL_THEN `(\x. ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n x)) =
                ns_pf_bst_errv c o (ns_pf_phase_lq (ns_bQ n) o ns_pf_bst_g (ns69_h c))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; NS_PF_BST_LQ_G]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_PHASE_OPEN_S0; NS_PF_BST_ERRV_SMOOTH] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM; NS_PF_BST_LQ_G] THEN
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
    REWRITE_TAC[ns_pf_phase_wpt; VECTOR_3] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_SIMP_TAC[NS_PF_BST_G_SMOOTH; NS_PF_PHASE_LQ_LINEAR]]);;

let NS_PF_BST_WERR_JETS = prove
 (`!c:ns69ctx m. ns69_fixed c
     ==> ?C M. &0 <= C /\
           !n l x. 4 <= n /\ ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m /\ x IN ns_pf_cov_xsh c
                   ==> norm(iterated_partial l (\x. ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n x)) x) <=
                       C * ns_beps (ns69_h c) n pow 2 *
                       ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x) *
                       inv(ns_delta (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x)) pow M`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_XSH_OPEN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(INST_TYPE [`:3`,`:M`; `:3`,`:K`; `:2`,`:N`] (SPEC `m:num` NS_PF_COV_JET_COMPOSE_AT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `CJ:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fdb"))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `CE:real` (X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "es")))
              o SPEC `m:num` o MATCH_MP NS_PF_BST_ERR_SCALED) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gj"))
              o SPEC `m:num` o MATCH_MP NS_PF_BST_G_JETS) THEN
  MAP_EVERY EXISTS_TAC [`CJ * CE * (&1 + B) pow m`; `M:num`] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `l:num list`; `x:real^3`] THEN STRIP_TAC THEN
  ABBREV_TAC `vbox = {v:real^3 | inv(&4) < v$1 /\ v$1 < &4 /\ ns69_Xa c < v$2 /\ v$2 < ns69_Xb c /\
                                 abs(v$3) < &1}` THEN
  SUBGOAL_THEN `open (vbox:real^3->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "vbox" THEN REWRITE_TAC[NS_PF_BST_VBOX_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ns_pf_cov_xsh c ==> ns_pf_bst_g (ns69_h c) x IN vbox` ASSUME_TAC THENL
   [X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `y:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "vbox" THEN REWRITE_TAC[IN_ELIM_THM; ns_pf_bst_g; VECTOR_3] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on vbox (ns_pf_bst_errv c o ns_pf_phase_lq (ns_bQ n))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_OPEN_S0; NS_PF_BST_ERRV_SMOOTH] THEN CONJ_TAC THENL
     [EXPAND_TAC "vbox" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; ns_pf_phase_lq; VECTOR_3] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC NS_PF_CORE_SM_LINEAR THEN ASM_REWRITE_TAC[NS_PF_PHASE_LQ_LINEAR]];
    ALL_TAC] THEN
  REMOVE_THEN "fdb" (MP_TAC o ISPECL
    [`ns_pf_cov_xsh c`; `vbox:real^3->bool`; `ns_pf_bst_g (ns69_h c)`;
     `ns_pf_bst_errv c o ns_pf_phase_lq (ns_bQ n)`;
     `\x. CE * ns_beps (ns69_h c) n pow 2 *
          ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x) *
          inv(ns_delta (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x)) pow M`; `B:real`]) THEN
  ASM_SIMP_TAC[NS_PF_BST_G_SMOOTH] THEN REWRITE_TAC[DIMINDEX_3] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l':num list`; `y:real^3`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `y:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_Xc (ns69_h c) y = (ns_pf_bst_g (ns69_h c) y)$2` SUBST1_TAC THENL
       [REWRITE_TAC[ns_pf_bst_g; VECTOR_3]; ALL_TAC] THEN
      USE_THEN "es" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_pf_bst_g; VECTOR_3];
      REPEAT STRIP_TAC THEN USE_THEN "gj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `x:real^3`]) THEN ASM_REWRITE_TAC[DIMINDEX_3] THEN
  SUBGOAL_THEN `(ns_pf_bst_errv c o ns_pf_phase_lq (ns_bQ n)) o ns_pf_bst_g (ns69_h c) =
                (\x. ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; NS_PF_BST_LQ_G]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN REWRITE_TAC[REAL_MUL_AC]);;

(* Jets of Sg - eps T0star on the open x-shell: C eps^2 zeta delta^-M.        *)
let NS_PF_BST_DIFF_JETS = prove
 (`!c:ns69ctx m. ns69_fixed c
     ==> ?C M. &0 <= C /\
           !n l x. 4 <= n /\ ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m /\ x IN ns_pf_cov_xsh c
                   ==> norm(iterated_partial l (\x. ns_bstress c n x - ns_beps (ns69_h c) n % ns_T0star c x) x) <=
                       C * ns_beps (ns69_h c) n pow 2 *
                       ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x) *
                       inv(ns_delta (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x)) pow M`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_XSH_OPEN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wj")))
              o SPEC `m:num` o MATCH_MP NS_PF_BST_WERR_JETS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qj")) o
              SPECL [`&1 + ns69_h c`; `m:num`] o MATCH_MP NS_PF_COV_XSH_QJETS) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow m * B * C1`; `M:num`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `l:num list`; `x:real^3`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the decomposition on the open x-shell *)
  SUBGOAL_THEN
   `iterated_partial l (\x. ns_bstress c n x - ns_beps (ns69_h c) n % ns_T0star c x) x =
    iterated_partial l
      (\x. ns_beps (ns69_h c) n %
           (\y. drop(lift(inv(ns_qs (ns69_h c) y) rpow (&1 + ns69_h c))) %
                ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n y)) x) x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `ns_pf_cov_xsh c`;
                   `\x. ns_bstress c n x - ns_beps (ns69_h c) n % ns_T0star c x`;
                   `\x. ns_beps (ns69_h c) n %
                        (\y. drop(lift(inv(ns_qs (ns69_h c) y) rpow (&1 + ns69_h c))) %
                             ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n y)) x`]
           NS_JET_ITERATED_PARTIAL_LOCAL_OPEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LIFT_DROP] THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_PF_BST_DECOMP THEN
      MP_TAC(SPECL [`c:ns69ctx`; `y:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(MATCH_MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_pf_cov_xsh c)
      (\y. drop(lift(inv(ns_qs (ns69_h c) y) rpow (&1 + ns69_h c))) %
           ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[NS_PF_COV_XSH_G_SMOOTH; NS_PF_BST_WERR_SMOOTH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_pf_cov_xsh c`; `ns_beps (ns69_h c) n`;
                 `\y. drop(lift(inv(ns_qs (ns69_h c) y) rpow (&1 + ns69_h c))) %
                      ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n y)`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `x IN ns_pf_cov_xsh c`)]) THEN
  REWRITE_TAC[NORM_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`] THEN
  (* the Leibniz estimate *)
  MP_TAC(ISPECL [`m:num`; `\(u:real^1) (v:real^2). drop u % v`; `&1`; `ns_pf_cov_xsh c`; `x:real^3`]
         NS_PF_CLASSES_LEIBNIZ_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL; REAL_POS; NORM_MUL; GSYM NORM_1; REAL_MUL_LID; REAL_LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`\y. lift(inv(ns_qs (ns69_h c) y) rpow (&1 + ns69_h c))`;
     `\y. ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n y)`; `B:real`;
     `C1 * ns_beps (ns69_h c) n pow 2 *
      ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x) *
      inv(ns_delta (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) x)) pow M`]) THEN
  ASM_SIMP_TAC[NS_PF_COV_XSH_G_SMOOTH; NS_PF_BST_WERR_SMOOTH; DIMINDEX_3] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(REAL_ARITH `e * x <= x ==> x <= y ==> e * x <= y`) THEN
  MATCH_MP_TAC(REAL_ARITH `e * x <= &1 * x ==> e * x <= x`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

print_string "NS_PF_BSTRESS_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: the classes.  Vanishing off the open shell, the class-2       *)
(* bound for Sg - eps T0star on the lifted shell, and the band-function       *)
(* clauses of ns_mcls.                                                         *)
(* ========================================================================= *)

(* The order-zero stress profile T0 vanishes off the open shell             *)
(* (Theorem 4.6).                                                            *)
let NS_PF_BST_T0PROF_OFF = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !X eta. &0 < X /\ abs eta < &1 /\ (X <= ns69_Xa c \/ ns69_Xb c <= X)
                 ==> ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) X eta = &0 /\
                     ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) X eta = &0`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_leading_profiles] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_BST_XC_POS = prove
 (`!h x. x IN ns_cdom h ==> &0 < ns_Xc h x`,
  REWRITE_TAC[ns_cdom; IN_ELIM_THM; ns_Xc] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    MP_TAC(REAL_ARITH `inv(&4) < ns_qs h x ==> &0 < &2 * ns_qs h x`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM ACCEPT_TAC]);;

let NS_PF_BST_T0STAR_OFF = prove
 (`!(c:ns69ctx) x.
     ns69_fixed c /\ x IN ns_cdom (ns69_h c) /\
     (ns_Xc (ns69_h c) x <= ns69_Xa c \/ ns69_Xb c <= ns_Xc (ns69_h c) x)
     ==> ns_T0star c x = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`] NS_PF_BST_T0PROF_OFF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ns_Xc (ns69_h c) x`; `ns_ceta (ns69_h c) x`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_BST_XC_POS] THEN MATCH_MP_TAC NS_PF_COV_CETA_LT1 THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_T0star] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_MUL_COMPONENT; VECTOR_2; VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_BST_SG_OFF = prove
 (`!(c:ns69ctx) n x.
     ns69_fixed c /\ x IN ns_cdom (ns69_h c) /\
     (ns_Xc (ns69_h c) x <= ns69_Xa c \/ ns69_Xb c <= ns_Xc (ns69_h c) x)
     ==> ns_bstress c n x = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `x:real^3`] NS_PF_RADIAL_XX_PPT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns_pf_sb_ppt (ns69_h c) n x`] NS_PF_BST_T_EDGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NS_PF_RADIAL_BSTRESS_EQ; DROP_VEC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_MUL_COMPONENT; VECTOR_2; VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* The difference is smooth on the open x-shell.                               *)
let NS_PF_BST_DIFF_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on (ns_pf_cov_xsh c) (\x. ns_bstress c n x - ns_beps (ns69_h c) n % ns_T0star c x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_XSH_OPEN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\x. ns_beps (ns69_h c) n %
                  (\y. drop(lift(inv(ns_qs (ns69_h c) y) rpow (&1 + ns69_h c))) %
                       ns_pf_bst_errv c (ns_pf_phase_wpt (ns69_h c) n y)) x` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_BST_DECOMP THEN
    MP_TAC(SPECL [`c:ns69ctx`; `y:real^3`] NS_PF_COV_XSH_FACTS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[NS_PF_COV_XSH_G_SMOOTH; NS_PF_BST_WERR_SMOOTH]]);;

let NS_PF_BST_WB_ARITH = prove
 (`!C e Z D S M. &0 <= C /\ &0 <= e /\ &0 <= Z /\ &0 <= D /\ &1 <= S
                 ==> C * e pow 2 * Z * D pow M <= C * e pow 2 * (S * D) pow M * Z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
  SUBGOAL_THEN `C * e pow 2 * (S pow M * D pow M) * Z = (C * e pow 2 * Z * D pow M) * S pow M /\
                C * e pow 2 * Z * D pow M = (C * e pow 2 * Z * D pow M) * &1`
  (CONJUNCTS_THEN (fun th -> GEN_REWRITE_TAC LAND_CONV [th] ORELSE GEN_REWRITE_TAC RAND_CONV [th])) THENL
   [CONJ_TAC THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[REAL_POW_LE];
    MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]]);;

let NS_PF_BST_FLATW_POS = prove
 (`!aa ab Xa Xb X. &0 <= ns_flatw aa ab Xa Xb X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_flatw] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_LE_REFL; REAL_EXP_POS_LE]);;

let NS_PF_BST_BS_GE1 = prove
 (`!n. 1 <= n ==> &1 <= ns_bS n`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let NS_PF_BST_CSHELL_XSH = prove
 (`!(c:ns69ctx) p. p IN ns_cshell c <=> fstcart p IN ns_pf_cov_xsh c`,
  REWRITE_TAC[ns_cshell; ns_shell; ns_pf_cov_xsh; IN_ELIM_THM]);;

(* The class-2 bound of the lifted difference on the shell.                    *)
let NS_PF_BST_DIFF_WB = prove
 (`!(c:ns69ctx) n0. ns69_fixed c /\ 4 <= n0
     ==> ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
                   (\n. ns_shelld c) (\n. ns_shellw c) (&2)
                   (\n p. ns_bstress c n (fstcart p) - ns_beps (ns69_h c) n % ns_T0star c (fstcart p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_XSH_OPEN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `l:num list` THEN REWRITE_TAC[NS_PF_CLASSES_DIM5] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dj")))
              o SPEC `LENGTH(l:num list)` o MATCH_MP NS_PF_BST_DIFF_JETS) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `M:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN REWRITE_TAC[NS_PF_BST_CSHELL_XSH] THEN DISCH_TAC THEN
  SUBGOAL_THEN `4 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `fstcart(p:real^(3,2)finite_sum)`] NS_PF_COV_XSH_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_Xa c`; `ns69_Xb c`; `ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))`]
         NS_PF_BST_DELTA_POS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_shellw c p * ns_beps (ns69_h c) n pow 2 /\ &1 <= ns_bS n /\ &0 <= C /\
                &0 <= ns_shelld c p`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_shellw; ns_shelld] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NS_PF_BST_FLATW_POS; REAL_LE_POW_2];
      MATCH_MP_TAC NS_PF_BST_BS_GE1 THEN ASM_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`\x. ns_bstress c n x - ns_beps (ns69_h c) n % ns_T0star c x`; `ns_pf_cov_xsh c`]
                    NS_PF_COV_FST_JETS)) THEN
  ASM_SIMP_TAC[NS_PF_BST_DIFF_SMOOTH] THEN DISCH_THEN(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RPOW_POW] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[NORM_0] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_MUL; REAL_LT_IMP_LE; REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
    REWRITE_TAC[ns_shellw; NS_PF_BST_FLATW_POS]] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `C * ns_beps (ns69_h c) n pow 2 *
              ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) (fstcart p)) *
              inv(ns_delta (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum)))) pow M` THEN
  CONJ_TAC THENL
   [REMOVE_THEN "dj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL] THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= 5) (l:num list)` THEN
    UNDISCH_TAC `ALL (\i. i <= 3) (l:num list)` THEN
    REWRITE_TAC[IMP_IMP; AND_ALL] THEN MATCH_MP_TAC MONO_ALL THEN ARITH_TAC;
    REWRITE_TAC[GSYM ns_shellw; GSYM ns_shelld] THEN MATCH_MP_TAC NS_PF_BST_WB_ARITH THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[ns_shellw; NS_PF_BST_FLATW_POS]]]);;

print_string "NS_PF_BSTRESS_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the three mean classes and NS_PF_BSTRESS_CLASSES.            *)
(*   T0star_k in M_0;  Sg_k - eps T0star_k in M_2;  Sg_k in M_1.             *)
(* ========================================================================= *)

let NS_PF_BST_LIFTED_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on (ns_cshell c)
           (\p. ns_bstress c n (fstcart p) - ns_beps (ns69_h c) n % ns_T0star c (fstcart p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. ns_bstress c n (fstcart p) - ns_beps (ns69_h c) n % ns_T0star c (fstcart p)) =
                (\x. ns_bstress c n x - ns_beps (ns69_h c) n % ns_T0star c x) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pf_cov_xsh c` THEN
  ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL; NS_PF_COV_XSH_OPEN; NS_PF_BST_DIFF_SMOOTH] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; NS_PF_BST_CSHELL_XSH];
    MATCH_MP_TAC NS_PF_CORE_SM_LINEAR THEN ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL; LINEAR_FSTCART]]);;

let NS_PF_BST_OFF_SHELL = prove
 (`!(c:ns69ctx) p. ns69_fixed c /\ p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c)
     ==> fstcart p IN ns_cdom (ns69_h c) /\
         (ns_Xc (ns69_h c) (fstcart p) <= ns69_Xa c \/ ns69_Xb c <= ns_Xc (ns69_h c) (fstcart p))`,
  REWRITE_TAC[ns_ldom; ns_cshell; ns_shell; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_PF_BST_T0_MCLS = prove
 (`!(c:ns69ctx) n0 k. ns69_fixed c /\ 4 <= n0
     ==> ns_mcls c n0 (&0) (\n p. lift(ns_T0star c (fstcart p)$k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_mcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH];
      REWRITE_TAC[ns_tshift; FSTCART_PASTECART];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_BST_OFF_SHELL) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `fstcart(p:real^(3,2)finite_sum)`] NS_PF_BST_T0STAR_OFF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VEC_COMPONENT; LIFT_NUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `\n:num. ns_ldom (ns69_h c)`;
                 `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`; `\n:num. ns_shellw c`; `&0`;
                 `\(j:num) (p:real^(3,2)finite_sum). ns_T0star c (fstcart p)`; `k:num`] NS_PF_COV_WB_COMPONENT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH] THEN COND_CASES_TAC THEN
    REWRITE_TAC[EMPTY_SUBSET; NS_PF_CLASSES_CSHELL_LDOM];
    MATCH_MP_TAC NS_PF_COV_T0STAR_WB THEN ASM_REWRITE_TAC[NS_PF_MEANFIX_BEPS_POS] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `p:real^(3,2)finite_sum`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_BST_BS_GE1 THEN ASM_ARITH_TAC]);;

let NS_PF_BST_DIFF_MCLS = prove
 (`!(c:ns69ctx) n0 k. ns69_fixed c /\ 4 <= n0 /\ (k = 1 \/ k = 2)
     ==> ns_mcls c n0 (&2)
           (\n p. lift(ns_bstress c n (fstcart p)$k - ns_beps (ns69_h c) n * ns_T0star c (fstcart p)$k))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_mcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`c:ns69ctx`; `n:num`] NS_PF_RADIAL_SG_ADM) THEN ASM_REWRITE_TAC[ns_pfrad_adm] THEN
        FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN SIMP_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH]];
      REWRITE_TAC[ns_tshift; FSTCART_PASTECART];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_BST_OFF_SHELL) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `fstcart(p:real^(3,2)finite_sum)`] NS_PF_BST_T0STAR_OFF) THEN
      MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `fstcart(p:real^(3,2)finite_sum)`] NS_PF_BST_SG_OFF) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      REWRITE_TAC[VEC_COMPONENT; REAL_MUL_RZERO; REAL_SUB_REFL; LIFT_NUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_cshell c else {}`; `\n:num. ns_cshell c`;
                 `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`; `\n:num. ns_shellw c`; `&2`;
                 `\n (p:real^(3,2)finite_sum). ns_bstress c n (fstcart p) - ns_beps (ns69_h c) n % ns_T0star c (fstcart p)`;
                 `k:num`] NS_PF_COV_WB_COMPONENT) THEN
  REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL; NS_PF_BST_LIFTED_SMOOTH] THEN COND_CASES_TAC THEN
    REWRITE_TAC[EMPTY_SUBSET; SUBSET_REFL];
    MATCH_MP_TAC NS_PF_BST_DIFF_WB THEN ASM_REWRITE_TAC[]]);;

let NS_PF_BST_SG_MCLS = prove
 (`!(c:ns69ctx) n0 k. ns69_fixed c /\ 4 <= n0 /\ (k = 1 \/ k = 2)
     ==> ns_mcls c n0 (&1) (\n p. lift(ns_bstress c n (fstcart p)$k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_BST_DIFF_MCLS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM CONJ_ASSOC]) THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
  EXISTS_TAC `\(n:num) (p:real^(3,2)finite_sum).
                    lift(ns_bstress c n (fstcart p)$k - ns_beps (ns69_h c) n * ns_T0star c (fstcart p)$k) +
                    lift(ns_beps (ns69_h c) n * ns_T0star c (fstcart p)$k)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&2` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `&0`; `\(n:num) (q:real^(3,2)finite_sum). ns_T0star c (fstcart q)$k`]
             NS_PF_MU_MCLS_LEPS) THEN
      ASM_SIMP_TAC[NS_PF_BST_T0_MCLS; REAL_ADD_LID]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC]);;

(* The base-stress classes NS_PF_BSTRESS_CLASSES.                            *)
let NS_PF_BSTRESS_CLASSES = prove
 (`!(c:ns69ctx) n0 k. ns69_fixed c /\ 4 <= n0 /\ (k = 1 \/ k = 2)
   ==> ns_mcls c n0 (&1) (\n p. lift(ns_bstress c n (fstcart p)$k)) /\
       ns_mcls c n0 (&2) (\n p. lift(ns_bstress c n (fstcart p)$k - ns_beps (ns69_h c) n * ns_T0star c (fstcart p)$k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_BST_SG_MCLS; MATCH_MP_TAC NS_PF_BST_DIFF_MCLS] THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_BSTRESS_F6_LOADED\n";;

