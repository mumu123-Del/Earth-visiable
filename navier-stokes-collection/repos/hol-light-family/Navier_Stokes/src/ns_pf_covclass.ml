(* ========================================================================= *)
(* Unit ns_pf_covclass: two class-calculus statements for the                *)
(* correction cycle.  NS_PF_VAMP_CUT: the velocity amplitudes (7.38) of cut  *)
(* wave potentials are cut, Z^2-periodic, smooth on the chart domain and     *)
(* chart-locally descending.  NS_PF_STATE_COV_CLASS: the wave covariances    *)
(* of a state lie in a mean class (a cross-band form of (6.31)).             *)
(*                                                                           *)
(* Fragment f0: powers of Jg and their inverses, the rectangle coordinates   *)
(* (uniqueness, deck invariance, local continuity, moves along v_r), the     *)
(* periodicity of the cut domain, the coordinate bounds on the cut domain.  *)
(* Several lemmas are adapted from the units ns_pf_cov and ns_pf_phase,      *)
(* renamed, as noted at each lemma.                                          *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_classes.ml";;
needs "src/ns_pf_labels.ml";;
needs "src/ns_pf_polar.ml";;
needs "src/ns_pf_stagebounds_l97.ml";;
(* The parts of unit ns_pf_state; only NS_PF_STATE_COV_IDENTITY             *)
(* (ns_pf_state_covid.ml) is used, in the last fragment.                    *)
needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_state_covid.ml";;
needs "src/ns_pf_state_res.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Powers of Jg and of its inverse.                                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_JIPOW_ADD = prove
 (`!m n (y:real^2). ns_Jipow (m + n) y = ns_Jipow m (ns_Jipow n y)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; ns_Jipow]);;

let NS_PF_COVCLASS_JPOW_JIPOW_LE = prove
 (`!d e (y:real^2). d <= e ==> ns_Jpow d (ns_Jipow e y) = ns_Jipow (e - d) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `e - d:num`; `y:real^2`] NS_PF_COVCLASS_JIPOW_ADD) THEN
  SUBGOAL_THEN `d + (e - d):num = e` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NS_PF_CLASSES_JPOW_JIPOW]);;

let NS_PF_COVCLASS_JPOW_JIPOW_GE = prove
 (`!d e (y:real^2). e <= d ==> ns_Jpow d (ns_Jipow e y) = ns_Jpow (d - e) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d - e:num`; `e:num`; `ns_Jipow e (y:real^2)`] NS_PF_CLASSES_JPOW_ADD) THEN
  SUBGOAL_THEN `(d - e) + e:num = d` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NS_PF_CLASSES_JPOW_JIPOW]);;

(* The torus element of order two, (1/2, 1/2) mod Z^2, at depth f >= 1.      *)
let NS_PF_COVCLASS_HALF_VEC = prove
 (`!f. 1 <= f
       ==> ns_Jipow f (ns_Jpow (f - 1) (vector[&0; &7]:real^2)) =
           vector[--(&1 / &2); &3 / &2]:real^2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `f = SUC(f - 1):num` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_Jipow; SUC_SUB1; NS_PF_SB_JIPOW_JPOW; ns_Jginv] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let NS_PF_COVCLASS_NOT_INTEGER_HALF = prove
 (`~(integer(--(&1 / &2)))`,
  REWRITE_TAC[integer; REAL_ABS_NEG] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `n:num` THEN
  DISJ_CASES_TAC(ARITH_RULE `n = 0 \/ 1 <= n`) THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Rectangle coordinates: deck invariance (exact, an equality of the         *)
(* selection predicates), uniqueness under the slot system.                  *)
(* Adapted from NS_PF_COV_RPAIR_DECK and NS_PF_COV_RPAIR_EQ (ns_pf_cov).     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_RPAIR_DECK = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) d.
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) d)
     ==> ns_rpair c g lab (H + d) = ns_rpair c g lab H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rpair] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `pr:real#real` THEN
  REWRITE_TAC[NS_PF_LABELS_JPOW_ADD] THEN
  ABBREV_TAC `b = ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) (d:real^2)` THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `k - b:real^2` THEN ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H + b =
                 ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + k` THEN VECTOR_ARITH_TAC;
    EXISTS_TAC `k + b:real^2` THEN ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + k` THEN VECTOR_ARITH_TAC]);;

let NS_PF_COVCLASS_RPAIR_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) a.
     ns_zvec a ==> ns_rpair c g lab (H + a) = ns_rpair c g lab H`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COVCLASS_RPAIR_DECK THEN
  MATCH_MP_TAC NS_PF_CLASSES_ZVEC_JPOW THEN ASM_REWRITE_TAC[]);;

let NS_PF_COVCLASS_VCOORD_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) a.
     ns_zvec a ==> ns_vcoord c g lab (H + a) = ns_vcoord c g lab H`,
  SIMP_TAC[ns_vcoord; NS_PF_COVCLASS_RPAIR_SHIFT]);;

let NS_PF_COVCLASS_RPAIR_EQ = prove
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
    TRY(MP_TAC(SPECL [`k:real^2`; `k':real^2`] NS_PF_CLASSES_ZVEC_ADD) THEN
        ASM_SIMP_TAC[] THEN NO_TAC) THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi % ns_vr + et % ns_vt + k` THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi' % ns_vr + et' % ns_vt + k'` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC VECTOR_ARITH;
    REAL_ARITH_TAC]);;

(* The coordinates of a point of the closed rectangle (radius r0).          *)
let NS_PF_COVCLASS_RPAIR_RECT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     ns_slot_system c g /\ H IN ns_rect c g (ns69g_r0 g) lab
     ==> abs(FST(ns_rpair c g lab H)) <= ns69g_r0 g /\
         abs(SND(ns_rpair c g lab H)) <= ns69g_r0 g /\
         ?k. ns_zvec k /\
             ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
             ns69g_cen g lab + FST(ns_rpair c g lab H) % ns_vr + SND(ns_rpair c g lab H) % ns_vt + k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                `xi:real`; `et:real`; `k:real^2`] NS_PF_COVCLASS_RPAIR_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST; SND] THEN
  EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[]);;

(* Moving along Jg^-d v_r shifts the first coordinate.                      *)
let NS_PF_COVCLASS_RPAIR_MOVE = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) t.
     ns_slot_system c g /\ H IN ns_rect c g (ns69g_r0 g) lab /\
     abs(FST(ns_rpair c g lab H) + t) < &2 * ns69g_r0 g
     ==> ns_rpair c g lab
           (H + ns_Jipow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                         (t % ns_vr)) =
         (FST(ns_rpair c g lab H) + t, SND(ns_rpair c g lab H))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`]
         NS_PF_COVCLASS_RPAIR_RECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COVCLASS_RPAIR_EQ THEN EXISTS_TAC `k:real^2` THEN
  ASM_REWRITE_TAC[NS_PF_LABELS_JPOW_ADD; NS_PF_CLASSES_JPOW_JIPOW] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; VECTOR_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates of the plane in the basis (v_r, v_t), and continuity of the  *)
(* rectangle coordinates on the open enlarged rectangle.  Adapted from      *)
(* NS_PF_COV_CACB, NS_PF_COV_CACB_BOUND and NS_PF_COV_ORECT_LOCAL           *)
(* (ns_pf_cov).                                                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_CACB = prove
 (`?ca cb:real^2->real.
     (!w. w = ca w % ns_vr + cb w % ns_vt) /\
     (!w. abs(ca w) <= abs(w$1) + abs(w$2) /\ abs(cb w) <= abs(w$1) + abs(w$2))`,
  EXISTS_TAC `\w:real^2. (w$1 - ns_bg * w$2) / (&1 + ns_bg pow 2)` THEN
  EXISTS_TAC `\w:real^2. (ns_bg * w$1 + w$2) / (&1 + ns_bg pow 2)` THEN
  MP_TAC NS_PF_LABELS_BG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &1 + ns_bg pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                             VECTOR_MUL_COMPONENT; ns_vr; ns_vt; VECTOR_2] THEN
    SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[REAL_ABS_DIV] THEN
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

let NS_PF_COVCLASS_RPAIR_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2) e.
     ns_slot_system c g /\ H0 IN ns_orect c g (&2 * ns69g_r0 g) lab /\ &0 < e
     ==> ?d. &0 < d /\
             !y. norm(y - H0) < d
                 ==> y IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                     abs(FST(ns_rpair c g lab y) - FST(ns_rpair c g lab H0)) < e /\
                     abs(SND(ns_rpair c g lab y) - SND(ns_rpair c g lab H0)) < e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `xi0:real` (X_CHOOSE_THEN `et0:real` (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC)))
    ASSUME_TAC)) THEN
  X_CHOOSE_THEN `ca:real^2->real` (X_CHOOSE_THEN `cb:real^2->real`
    (CONJUNCTS_THEN2 (LABEL_TAC "dec") (LABEL_TAC "bd"))) NS_PF_COVCLASS_CACB THEN
  ABBREV_TAC `m = min (&2 * ns69g_r0 g - max (abs xi0) (abs et0)) e` THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * &6 pow d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H0:real^2`;
                `xi0:real`; `et0:real`; `k:real^2`] NS_PF_COVCLASS_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST; SND] THEN
  EXISTS_TAC `m / (&2 * &6 pow d)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  ABBREV_TAC `w = ns_Jpow d (y - H0:real^2)` THEN
  SUBGOAL_THEN `abs((ca:real^2->real) w) < m /\ abs((cb:real^2->real) w) < m` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((w:real^2)$1) <= &6 pow d * norm(y - H0:real^2) /\
                  abs((w:real^2)$2) <= &6 pow d * norm(y - H0:real^2)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC NS_PF_LABELS_JPOW_BOUND THEN
      REWRITE_TAC[COMPONENT_LE_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * &6 pow d * norm(y - H0:real^2) < m` ASSUME_TAC THENL
     [UNDISCH_TAC `norm(y - H0:real^2) < m / (&2 * &6 pow d)` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "bd" (MP_TAC o SPEC `w:real^2`) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jpow d y = ns69g_cen g lab + (xi0 + (ca:real^2->real) w) % ns_vr +
                              (et0 + (cb:real^2->real) w) % ns_vt + k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `y:real^2 = H0 + (y - H0)` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NS_PF_LABELS_JPOW_ADD] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "dec" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SPEC `w:real^2` th]) THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(xi0 + (ca:real^2->real) w) < &2 * ns69g_r0 g /\
                abs(et0 + (cb:real^2->real) w) < &2 * ns69g_r0 g`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`xi0 + (ca:real^2->real) w`; `et0 + (cb:real^2->real) w`; `k:real^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `y:real^2`;
                `xi0 + (ca:real^2->real) w`; `et0 + (cb:real^2->real) w`; `k:real^2`]
         NS_PF_COVCLASS_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST; SND] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_COVCLASS_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: the setup facts; periodicity and relative closedness of the  *)
(* cut domain; coordinate bounds on it; vanishing of a cut amplitude near    *)
(* the chart points off it; strictness of the first coordinate at nonzero    *)
(* points; the order-two obstruction (a cut amplitude is not nonzero at p    *)
(* and at p + w when Jg^d w = (-1/2, 3/2), d = ilev l - clev l).             *)
(* ========================================================================= *)

let NS_PF_COVCLASS_SETUP_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns69_fixed c /\ ns_slot_system c g /\ &0 < ns69g_r0 g /\
         &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ ns69_h c < &1 / &2 /\ 4 <= ns69g_n0 g /\
         (!s. ~(ns69g_chig g s = &0) ==> abs s < ns69g_r0 g) /\
         (!s. ~(ns69g_psi g s = &0) ==> abs(s - &1 / &2) < &1 / &3) /\
         ns_slow_partition (ns69g_sm g) /\ ns_dyadic_profile (ns69g_chi g) /\
         &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup; ns_geo_base] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Periodicity of the label domains (adapted from NS_PF_COV_RECT_SHIFT_IFF   *)
(* and NS_PF_COV_OMCUT_SHIFT of ns_pf_cov).                                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_RECT_SHIFT_IFF = prove
 (`!(c:ns69ctx) (g:ns69geo) w lab (H:real^2) a.
     ns_zvec a ==> (H + a IN ns_rect c g w lab <=> H IN ns_rect c g w lab)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `H:real^2 = (H + a) - a` SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[NS_PF_CLASSES_RECT_SHIFT];
    ASM_MESON_TAC[NS_PF_CLASSES_RECT_SHIFT]]);;

let NS_PF_COVCLASS_OMCUT_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (p:real^(3,2)finite_sum) a.
     ns_zvec a ==> (ns_tshift a p IN ns_Omcut c g lab <=> p IN ns_Omcut c g lab)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; ns_ldom; IN_ELIM_THM; ns_tshift;
              FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_SIMP_TAC[NS_PF_COVCLASS_RECT_SHIFT_IFF; NS_PF_COVCLASS_RPAIR_SHIFT;
               NS_PF_COVCLASS_VCOORD_SHIFT]);;

(* A nonzero point of a cut amplitude lies in the cut domain itself.        *)
let NS_PF_COVCLASS_CUT_OMCUT = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab q.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\ ~(a lab q = vec 0)
     ==> q IN ns_Omcut c g lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cut") (K ALL_TAC)))
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REMOVE_THEN "cut" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `q:real^(3,2)finite_sum` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_CASES_TAC `(q:real^(3,2)finite_sum) IN ns_Omcut c g lab` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_PF_COVCLASS_OMCUT_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* Coordinate bounds on the cut domain.                                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_CLOSURE_SUPP = prove
 (`!(f:real->real) lo hi v.
     (!s. ~(f s = &0) ==> lo <= s /\ s <= hi) /\
     lift v IN closure (IMAGE lift {s | ~(f s = &0)})
     ==> lo <= v /\ v <= hi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `closure (IMAGE lift {s | ~((f:real->real) s = &0)}) SUBSET interval[lift lo,lift hi]`
  MP_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN
    REWRITE_TAC[CLOSED_INTERVAL; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `lift v`) THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP]]);;

let NS_PF_COVCLASS_VCOORD_RATIO = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     &0 < ns69g_r0 g
     ==> ns_vcoord c g lab H / ns_Ls c g lab =
         (SND(ns_rpair c g lab H) + ns69g_r0 g) / (&2 * ns69g_r0 g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_vcoord; ns_Ls] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_CBAND_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ns69g_r0 g = &0) /\ ~(ns_cband (ns69_h c) (ns_lband lab) = &0)` MP_TAC THENL
   [CONJ_TAC THEN ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

let NS_PF_COVCLASS_OMCUT_COORDS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab q.
     ns69_setup c g us /\ q IN ns_Omcut c g lab
     ==> q IN ns_ldom (ns69_h c) /\ sndcart q IN ns_rect c g (ns69g_r0 g) lab /\
         fstcart q IN ns_Kstar c g lab /\
         ns69_Xa c <= ns_Xc (ns69_h c) (fstcart q) /\ ns_Xc (ns69_h c) (fstcart q) <= ns69_Xb c /\
         abs(FST(ns_rpair c g lab (sndcart q))) <= ns69g_r0 g /\
         abs(SND(ns_rpair c g lab (sndcart q))) <= &2 / &3 * ns69g_r0 g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) MP_TAC) THEN
  REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `--(ns69g_r0 g) <= FST(ns_rpair c g lab (sndcart(q:real^(3,2)finite_sum))) /\
                FST(ns_rpair c g lab (sndcart q)) <= ns69g_r0 g` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COVCLASS_CLOSURE_SUPP THEN EXISTS_TAC `ns69g_chig g` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REAL_ARITH `abs s < r ==> --r <= s /\ s <= r`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &6 <= ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum)) / ns_Ls c g lab /\
                ns_vcoord c g lab (sndcart q) / ns_Ls c g lab <= &5 / &6` MP_TAC THENL
   [MATCH_MP_TAC NS_PF_COVCLASS_CLOSURE_SUPP THEN EXISTS_TAC `ns69g_psi g` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[REAL_ARITH `abs(s - &1 / &2) < &1 / &3 ==> &1 / &6 <= s /\ s <= &5 / &6`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_COVCLASS_VCOORD_RATIO] THEN
  SUBGOAL_THEN `&0 < &2 * ns69g_r0 g` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_COVCLASS_CUT_COORDS = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab q.
     ns69_setup c g us /\ ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\ ~(a lab q = vec 0)
     ==> q IN ns_Omcut c g lab /\ q IN ns_ldom (ns69_h c) /\
         sndcart q IN ns_rect c g (ns69g_r0 g) lab /\ fstcart q IN ns_Kstar c g lab /\
         ns69_Xa c <= ns_Xc (ns69_h c) (fstcart q) /\ ns_Xc (ns69_h c) (fstcart q) <= ns69_Xb c /\
         abs(FST(ns_rpair c g lab (sndcart q))) <= ns69g_r0 g /\
         abs(SND(ns_rpair c g lab (sndcart q))) <= &2 / &3 * ns69g_r0 g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:real^(3,2)finite_sum) IN ns_Omcut c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COVCLASS_CUT_OMCUT THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                          `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COVCLASS_OMCUT_COORDS THEN
  EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the rectangle coordinates (from NS_PF_COVCLASS_RPAIR_CONT). *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_ORECT_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g ==> open (ns_orect c g (&2 * ns69g_r0 g) lab)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  X_GEN_TAC `H0:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H0:real^2`; `&1`]
         NS_PF_COVCLASS_RPAIR_CONT) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2`) THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; SIMP_TAC[]]);;

(* Adapted from NS_PF_COV_OPEN_SNDCART (ns_pf_cov).                          *)
let NS_PF_COVCLASS_OPEN_SNDCART = prove
 (`!u:real^2->bool. open u ==> open {p:real^(3,2)finite_sum | sndcart p IN u}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{p:real^(3,2)finite_sum | sndcart p IN u} = (:real^3) PCROSS u` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; PCROSS; IN_UNIV] THEN
    MESON_TAC[PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
    ASM_SIMP_TAC[OPEN_PCROSS; OPEN_UNIV]]);;

let NS_PF_COVCLASS_RPAIR_CONTINUOUS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g
     ==> (\q:real^(3,2)finite_sum. lift(FST(ns_rpair c g lab (sndcart q)))) continuous_on
           {q | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab} /\
         (\q:real^(3,2)finite_sum. lift(SND(ns_rpair c g lab (sndcart q)))) continuous_on
           {q | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `open {q:real^(3,2)finite_sum | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COVCLASS_OPEN_SNDCART THEN ASM_SIMP_TAC[NS_PF_COVCLASS_ORECT_OPEN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT] THEN
  REWRITE_TAC[IN_ELIM_THM; continuous_at; DIST_LIFT] THEN
  CONJ_TAC THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `sndcart(p:real^(3,2)finite_sum)`; `e:real`] NS_PF_COVCLASS_RPAIR_CONT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN
  (ANTS_TAC THENL
    [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `dist(q:real^(3,2)finite_sum,p)` THEN
     ASM_REWRITE_TAC[dist] THEN REWRITE_TAC[GSYM SNDCART_SUB; NORM_SNDCART];
     SIMP_TAC[]]));;

let NS_PF_COVCLASS_VCOORD_CONTINUOUS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g
     ==> (\q:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)) continuous_on
           {q | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\q:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart q) / ns_Ls c g lab)) =
    (\q. (inv(ns_cband (ns69_h c) (ns_lband lab)) * inv(ns_Ls c g lab)) %
         (lift(SND(ns_rpair c g lab (sndcart q))) + lift(ns69g_r0 g)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_vcoord; GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ; real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
  REWRITE_TAC[CONTINUOUS_ON_CONST] THEN ASM_SIMP_TAC[NS_PF_COVCLASS_RPAIR_CONTINUOUS]);;

(* ------------------------------------------------------------------------- *)
(* A cut amplitude vanishes near every chart point off the cut domain.       *)
(* Adapted from NS_PF_COV_CUT_ZERO_NEAR (ns_pf_cov).                         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_CUT_ZERO_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p.
     ns69_setup c g us /\ ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\
     p IN ns_ldom (ns69_h c) /\ ~(p IN ns_Omcut c g lab)
     ==> ?V. open V /\ p IN V /\ (!q. q IN V ==> a lab q = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  SUBGOAL_THEN `!q. ~(q IN ns_Omcut c g lab)
                    ==> (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab q = vec 0`
  (LABEL_TAC "zoff") THENL
   [X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((q:real^(3,2)finite_sum) IN ns_Omcut c g lab)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_COVCLASS_CUT_OMCUT THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                          `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`] THEN
    ASM_REWRITE_TAC[];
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
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; NS_PF_COVCLASS_OPEN_SNDCART; NS_PF_COVCLASS_ORECT_OPEN];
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
      ASM_SIMP_TAC[NS_PF_COVCLASS_RPAIR_CONTINUOUS] THEN EXPAND_TAC "W" THEN SET_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
      ASM_SIMP_TAC[NS_PF_COVCLASS_VCOORD_CONTINUOUS] THEN EXPAND_TAC "W" THEN SET_TAC[]];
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

print_string "NS_PF_COVCLASS_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: strictness of the first rectangle coordinate at the nonzero  *)
(* points of a cut amplitude; the order-two obstruction; closure rules for   *)
(* the chart-local descent ns_cdesc (sums, scalars, bilinear maps, functions *)
(* of the slow point, partial derivatives, torus directions, chart          *)
(* operators, the curl remainder) and the periodicity of the curl remainder. *)
(* ========================================================================= *)

let NS_PF_COVCLASS_CUT_STRICT = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p.
     ns69_setup c g us /\ ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\ ~(a lab p = vec 0)
     ==> abs(FST(ns_rpair c g lab (sndcart p))) < ns69g_r0 g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COVCLASS_CUT_COORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab continuous (at p)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab continuous_on
                  ns_ldom (ns69_h c)` MP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      UNDISCH_TAC `ns_wcls_cut c g P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)` THEN
      REWRITE_TAC[ns_wcls_cut] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?del. &0 < del /\
                      !q. dist(q,p) < del
                          ==> ~((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab q = vec 0)`
  (X_CHOOSE_THEN `del:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "near"))) THENL
   [UNDISCH_TAC `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab continuous (at p)` THEN
    REWRITE_TAC[continuous_at] THEN
    DISCH_THEN(MP_TAC o SPEC `norm((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p)`) THEN
    ASM_REWRITE_TAC[NORM_POS_LT] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `del:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(b ==> ~a) ==> a ==> ~b`) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[DIST_0; REAL_LT_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `a0 = FST(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs a0 = ns69g_r0 g` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `nv = norm(ns_Jipow d ns_vr)` THEN
  SUBGOAL_THEN `&0 <= nv` ASSUME_TAC THENL [EXPAND_TAC "nv" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  ABBREV_TAC `tau = min (ns69g_r0 g / &2) (del / (&2 * (&1 + nv)))` THEN
  SUBGOAL_THEN `&0 < tau /\ tau <= ns69g_r0 g / &2 /\ tau * nv < del` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &2 * (&1 + nv)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < del / (&2 * (&1 + nv))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `tau * (&2 * (&1 + nv)) <= del` ASSUME_TAC THENL
     [SUBGOAL_THEN `tau <= del / (&2 * (&1 + nv))` MP_TAC THENL
       [EXPAND_TAC "tau" THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < tau` ASSUME_TAC THENL
     [EXPAND_TAC "tau" THEN REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= tau * nv` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [EXPAND_TAC "tau" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `tau * (&2 * (&1 + nv)) <= del` THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?t. abs t = tau /\ abs(a0 + t) = ns69g_r0 g + tau` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `&0 <= a0` THENL [EXISTS_TAC `tau:real`; EXISTS_TAC `--tau`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `q = ns_tshift (ns_Jipow d (t % ns_vr)) (p:real^(3,2)finite_sum)` THEN
  SUBGOAL_THEN `dist(q:real^(3,2)finite_sum,p) < del` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD; dist; VECTOR_ARITH `(p + x) - p:real^N = x`] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `norm(vec 0:real^3) + norm(ns_Jipow d (t % ns_vr))` THEN
    REWRITE_TAC[NORM_PASTECART_LE; NORM_0; REAL_ADD_LID] THEN
    SUBGOAL_THEN `ns_Jipow d (t % ns_vr) = t % ns_Jipow d ns_vr` SUBST1_TAC THENL
     [MATCH_MP_TAC LINEAR_CMUL THEN REWRITE_TAC[NS_PF_POLAR_JIPOW_LINEAR]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NORM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab q = vec 0)` ASSUME_TAC THENL
   [USE_THEN "near" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_COVCLASS_CUT_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `sndcart(q:real^(3,2)finite_sum) = sndcart(p:real^(3,2)finite_sum) + ns_Jipow d (t % ns_vr)`
  SUBST1_TAC THENL [EXPAND_TAC "q" THEN REWRITE_TAC[ns_tshift; SNDCART_PASTECART]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `sndcart(p:real^(3,2)finite_sum)`; `t:real`] NS_PF_COVCLASS_RPAIR_MOVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

(* The order-two obstruction.                                                *)
let NS_PF_COVCLASS_HALF_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab p w.
     ns69_setup c g us /\ ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\
     ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) w =
     vector[--(&1 / &2); &3 / &2] /\
     ~(a lab p = vec 0)
     ==> a lab (ns_tshift w p) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COVCLASS_CUT_COORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COVCLASS_CUT_STRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `lab:num#(int#int#int)#bool`; `ns_tshift w (p:real^(3,2)finite_sum)`]
         NS_PF_COVCLASS_CUT_COORDS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_tshift; SNDCART_PASTECART] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `lab:num#(int#int#int)#bool`; `ns_tshift w (p:real^(3,2)finite_sum)`]
         NS_PF_COVCLASS_CUT_STRICT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_tshift; SNDCART_PASTECART] THEN DISCH_TAC THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(p:real^(3,2)finite_sum)`]
         NS_PF_COVCLASS_RPAIR_RECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `sndcart(p:real^(3,2)finite_sum) + w`] NS_PF_COVCLASS_RPAIR_RECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k':real^2` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  ABBREV_TAC `a0 = FST(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN
  ABBREV_TAC `b0 = SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN
  ABBREV_TAC `a1 = FST(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum) + w))` THEN
  ABBREV_TAC `b1 = SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum) + w))` THEN
  SUBGOAL_THEN `(a1 - a0) % ns_vr + (b1 - b0) % ns_vt = vector[--(&1 / &2); &3 / &2] + k - k':real^2`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_Jpow d (sndcart(p:real^(3,2)finite_sum) + w) =
                 ns69g_cen g lab + a1 % ns_vr + b1 % ns_vt + k'` THEN
    REWRITE_TAC[NS_PF_LABELS_JPOW_ADD] THEN ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN
  DISCH_THEN(MP_TAC o SPECL [`&2 * (a1 - a0)`; `&2 * (b1 - b0)`;
                             `vector[--(&1); &3] + &2 % (k - k'):real^2`] o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `ns_zvec k` THEN UNDISCH_TAC `ns_zvec k'` THEN
      REWRITE_TAC[ns_zvec; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
      SIMP_TAC[INTEGER_CLOSED];
      UNDISCH_TAC `(a1 - a0) % ns_vr + (b1 - b0) % ns_vt = vector[--(&1 / &2); &3 / &2] + k - k':real^2` THEN
      SUBGOAL_THEN `vector[--(&1); &3]:real^2 = &2 % vector[--(&1 / &2); &3 / &2]` SUBST1_TAC THENL
       [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        ALL_TAC] THEN
      VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `vector[--(&1 / &2); &3 / &2]:real^2 = k' - k` ASSUME_TAC THENL
   [UNDISCH_TAC `(a1 - a0) % ns_vr + (b1 - b0) % ns_vt = vector[--(&1 / &2); &3 / &2] + k - k':real^2` THEN
    SUBGOAL_THEN `a1 - a0 = &0 /\ b1 - b0 = &0` (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC NS_PF_COVCLASS_NOT_INTEGER_HALF THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `--(&1 / &2) = (vector[--(&1 / &2); &3 / &2]:real^2)$1` SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  ASM_REWRITE_TAC[VECTOR_SUB_COMPONENT] THEN
  UNDISCH_TAC `ns_zvec k` THEN UNDISCH_TAC `ns_zvec k'` THEN REWRITE_TAC[ns_zvec] THEN
  SIMP_TAC[INTEGER_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Closure rules for the chart-local descent.  The open-set lemmas are      *)
(* adapted from NS_PF_COV_CHART_UNCHART, NS_PF_COV_CDESC_OPEN,              *)
(* NS_PF_COV_PARTIAL_SHIFT_INV, NS_PF_COV_CDESC_PARTIAL (ns_pf_cov).         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_FST_TSHIFT = prove
 (`!a (p:real^(3,2)finite_sum). fstcart(ns_tshift a p) = fstcart p`,
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART]);;

let NS_PF_COVCLASS_CDESC_ADD = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N) f'.
     ns_cdesc c lab f /\ ns_cdesc c lab f' ==> ns_cdesc c lab (\p. f p + f' p)`,
  REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[]);;

let NS_PF_COVCLASS_CDESC_CMUL = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N) k.
     ns_cdesc c lab f ==> ns_cdesc c lab (\p. k % f p)`,
  REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[]);;

let NS_PF_COVCLASS_CDESC_BILINEAR = prove
 (`!(c:ns69ctx) lab (h:real^P->real^Q->real^R) (f:real^(3,2)finite_sum->real^P)
    (g:real^(3,2)finite_sum->real^Q).
     ns_cdesc c lab f /\ ns_cdesc c lab g ==> ns_cdesc c lab (\p. h (f p) (g p))`,
  REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[]);;

let NS_PF_COVCLASS_CDESC_FST = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N).
     (!p q. fstcart p = fstcart q ==> f p = f q) ==> ns_cdesc c lab f`,
  REWRITE_TAC[ns_cdesc; ns_tshift] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART]);;

let NS_PF_COVCLASS_CHART_UNCHART = prove
 (`!h n l (x:real^3).
     ns_chart h n (ns_unchart h l x) =
     vector[(sqrt(ns_bQ l) / sqrt(ns_bQ n)) * x$1;
            (ns_bQ l rpow ns_dexp h / ns_bQ n rpow ns_dexp h) * x$2;
            (ns_bQ l / ns_bQ n) * x$3]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_chart; ns_unchart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; real_div] THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

let NS_PF_COVCLASS_CDESC_OPEN = prove
 (`!(c:ns69ctx) n l.
     ns69_fixed c
     ==> open {q:real^(3,2)finite_sum |
                 ns_chart (ns69_h c) n (ns_unchart (ns69_h c) l (fstcart q)) IN ns_cdom (ns69_h c)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_COVCLASS_CHART_UNCHART] THEN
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

let NS_PF_COVCLASS_PARTIAL_SHIFT_INV = prove
 (`!(f:real^(3,2)finite_sum->real^N) d A p i.
     open A /\ p IN A /\ (!q. q IN A ==> f (ns_tshift d q) = f q)
     ==> partial_derivative i f (ns_tshift d p) = partial_derivative i f p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD; NS_PF_CLASSES_TRANSLATE_PARTIAL] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `A:real^(3,2)finite_sum->bool` THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[NS_PF_CLASSES_TSHIFT_ADD]) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_COVCLASS_CDESC_PARTIAL = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N) i.
     ns69_fixed c /\ ns_cdesc c lab f ==> ns_cdesc c lab (partial_derivative i f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cdesc] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COVCLASS_PARTIAL_SHIFT_INV THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum |
                 ns_chart (ns69_h c) n (ns_unchart (ns69_h c) (ns_lband lab) (fstcart q)) IN
                 ns_cdom (ns69_h c)}` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; NS_PF_COVCLASS_CDESC_OPEN]);;

let NS_PF_COVCLASS_CDESC_TDIR = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->real^N) v.
     ns69_fixed c /\ ns_cdesc c lab f ==> ns_cdesc c lab (ns_tdir v f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cdesc c lab (partial_derivative 4 (f:real^(3,2)finite_sum->real^N)) /\
                ns_cdesc c lab (partial_derivative 5 f)` MP_TAC THENL
   [ASM_SIMP_TAC[NS_PF_COVCLASS_CDESC_PARTIAL]; ALL_TAC] THEN
  REWRITE_TAC[ns_cdesc; ns_tdir] THEN SIMP_TAC[]);;

let NS_PF_COVCLASS_CDESC_COPS = prove
 (`!(c:ns69ctx) lab h n (f:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ ns_cdesc c lab f
     ==> ns_cdesc c lab (\p. ns_cop_z h n f p) /\ ns_cdesc c lab (\p. ns_cop_r h n f p) /\
         ns_cdesc c lab (\p. inv(fstcart p$1) % f p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ns_cdesc c lab (partial_derivative i (f:real^(3,2)finite_sum->real^N))` MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COVCLASS_CDESC_PARTIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_cdesc c lab (f:real^(3,2)finite_sum->real^N)` THEN
  REWRITE_TAC[ns_cdesc; ns_cop_z; ns_cop_r; ns_tdir; NS_PF_COVCLASS_FST_TSHIFT] THEN
  SIMP_TAC[]);;

let NS_PF_COVCLASS_CDESC_CURLREM = prove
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
    ASM_SIMP_TAC[NS_PF_COVCLASS_CDESC_COPS];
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
  ASM_SIMP_TAC[ns_curlrem; NS_PF_CLASSES_TSHIFT_LDOM; NS_PF_COVCLASS_FST_TSHIFT; ARITH]);;

(* Periodicity of the chart operators and of the curl remainder.             *)
let NS_PF_COVCLASS_CURLREM_ZPER = prove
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
    SUBGOAL_THEN `!i. ns_zper (partial_derivative i ((C:num->real^(3,2)finite_sum->complex) k))`
    MP_TAC THENL [GEN_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_ZPER_PARTIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ns_zper ((C:num->real^(3,2)finite_sum->complex) k)` THEN
    REWRITE_TAC[ns_zper; ns_cop_z; ns_cop_r; ns_tdir; NS_PF_COVCLASS_FST_TSHIFT] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_curlrem; NS_PF_CLASSES_TSHIFT_LDOM; NS_PF_COVCLASS_FST_TSHIFT; ARITH]);;

print_string "NS_PF_COVCLASS_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: NS_PF_VAMP_CUT.  The velocity amplitude (7.38)              *)
(*   a = i k m (n x C) + r(C)                                               *)
(* of cut potentials C inherits from them: vanishing off the cut domain      *)
(* (the potentials vanish near such chart points), smoothness on the chart  *)
(* domain (from smoothness on E+ and vanishing off E), Z^2-periodicity      *)
(* (the pulse coordinate is periodic) and the chart-local descent.  For the *)
(* descent, the shift s = Jg^-(clev n - clev l) k is an integer shift at     *)
(* the label level d = ilev l - clev l when clev n - clev l <= d; otherwise  *)
(* (junk levels: ilev 0, and ilev 3 for small h) the potentials vanish at    *)
(* every point of chart n by the order-two obstruction.                      *)
(* ========================================================================= *)

let NS_PF_COVCLASS_PARTIAL_ZERO_NEAR = prove
 (`!(f:real^M->real^N) V p i.
     open V /\ p IN V /\ (!q. q IN V ==> f q = vec 0)
     ==> partial_derivative i f p = vec 0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `partial_derivative i (\q:real^M. vec 0:real^N) p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^M->bool` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]);;

let NS_PF_COVCLASS_CCROSS_CONG = prove
 (`!(n:real^3) n' (t:num->complex) t' i.
     t 1 = t' 1 /\ t 2 = t' 2 /\ t 3 = t' 3 /\
     (n = n' \/ (t 1 = Cx(&0) /\ t 2 = Cx(&0) /\ t 3 = Cx(&0)))
     ==> ns_ccross n t i = ns_ccross n' t' i`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [ASM_REWRITE_TAC[ns_ccross];
    FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    REWRITE_TAC[ns_ccross] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
             can (find_term (fun t -> t = `t':num->complex`)) (concl th)))) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL]]);;

let NS_PF_COVCLASS_CURLREM_ZERO = prove
 (`!h n (C:num->real^(3,2)finite_sum->complex) i p.
     (!k. 1 <= k /\ k <= 3 ==> C k p = Cx(&0) /\ (!j. partial_derivative j (C k) p = vec 0))
     ==> ns_curlrem h n C i p = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_curlrem; ns_cop_z; ns_cop_r; ns_tdir] THEN
  ASM_SIMP_TAC[ARITH] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO; VECTOR_ADD_LID; VECTOR_ADD_RID;
              VECTOR_NEG_0; VECTOR_SUB_REFL; COND_ID]);;

(* ------------------------------------------------------------------------- *)
(* Vanishing off the cut domain.                                             *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_VAMP_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us P0 beta
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) i lab p.
     ns69_setup c g us /\ lab IN ns_labels c g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P0 beta (\lab. wpot lab m k)) /\
     ~(p IN ns_Omcut c g lab)
     ==> ns_vamp c g us wpot lab m i p = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "wc") ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3 ==> (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k p = Cx(&0)`
  (LABEL_TAC "w0") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_Omcut c g lab)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P0:num#(int#int#int)#bool->real->real`; `beta:real`;
                   `\lab:num#(int#int#int)#bool. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COVCLASS_CUT_OMCUT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_curlrem (ns69_h c) (ns_lband lab)
                  (\k. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k) i p = Cx(&0)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THENL
     [ALL_TAC; ASM_REWRITE_TAC[ns_curlrem]] THEN
    MATCH_MP_TAC NS_PF_COVCLASS_CURLREM_ZERO THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P0:num#(int#int#int)#bool->real->real`;
                   `beta:real`;
                   `\lab:num#(int#int#int)#bool. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COVCLASS_CUT_ZERO_NEAR) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NS_PF_COVCLASS_PARTIAL_ZERO_NEAR THEN
    EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_vamp] THEN
  SUBGOAL_THEN `!(n:real^3). ns_ccross n
                   (\k. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k p) i =
                 ns_ccross n (\k. Cx(&0)) i`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COVCLASS_CCROSS_CONG THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[ns_ccross; COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL; COND_ID; COMPLEX_ADD_RID;
              COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* Z^2-periodicity.                                                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_VAMP_ZPER = prove
 (`!(c:ns69ctx) (g:ns69geo) us P0 beta
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) i lab.
     lab IN ns_labels c g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P0 beta (\lab. wpot lab m k))
     ==> ns_zper (ns_vamp c g us wpot lab m i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wc")) THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> ns_zper ((wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k)`
  (LABEL_TAC "zp") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "wc" (MP_TAC o C MATCH_MP (ASSUME `1 <= k /\ k <= 3`)) THEN
    REWRITE_TAC[ns_wcls_cut] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_zper (ns_curlrem (ns69_h c) (ns_lband lab)
                  (\k. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k) i)`
  MP_TAC THENL
   [MATCH_MP_TAC NS_PF_COVCLASS_CURLREM_ZPER THEN BETA_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_zper; ns_vamp] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_PF_COVCLASS_CCROSS_CONG THEN
  REWRITE_TAC[NS_PF_COVCLASS_FST_TSHIFT; ns_tshift; SNDCART_PASTECART] THEN
  ASM_SIMP_TAC[NS_PF_COVCLASS_VCOORD_SHIFT] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k
                          (pastecart (fstcart p) (sndcart p + a)) = wpot lab m k p`
  (fun th -> SIMP_TAC[th; ARITH]) THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  USE_THEN "zp" (MP_TAC o C MATCH_MP (ASSUME `1 <= k /\ k <= 3`)) THEN
  REWRITE_TAC[ns_zper; ns_tshift] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness on the chart domain.                                           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_SMOOTH_FROM_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (f:real^(3,2)finite_sum->real^N).
     ns69_setup c g us /\ smooth_map_on (ns_Edom c g lab) f /\
     (!p. p IN ns_ldom (ns69_h c) /\ ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab) ==> f p = vec 0)
     ==> smooth_map_on (ns_ldom (ns69_h c)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `sndcart(x:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THENL
   [MAP_EVERY EXISTS_TAC [`ns_Edom c g lab`; `f:real^(3,2)finite_sum->real^N`] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[NS_PF_CLASSES_RECT_ORECT; SUBSET];
      REWRITE_TAC[ns_Edom; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ns_ldom (ns69_h c) INTER {q:real^(3,2)finite_sum | sndcart q IN ((:real^2) DIFF ns_rect c g (ns69g_r0 g) lab)}`;
    `\q:real^(3,2)finite_sum. vec 0:real^N`] THEN
  REWRITE_TAC[SMOOTH_MAP_ON_CONST; INTER_SUBSET] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_COVCLASS_OPEN_SNDCART THEN
    REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Chart-local descent.                                                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_VAMP_CDESC = prove
 (`!(c:ns69ctx) (g:ns69geo) us P0 beta
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) i lab.
     ns69_setup c g us /\ lab IN ns_labels c g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P0 beta (\lab. wpot lab m k))
     ==> ns_cdesc c lab (ns_vamp c g us wpot lab m i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wc"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> ns_cdesc c lab ((wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k)`
  (LABEL_TAC "cdw") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "wc" (MP_TAC o C MATCH_MP (ASSUME `1 <= k /\ k <= 3`)) THEN
    REWRITE_TAC[ns_wcls_cut] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_cdesc c lab (ns_curlrem (ns69_h c) (ns_lband lab)
                  (\k. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k) i)`
  MP_TAC THENL
   [MATCH_MP_TAC NS_PF_COVCLASS_CDESC_CURLREM THEN BETA_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_cdesc] THEN DISCH_THEN(LABEL_TAC "rem") THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
  REMOVE_THEN "rem" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!k'. 1 <= k' /\ k' <= 3
         ==> (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k'
               (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) =
             wpot lab m k' p`
  (LABEL_TAC "ws") THENL
   [X_GEN_TAC `k':num` THEN DISCH_TAC THEN
    USE_THEN "cdw" (MP_TAC o C MATCH_MP (ASSUME `1 <= k' /\ k' <= 3`)) THEN
    REWRITE_TAC[ns_cdesc] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_vamp] THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_PF_COVCLASS_CCROSS_CONG THEN BETA_TAC THEN
  USE_THEN "ws" (fun th -> SIMP_TAC[th; ARITH]) THEN
  REWRITE_TAC[NS_PF_COVCLASS_FST_TSHIFT; ns_tshift; SNDCART_PASTECART] THEN
  ABBREV_TAC `e = ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  ASM_CASES_TAC `e <= d:num` THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum) + ns_Jipow e k) =
                  ns_rpair c g lab (sndcart p)` (fun th -> REWRITE_TAC[ns_vcoord; th]) THEN
    MATCH_MP_TAC NS_PF_COVCLASS_RPAIR_DECK THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NS_PF_COVCLASS_JPOW_JIPOW_GE] THEN
    MATCH_MP_TAC NS_PF_LABELS_JPOW_ZVEC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `!k'. 1 <= k' /\ k' <= 3
                     ==> (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k' p = Cx(&0)`
  (fun th -> SIMP_TAC[th; ARITH]) THEN
  X_GEN_TAC `k':num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC `kk = ns_Jpow (e - d - 1) (vector[&0; &7]:real^2)` THEN
  SUBGOAL_THEN `ns_zvec kk` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN MATCH_MP_TAC NS_PF_LABELS_JPOW_ZVEC THEN
    REWRITE_TAC[ns_zvec; VECTOR_2; INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jpow d (ns_Jipow e kk) = vector[--(&1 / &2); &3 / &2]:real^2` ASSUME_TAC THENL
   [SUBGOAL_THEN `d <= e:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_PF_COVCLASS_JPOW_JIPOW_LE] THEN EXPAND_TAC "kk" THEN
    SUBGOAL_THEN `e - d - 1 = (e - d) - 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_COVCLASS_HALF_VEC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P0:num#(int#int#int)#bool->real->real`;
                 `beta:real`;
                 `\lab:num#(int#int#int)#bool. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k'`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`; `ns_Jipow e kk`]
         NS_PF_COVCLASS_HALF_ZERO) THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "cdw" (MP_TAC o C MATCH_MP (ASSUME `1 <= k' /\ k' <= 3`)) THEN
  REWRITE_TAC[ns_cdesc] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`; `kk:real^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_VAMP_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us P0 beta P alpha
     (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) i.
     ns69_setup c g us /\ 1 <= ns69g_n0 g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P0 beta (\lab. wpot lab m k)) /\
     1 <= i /\ i <= 3 /\ ns_wcls c g P alpha (\lab. ns_vamp c g us wpot lab m i)
     ==> ns_wcls_cut c g P alpha (\lab. ns_vamp c g us wpot lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC NS_PF_COVCLASS_VAMP_CDESC THEN
    MAP_EVERY EXISTS_TAC [`P0:num#(int#int#int)#bool->real->real`; `beta:real`] THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `!p. ~(p IN ns_Omcut c g lab) ==> ns_vamp c g us wpot lab m i p = vec 0`
  (LABEL_TAC "z") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COVCLASS_VAMP_ZERO THEN
    MAP_EVERY EXISTS_TAC [`P0:num#(int#int#int)#bool->real->real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COVCLASS_SMOOTH_FROM_EDOM THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ns_wcls c g P alpha (\lab. ns_vamp c g us wpot lab m i)` THEN
      REWRITE_TAC[ns_wcls] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN USE_THEN "z" MATCH_MP_TAC THEN
      REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_PF_COVCLASS_VAMP_ZPER THEN
    MAP_EVERY EXISTS_TAC [`P0:num#(int#int#int)#bool->real->real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN USE_THEN "z" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_COVCLASS_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: generic tools for NS_PF_STATE_COV_CLASS.  The first-order    *)
(* chain rule through a linear map, the iterated version as a pointwise     *)
(* bound (each derivative order costs the factor dim N times a bound on the *)
(* matrix entries), and three mean-class rules: the zero family, finite sums *)
(* and agreement on the chart domains.                                       *)
(* ========================================================================= *)

let NS_PF_COVCLASS_SMOOTH_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN]);;

let NS_PF_COVCLASS_LINEAR_CHAIN1 = prove
 (`!(L:real^M->real^N) (f:real^N->real^P) t x i.
     linear L /\ open t /\ smooth_map_on t f /\ L x IN t
     ==> partial_derivative i (f o L) x =
         vsum (1..dimindex(:N)) (\j. (L(basis i))$j % partial_derivative j f (L x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:real^N->real^P) differentiable (at ((L:real^M->real^N) x))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `t:real^N->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `L:real^M->real^N`; `f:real^N->real^P`; `x:real^M`]
         PARTIAL_DERIVATIVE_CHAIN) THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; PARTIAL_DERIVATIVE_LINEAR] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `linear(frechet_derivative (f:real^N->real^P) (at ((L:real^M->real^N) x)))`
  ASSUME_TAC THENL [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL; partial_derivative]);;

let NS_PF_COVCLASS_LINEAR_CHAIN_BOUND = prove
 (`!m (L:real^M->real^N) s t Kb.
     linear L /\ open s /\ open t /\ IMAGE L s SUBSET t /\ &0 <= Kb /\
     (!i j. 1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:N)
            ==> abs((L(basis i))$j) <= Kb)
     ==> !(f:real^N->real^P) x A.
           smooth_map_on t f /\ x IN s /\ &0 <= A /\
           (!l. ALL (\i. 1 <= i /\ i <= dimindex(:N)) l /\ LENGTH l = m
                ==> norm(iterated_partial l f (L x)) <= A)
           ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l = m
                   ==> norm(iterated_partial l (f o L) x) <= (&(dimindex(:N)) * Kb) pow m * A`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `l:num list` THEN REWRITE_TAC[LENGTH_EQ_NIL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
    ASM_REWRITE_TAC[ALL; LENGTH; iterated_partial; o_THM; real_pow; REAL_MUL_LID];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:real^N->real^P`; `x:real^M`; `A:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hf")))) THEN
  X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:num list = []` THENL
   [UNDISCH_TAC `LENGTH(l:num list) = SUC m` THEN ASM_REWRITE_TAC[LENGTH; NOT_SUC]; ALL_TAC] THEN
  MP_TAC(ISPEC `l:num list` NS_JET_LIST_CASES_SNOC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':num list` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; ADD_CLAUSES; SUC_INJ]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC o
    check (fun th -> can (find_term (fun t -> t = `l':num list`)) (concl th) && is_conj(concl th))) THEN
  REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC] THEN
  SUBGOAL_THEN `!j. smooth_map_on s (\y. ((L:real^M->real^N)(basis i))$j %
                                         (partial_derivative j (f:real^N->real^P) o L) y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `t:real^N->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_PF_COVCLASS_SMOOTH_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l' (partial_derivative i ((f:real^N->real^P) o (L:real^M->real^N))) x =
    iterated_partial l' (\y. vsum (1..dimindex(:N))
                               (\j. (L(basis i))$j % (partial_derivative j f o L) y)) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC NS_PF_COVCLASS_LINEAR_CHAIN1 THEN EXISTS_TAC `t:real^N->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l':num list`; `s:real^M->bool`;
                 `\j y. ((L:real^M->real^N)(basis i))$j % (partial_derivative j (f:real^N->real^P) o L) y`;
                 `1..dimindex(:N)`] NS_PF_CLASSES_ITERATED_PARTIAL_VSUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (1..dimindex(:N)) (\j. Kb * ((&(dimindex(:N)) * Kb) pow m * A))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB; real_pow] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (partial_derivative j (f:real^N->real^P) o (L:real^M->real^N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `t:real^N->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_PF_COVCLASS_SMOOTH_LINEAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l':num list`; `s:real^M->bool`; `((L:real^M->real^N)(basis i))$j`;
                 `partial_derivative j (f:real^N->real^P) o (L:real^M->real^N)`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t -> t = `Kb:real`)) (concl th) &&
                                                    is_forall(concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`L:real^M->real^N`; `s:real^M->bool`; `t:real^N->bool`; `Kb:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`partial_derivative j (f:real^N->real^P)`; `x:real^M`; `A:real`]) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN ANTS_TAC THENL
   [X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
    USE_THEN "hf" (MP_TAC o SPEC `APPEND l'' [j:num]`) THEN
    REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; NS_JET_ITERATED_PARTIAL_SNOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Mean-class rules: the zero family, finite sums, agreement on ldom.        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_MCLS_ZERO = prove
 (`!(c:ns69ctx) n0 alpha. ns_mcls c n0 alpha (\n (p:real^(3,2)finite_sum). vec 0:real^N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls; ns_wbound; SMOOTH_MAP_ON_CONST] THEN
  REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID; NORM_0] THEN
  GEN_TAC THEN DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL]);;

let NS_PF_COVCLASS_MCLS_VSUM = prove
 (`!(c:ns69ctx) n0 alpha (f:A->num->real^(3,2)finite_sum->real^N) s.
     ns69_fixed c /\ 1 <= n0 /\ FINITE s /\ (!a. a IN s ==> ns_mcls c n0 alpha (f a))
     ==> ns_mcls c n0 alpha (\n p. vsum s (\a. f a n p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!a. a IN s ==> ns_mcls c n0 alpha ((f:A->num->real^(3,2)finite_sum->real^N) a)` THEN
  UNDISCH_TAC `FINITE (s:A->bool)` THEN SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; NS_PF_COVCLASS_MCLS_ZERO] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_SIMP_TAC[ETA_AX]);;

let NS_PF_COVCLASS_MCLS_EQ = prove
 (`!(c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) f'.
     ns69_fixed c /\ ns_mcls c n0 alpha f /\
     (!n p. n0 <= n /\ p IN ns_ldom (ns69_h c) ==> f' n p = f n p)
     ==> ns_mcls c n0 alpha f'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_mcls c n0 alpha (f:num->real^(3,2)finite_sum->real^N)` THEN
  REWRITE_TAC[ns_mcls] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `(f:num->real^(3,2)finite_sum->real^N) n` THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_TSHIFT_LDOM];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  EXISTS_TAC `\n:num. if n0 <= n then ns_ldom (ns69_h c) else {}` THEN
  EXISTS_TAC `f:num->real^(3,2)finite_sum->real^N` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[OPEN_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
  REWRITE_TAC[SUBSET; ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[]);;

print_string "NS_PF_COVCLASS_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: the chart change from band n to band l, read on lifted chart *)
(* points: Lmap p = (chart_l(unchart_n x), Jg^clev(l) Jg^-clev(n) H).  It is  *)
(* linear, it moves torus shifts of band n to the shifts of the descent      *)
(* clause, it keeps X and scales q by Q_n / Q_l, and its matrix entries are  *)
(* bounded uniformly in the bands n >= 4, |l - n| <= 2 (clev l - clev n is   *)
(* bounded, by the Lipschitz bound NS_PF_LABELS_ILEV_GAP of the levels).     *)
(* Also: the comparisons of the band scales eps^alpha, S and of the factors  *)
(* (Q_n^A Q_l^-A)^2 between neighbouring bands.                              *)
(* ========================================================================= *)

let ns_pf_covclass_lmap = new_definition
 `ns_pf_covclass_lmap h n l (p:real^(3,2)finite_sum) =
    pastecart (ns_chart h l (ns_unchart h n (fstcart p)))
              (ns_Jpow (ns_clev h l) (ns_Jipow (ns_clev h n) (sndcart p)))`;;

let NS_PF_COVCLASS_DMAP_LINEAR = prove
 (`!h n l. linear (\x:real^3. ns_chart h l (ns_unchart h n x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_COVCLASS_CHART_UNCHART] THEN
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

let NS_PF_COVCLASS_LMAP_LINEAR = prove
 (`!h n l. linear (ns_pf_covclass_lmap h n l)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_pf_covclass_lmap h n l =
                (\p:real^(3,2)finite_sum. pastecart (ns_chart h l (ns_unchart h n (fstcart p)))
                                          (ns_Jpow (ns_clev h l) (ns_Jipow (ns_clev h n) (sndcart p))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_covclass_lmap]; ALL_TAC] THEN
  MATCH_MP_TAC LINEAR_PASTECART THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`fstcart:real^(3,2)finite_sum->real^3`;
                   `\x:real^3. ns_chart h l (ns_unchart h n x)`] LINEAR_COMPOSE) THEN
    REWRITE_TAC[LINEAR_FSTCART; NS_PF_COVCLASS_DMAP_LINEAR; o_DEF];
    MP_TAC(ISPECL [`sndcart:real^(3,2)finite_sum->real^2`;
                   `\y:real^2. ns_Jpow (ns_clev h l) (ns_Jipow (ns_clev h n) y)`] LINEAR_COMPOSE) THEN
    REWRITE_TAC[LINEAR_SNDCART; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`ns_Jipow (ns_clev h n)`; `ns_Jpow (ns_clev h l)`] LINEAR_COMPOSE) THEN
    REWRITE_TAC[NS_PF_POLAR_JIPOW_LINEAR; NS_PF_CLASSES_JPOW_LINEAR; o_DEF]]);;

let NS_PF_COVCLASS_LMAP_TSHIFT = prove
 (`!h n l a (p:real^(3,2)finite_sum).
     ns_pf_covclass_lmap h n l (ns_tshift a p) =
     ns_tshift (ns_Jpow (ns_clev h l) (ns_Jipow (ns_clev h n) a)) (ns_pf_covclass_lmap h n l p)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pf_covclass_lmap; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ns_Jipow (ns_clev h n)`; `sndcart(p:real^(3,2)finite_sum)`; `a:real^2`] LINEAR_ADD) THEN
  REWRITE_TAC[NS_PF_POLAR_JIPOW_LINEAR] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_LABELS_JPOW_ADD]);;

let NS_PF_COVCLASS_LMAP_BACK = prove
 (`!h n l (p:real^(3,2)finite_sum).
     ns_chart h n (ns_unchart h l (fstcart (ns_pf_covclass_lmap h n l p))) = fstcart p`,
  REWRITE_TAC[ns_pf_covclass_lmap; FSTCART_PASTECART; NS_PF_LABELS_UNCHART]);;

let NS_PF_COVCLASS_TMAP_CASES = prove
 (`!a b (y:real^2).
     ns_Jpow a (ns_Jipow b y) = if a <= b then ns_Jipow (b - a) y else ns_Jpow (a - b) y`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[NS_PF_COVCLASS_JPOW_JIPOW_LE];
    MATCH_MP_TAC NS_PF_COVCLASS_JPOW_JIPOW_GE THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Norm bounds for the covering matrices.                                    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_JGINV_NORM = prove
 (`!y:real^2. norm(ns_Jginv y) <= norm y`,
  GEN_TAC THEN REWRITE_TAC[NORM_LE; DOT_2; ns_Jginv; VECTOR_2] THEN
  MP_TAC(SPEC `(y:real^2)$1 + y$2` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `(y:real^2)$1` REAL_LE_POW_2) THEN MP_TAC(SPEC `(y:real^2)$2` REAL_LE_POW_2) THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_COVCLASS_JG_NORM = prove
 (`!y:real^2. norm(ns_Jg y) <= &6 * norm y`,
  GEN_TAC THEN
  SUBGOAL_THEN `&6 * norm(y:real^2) = norm(&6 % y)` SUBST1_TAC THENL
   [REWRITE_TAC[NORM_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NORM_LE; DOT_2; ns_Jg; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
  MP_TAC(SPEC `(y:real^2)$1 - y$2` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `(y:real^2)$1` REAL_LE_POW_2) THEN MP_TAC(SPEC `(y:real^2)$2` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let NS_PF_COVCLASS_JIPOW_NORM = prove
 (`!e (y:real^2). norm(ns_Jipow e y) <= norm y`,
  INDUCT_TAC THEN REWRITE_TAC[ns_Jipow; REAL_LE_REFL] THEN
  GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(ns_Jipow e (y:real^2))` THEN ASM_REWRITE_TAC[NS_PF_COVCLASS_JGINV_NORM]);;

let NS_PF_COVCLASS_JPOW_NORM = prove
 (`!e (y:real^2). norm(ns_Jpow e y) <= &6 pow e * norm y`,
  INDUCT_TAC THEN REWRITE_TAC[ns_Jpow; real_pow; REAL_MUL_LID; REAL_LE_REFL] THEN
  GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&6 * norm(ns_Jpow e (y:real^2))` THEN REWRITE_TAC[NS_PF_COVCLASS_JG_NORM] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_COVCLASS_TMAP_NORM = prove
 (`!a b (y:real^2). norm(ns_Jpow a (ns_Jipow b y)) <= &6 pow (a - b) * norm y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_COVCLASS_TMAP_CASES] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `a - b = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_pow; REAL_MUL_LID; NS_PF_COVCLASS_JIPOW_NORM];
    REWRITE_TAC[NS_PF_COVCLASS_JPOW_NORM]]);;

(* ------------------------------------------------------------------------- *)
(* The levels of neighbouring bands differ by a bounded amount.             *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_CLEV_GAP = prove
 (`!h. &0 <= h /\ h <= &1
       ==> ?M. !n l. 4 <= n /\ 4 <= l /\ l <= n + 2 /\ n <= l + 2
                     ==> ns_clev h l <= ns_clev h n + M`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `3 + ns_clev h 4 + ns_clev h 5 + ns_clev h 6 + ns_clev h 7` THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `6 <= n /\ 6 <= l` THENL
   [MP_TAC(SPECL [`h:real`; `n - 2`; `l - 2`; `3`] NS_PF_LABELS_ILEV_GAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_clev] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `l = 4 \/ l = 5 \/ l = 6 \/ l = 7` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN ARITH_TAC; ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The slow part of the chart change: coefficients and the similarity.      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_BQ_RATIO = prove
 (`!n l. l <= n + 2 ==> &0 < ns_bQ n / ns_bQ l /\ ns_bQ n / ns_bQ l <= &4`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[REAL_LT_DIV; NS_PF_LABELS_BQ_POS] THEN
  REWRITE_TAC[ns_bQ; real_div; REAL_INV_INV] THEN
  SUBGOAL_THEN `&0 < &2 pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow (n + 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC]);;

let NS_PF_COVCLASS_DMAP_NORM = prove
 (`!h n l (x:real^3).
     &0 < h /\ h < &1 / &2 /\ l <= n + 2
     ==> norm(ns_chart h l (ns_unchart h n x)) <= &12 * norm x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_COVCLASS_CHART_UNCHART] THEN
  MP_TAC(SPECL [`n:num`; `l:num`] NS_PF_COVCLASS_BQ_RATIO) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `l:num` NS_PF_LABELS_BQ_POS) THEN MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ns_dexp h /\ ns_dexp h <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_dexp] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(sqrt(ns_bQ n) / sqrt(ns_bQ l)) <= &4` ASSUME_TAC THENL
   [SUBGOAL_THEN `sqrt(ns_bQ n) / sqrt(ns_bQ l) = sqrt(ns_bQ n / ns_bQ l)` SUBST1_TAC THENL
     [REWRITE_TAC[SQRT_DIV]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= sqrt(ns_bQ n / ns_bQ l) /\ sqrt(ns_bQ n / ns_bQ l) <= sqrt(&4)` MP_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LE; SQRT_MONO_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(&4) = &2` SUBST1_TAC THENL
     [MATCH_MP_TAC SQRT_UNIQUE THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_bQ n rpow ns_dexp h / ns_bQ l rpow ns_dexp h) <= &4` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RPOW_DIV] THEN
    SUBGOAL_THEN `&0 <= (ns_bQ n / ns_bQ l) rpow ns_dexp h /\
                  (ns_bQ n / ns_bQ l) rpow ns_dexp h <= &4` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 rpow ns_dexp h` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 rpow &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL]];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_bQ n / ns_bQ l) <= &4` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..3) (\i. abs((vector[(sqrt(ns_bQ n) / sqrt(ns_bQ l)) * (x:real^3)$1;
                                         (ns_bQ n rpow ns_dexp h / ns_bQ l rpow ns_dexp h) * x$2;
                                         (ns_bQ n / ns_bQ l) * x$3]:real^3)$i))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `vector[(sqrt(ns_bQ n) / sqrt(ns_bQ l)) * (x:real^3)$1;
                         (ns_bQ n rpow ns_dexp h / ns_bQ l rpow ns_dexp h) * x$2;
                         (ns_bQ n / ns_bQ l) * x$3]:real^3` NORM_LE_L1) THEN
    REWRITE_TAC[DIMINDEX_3];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_3; VECTOR_3; REAL_ABS_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= &4 * n /\ b <= &4 * n /\ c <= &4 * n ==> a + b + c <= &12 * n`) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; COMPONENT_LE_NORM]);;

let NS_PF_COVCLASS_LMAP_ENTRY = prove
 (`!h n l M i j.
     &0 < h /\ h < &1 / &2 /\ l <= n + 2 /\ ns_clev h l <= ns_clev h n + M /\
     1 <= i /\ i <= dimindex(:(3,2)finite_sum)
     ==> abs((ns_pf_covclass_lmap h n l (basis i))$j) <= &12 + &6 pow M`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(ns_pf_covclass_lmap h n l (basis i:real^(3,2)finite_sum))` THEN
  REWRITE_TAC[COMPONENT_LE_NORM] THEN REWRITE_TAC[ns_pf_covclass_lmap] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(ns_chart h l (ns_unchart h n (fstcart(basis i:real^(3,2)finite_sum)))) +
              norm(ns_Jpow (ns_clev h l) (ns_Jipow (ns_clev h n) (sndcart(basis i:real^(3,2)finite_sum))))` THEN
  REWRITE_TAC[NORM_PASTECART_LE] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&12 * norm(fstcart(basis i:real^(3,2)finite_sum))` THEN
    ASM_SIMP_TAC[NS_PF_COVCLASS_DMAP_NORM] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(basis i:real^(3,2)finite_sum)` THEN
    ASM_SIMP_TAC[NORM_FSTCART; NORM_BASIS; REAL_LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&6 pow (ns_clev h l - ns_clev h n) * norm(sndcart(basis i:real^(3,2)finite_sum))` THEN
  REWRITE_TAC[NS_PF_COVCLASS_TMAP_NORM] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  SIMP_TAC[REAL_POW_LE; REAL_ARITH `&0 <= &6`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(basis i:real^(3,2)finite_sum)` THEN
    ASM_SIMP_TAC[NORM_SNDCART; NORM_BASIS] THEN REAL_ARITH_TAC]);;

(* The similarity: X is band independent, q / Q scales by Q_n / Q_l.        *)
let NS_PF_COVCLASS_XC_QS_LMAP = prove
 (`!h n l (x:real^3).
     &0 < h /\ h < &1 / &2 /\ &0 < x$1 /\ &0 < x$3
     ==> ns_Xc h (ns_chart h l (ns_unchart h n x)) = ns_Xc h x /\
         ns_qs h (ns_chart h l (ns_unchart h n x)) = (ns_bQ n / ns_bQ l) * ns_qs h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `z = ns_pfpol_pol (pastecart (ns_unchart h n x) (lift(&0)))` THEN
  SUBGOAL_THEN `ns_mer z = ns_unchart h n x /\ drop(sndcart z) < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_MER_POL THEN REWRITE_TAC[NS_PF_LABELS_UNCHART] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT; NS_PF_LABELS_BQ_POS];
      REWRITE_TAC[ns_pfpol_pol; SNDCART_PASTECART; FSTCART_PASTECART; LIFT_DROP] THEN
      REWRITE_TAC[ns_unchart; VECTOR_3] THEN
      MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < ns_bQ n * (x:real^3)$3` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_chart h l (ns_unchart h n x) = ns_chart h l (ns_mer z)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc h x = ns_Xc h (ns_chart h n (ns_mer z)) /\
                ns_qs h x = ns_qs h (ns_chart h n (ns_mer z))` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[NS_PF_LABELS_UNCHART]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_SB_XC_CHART; NS_PF_SB_QS_CHART] THEN
  SUBGOAL_THEN `~(ns_bQ n = &0) /\ ~(ns_bQ l = &0)` MP_TAC THENL
   [SIMP_TAC[REAL_LT_IMP_NZ; NS_PF_LABELS_BQ_POS]; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Comparison of the band scales of neighbouring bands.                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_BEPS_RPOW = prove
 (`!h n alpha. ns_beps h n rpow alpha = &2 rpow (--(&n * h * alpha))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_beps; ns_bQ] THEN
  SUBGOAL_THEN `inv(&2 pow n) = &2 rpow (--(&n))` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_NEG; RPOW_POW]; ALL_TAC] THEN
  SIMP_TAC[RPOW_RPOW; REAL_ARITH `&0 <= &2`; RPOW_POS_LE] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_COVCLASS_BEPS_RATIO = prove
 (`!h n l alpha.
     &0 < h /\ h < &1 / &2 /\ l <= n + 2 /\ n <= l + 2
     ==> ns_beps h l rpow alpha <= &2 rpow (abs alpha) * ns_beps h n rpow alpha`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_COVCLASS_BEPS_RPOW] THEN
  SIMP_TAC[GSYM RPOW_ADD; REAL_ARITH `&0 < &2`] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&n - &l) <= &2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `abs(x - y) <= &2 <=> y <= x + &2 /\ x <= y + &2`] THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((&n - &l) * h * alpha) <= abs alpha` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * abs h) * abs alpha` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

let NS_PF_COVCLASS_BS_RATIO = prove
 (`!n l. 1 <= n /\ l <= n + 2 ==> ns_bS l <= &9 * ns_bS n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bS] THEN
  SUBGOAL_THEN `&9 * &n pow 2 = (&3 * &n) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS] THEN
  REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let NS_PF_COVCLASS_KAP_BOUND = prove
 (`!h n l.
     &0 < h /\ h < &1 / &2 /\ l <= n + 2
     ==> abs((ns_bQ n rpow ns_aexp h * ns_bQ l rpow (--(ns_aexp h))) pow 2) <= &16`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `l:num`] NS_PF_COVCLASS_BQ_RATIO) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_bQ n rpow ns_aexp h * ns_bQ l rpow (--(ns_aexp h)) =
                (ns_bQ n / ns_bQ l) rpow ns_aexp h` SUBST1_TAC THENL
   [REWRITE_TAC[RPOW_NEG; RPOW_DIV; real_div]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_aexp h /\ ns_aexp h <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_aexp] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (ns_bQ n / ns_bQ l) rpow ns_aexp h /\ (ns_bQ n / ns_bQ l) rpow ns_aexp h <= &4`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 rpow ns_aexp h` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 rpow &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_POW] THEN
  SUBGOAL_THEN `&16 = &4 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_COVCLASS_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the cross-band class lemma.  If B is a mean-class family     *)
(* whose members vanish off the chart domain and outside 1/2 <= q/Q <= 2,    *)
(* and which descend chart-locally, then the band-n readings                *)
(*   G n p = sum over bands l, |l - n| <= 2, of kap n l B_l(Lmap_nl p)      *)
(* form a mean-class family of the same order (bounded kap).  B_l is smooth *)
(* on the whole region R > 0, T > 0, which contains the image of each band  *)
(* chart domain under the chart change; the derivative bounds follow from   *)
(* the linear chain rule, the band-independence of X and the comparisons of *)
(* the band scales; zper on ldom comes from the descent clause.              *)
(* ========================================================================= *)

let NS_PF_COVCLASS_W_OPEN = prove
 (`open {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}`,
  SUBGOAL_THEN `{q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3} =
                {x:real^3 | &0 < x$1 /\ &0 < x$3} PCROSS (:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; PCROSS; IN_UNIV] THEN
    MESON_TAC[PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
    MATCH_MP_TAC OPEN_PCROSS THEN REWRITE_TAC[OPEN_UNIV] THEN
    REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
    MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_PF_COVCLASS_VOUT_OPEN = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> open {q:real^(3,2)finite_sum | &0 < (fstcart q)$3 /\
                  (ns_qs h (fstcart q) < &1 / &2 \/ &2 < ns_qs h (fstcart q))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{q:real^(3,2)finite_sum | &0 < (fstcart q)$3 /\
       (ns_qs h (fstcart q) < &1 / &2 \/ &2 < ns_qs h (fstcart q))} =
    {x:real^3 | x IN {x | &0 < x$3} /\
                (\x. lift(ns_qs h x)) x IN ({y:real^1 | y$1 < &1 / &2} UNION {y | &2 < y$1})}
    PCROSS (:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; PCROSS; IN_UNIV; IN_UNION; GSYM drop; LIFT_DROP] THEN
    MESON_TAC[PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_PCROSS THEN REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[NS_PF_CLASSES_QS_SMOOTH];
    REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT];
    MATCH_MP_TAC OPEN_UNION THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT]]);;

(* Smoothness of a supported mean-class member on R > 0, T > 0.             *)
let NS_PF_COVCLASS_B_SMOOTH_W = prove
 (`!(c:ns69ctx) n0 alpha (B:num->real^(3,2)finite_sum->real^N) l.
     ns69_fixed c /\ ns_mcls c n0 alpha B /\ n0 <= l /\
     (!q. ~(B l q = vec 0)
          ==> q IN ns_ldom (ns69_h c) /\ &1 / &2 <= ns_qs (ns69_h c) (fstcart q) /\
              ns_qs (ns69_h c) (fstcart q) <= &2)
     ==> smooth_map_on {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3} (B l)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN REWRITE_TAC[NS_PF_COVCLASS_W_OPEN] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(q:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THENL
   [MAP_EVERY EXISTS_TAC [`ns_ldom (ns69_h c)`; `(B:num->real^(3,2)finite_sum->real^N) l`] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
      UNDISCH_TAC `ns_mcls c n0 alpha (B:num->real^(3,2)finite_sum->real^N)` THEN
      REWRITE_TAC[ns_mcls] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`{q:real^(3,2)finite_sum | &0 < (fstcart q)$3 /\
        (ns_qs (ns69_h c) (fstcart q) < &1 / &2 \/ &2 < ns_qs (ns69_h c) (fstcart q))} INTER
     {q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}`;
    `\q:real^(3,2)finite_sum. vec 0:real^N`] THEN
  REWRITE_TAC[SMOOTH_MAP_ON_CONST; INTER_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_PF_COVCLASS_VOUT_OPEN; NS_PF_COVCLASS_W_OPEN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((q:real^(3,2)finite_sum) IN ns_ldom (ns69_h c))` THEN
    ASM_REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "sup" (MP_TAC o SPEC `y:real^(3,2)finite_sum`) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* At a point of R > 0, T > 0 with Xa < X < Xb: either in the shell, or the *)
(* supported member vanishes on a neighbourhood.                             *)
let NS_PF_COVCLASS_B_DICHOT = prove
 (`!(c:ns69ctx) (B:num->real^(3,2)finite_sum->real^N) l y.
     ns69_fixed c /\
     (!q. ~(B l q = vec 0)
          ==> q IN ns_ldom (ns69_h c) /\ &1 / &2 <= ns_qs (ns69_h c) (fstcart q) /\
              ns_qs (ns69_h c) (fstcart q) <= &2) /\
     &0 < (fstcart y)$1 /\ &0 < (fstcart y)$3 /\
     ns69_Xa c < ns_Xc (ns69_h c) (fstcart y) /\ ns_Xc (ns69_h c) (fstcart y) < ns69_Xb c
     ==> y IN ns_cshell c \/ ?V. open V /\ y IN V /\ (!q. q IN V ==> B l q = vec 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sup")
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  ASM_CASES_TAC `&1 / &2 <= ns_qs (ns69_h c) (fstcart(y:real^(3,2)finite_sum)) /\
                 ns_qs (ns69_h c) (fstcart y) <= &2` THENL
   [DISJ1_TAC THEN REWRITE_TAC[ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISJ2_TAC THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | &0 < (fstcart q)$3 /\
                (ns_qs (ns69_h c) (fstcart q) < &1 / &2 \/ &2 < ns_qs (ns69_h c) (fstcart q))}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COVCLASS_VOUT_OPEN THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "sup" (MP_TAC o SPEC `q:real^(3,2)finite_sum`) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* The chart change keeps X, the shell weight and the edge distance.        *)
let NS_PF_COVCLASS_SHELL_LMAP = prove
 (`!(c:ns69ctx) n l p.
     ns69_fixed c /\ p IN ns_ldom (ns69_h c)
     ==> ns_Xc (ns69_h c) (fstcart (ns_pf_covclass_lmap (ns69_h c) n l p)) =
         ns_Xc (ns69_h c) (fstcart p) /\
         ns_shellw c (ns_pf_covclass_lmap (ns69_h c) n l p) = ns_shellw c p /\
         ns_shelld c (ns_pf_covclass_lmap (ns69_h c) n l p) = ns_shelld c p /\
         &0 < (fstcart (ns_pf_covclass_lmap (ns69_h c) n l p))$1 /\
         &0 < (fstcart (ns_pf_covclass_lmap (ns69_h c) n l p))$3 /\
         ns_qs (ns69_h c) (fstcart (ns_pf_covclass_lmap (ns69_h c) n l p)) =
         (ns_bQ n / ns_bQ l) * ns_qs (ns69_h c) (fstcart p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
  REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `l:num`; `fstcart(p:real^(3,2)finite_sum)`]
         NS_PF_COVCLASS_XC_QS_LMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_covclass_lmap; FSTCART_PASTECART; ns_shellw; ns_shelld] THEN
  REWRITE_TAC[NS_PF_COVCLASS_CHART_UNCHART; VECTOR_3] THEN
  MP_TAC(SPEC `l:num` NS_PF_LABELS_BQ_POS) THEN MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; SQRT_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* One term: the derivative bound through the chart change.                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_TERM_BOUND = prove
 (`!(c:ns69ctx) n0 alpha (B:num->real^(3,2)finite_sum->real^N) n l M bl C0 b0 x.
     ns69_fixed c /\ ns_mcls c n0 alpha B /\ n0 <= l /\ l <= n + 2 /\
     ns_clev (ns69_h c) l <= ns_clev (ns69_h c) n + M /\
     (!q. ~(B l q = vec 0)
          ==> q IN ns_ldom (ns69_h c) /\ &1 / &2 <= ns_qs (ns69_h c) (fstcart q) /\
              ns_qs (ns69_h c) (fstcart q) <= &2) /\
     &0 <= C0 /\
     (!lst y. ALL (\i. 1 <= i /\ i <= 5) lst /\ LENGTH lst <= LENGTH bl /\ y IN ns_cshell c
              ==> norm(iterated_partial lst (B l) y) <=
                  C0 * ns_beps (ns69_h c) l rpow alpha * (ns_bS l * ns_shelld c y) pow b0 *
                  ns_shellw c y) /\
     ALL (\i. 1 <= i /\ i <= 5) bl /\ x IN ns_cshell c
     ==> norm(iterated_partial bl (\p. B l (ns_pf_covclass_lmap (ns69_h c) n l p)) x) <=
         (&5 * (&12 + &6 pow M)) pow (LENGTH bl) *
         (C0 * ns_beps (ns69_h c) l rpow alpha * (ns_bS l * ns_shelld c x) pow b0 *
          ns_shellw c x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sup")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ub") STRIP_ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `A = C0 * ns_beps (ns69_h c) l rpow alpha * (ns_bS l * ns_shelld c x) pow b0 *
                  ns_shellw c x` THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[ns_bS; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\p. (B:num->real^(3,2)finite_sum->real^N) l (ns_pf_covclass_lmap (ns69_h c) n l p)) =
                B l o ns_pf_covclass_lmap (ns69_h c) n l` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`LENGTH(bl:num list)`; `ns_pf_covclass_lmap (ns69_h c) n l`; `ns_ldom (ns69_h c)`;
                 `{q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}`;
                 `&12 + &6 pow M`]
         (INST_TYPE [`:(3,2)finite_sum`,`:M`; `:(3,2)finite_sum`,`:N`; `:N`,`:P`]
                    NS_PF_COVCLASS_LINEAR_CHAIN_BOUND)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_COVCLASS_LMAP_LINEAR; NS_PF_COVCLASS_W_OPEN] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `l:num`; `q:real^(3,2)finite_sum`] NS_PF_COVCLASS_SHELL_LMAP) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COVCLASS_LMAP_ENTRY THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(B:num->real^(3,2)finite_sum->real^N) l`; `x:real^(3,2)finite_sum`; `A:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COVCLASS_B_SMOOTH_W THEN
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `n0:num`; `alpha:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `lst:num list` THEN REWRITE_TAC[NS_PF_CLASSES_DIM5] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `l:num`; `x:real^(3,2)finite_sum`] NS_PF_COVCLASS_SHELL_LMAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `B:num->real^(3,2)finite_sum->real^N`; `l:num`;
                   `ns_pf_covclass_lmap (ns69_h c) n l x`] NS_PF_COVCLASS_B_DICHOT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
     [REMOVE_THEN "ub" (MP_TAC o SPECL [`lst:num list`; `ns_pf_covclass_lmap (ns69_h c) n l x`]) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN EXPAND_TAC "A" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`lst:num list`; `V:real^(3,2)finite_sum->bool`;
                   `(B:num->real^(3,2)finite_sum->real^N) l`; `\q:real^(3,2)finite_sum. vec 0:real^N`;
                   `ns_pf_covclass_lmap (ns69_h c) n l x`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID; NORM_0];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `bl:num list`) THEN
  ASM_REWRITE_TAC[NS_PF_CLASSES_DIM5]);;

(* The scales of a neighbouring band against those of band n.               *)
let NS_PF_COVCLASS_SCALE_BOUND = prove
 (`!(c:ns69ctx) n l alpha C0 b0 x.
     ns69_fixed c /\ 1 <= n /\ l <= n + 2 /\ n <= l + 2 /\ &0 <= C0 /\ x IN ns_cshell c
     ==> C0 * ns_beps (ns69_h c) l rpow alpha * (ns_bS l * ns_shelld c x) pow b0 * ns_shellw c x <=
         (C0 * &2 rpow abs alpha * &9 pow b0) *
         ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c x) pow b0 * ns_shellw c x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `l:num`; `alpha:real`] NS_PF_COVCLASS_BEPS_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `(ns_bS l * ns_shelld c x) pow b0 <= &9 pow b0 * (ns_bS n * ns_shelld c x) pow b0`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC NS_PF_COVCLASS_BS_RATIO THEN ASM_REWRITE_TAC[];
                      ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) l rpow alpha /\ &0 <= ns_beps (ns69_h c) n rpow alpha /\
                &0 <= (ns_bS l * ns_shelld c x) pow b0 /\ &0 <= (ns_bS n * ns_shelld c x) pow b0 /\
                &0 <= &2 rpow abs alpha /\ &0 <= &9 pow b0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE; REAL_ARITH `&0 <= &2`] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(C0 * &2 rpow abs alpha * &9 pow b0) *
                ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c x) pow b0 * ns_shellw c x =
                C0 * (&2 rpow abs alpha * ns_beps (ns69_h c) n rpow alpha) *
                (&9 pow b0 * (ns_bS n * ns_shelld c x) pow b0) * ns_shellw c x` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_COVCLASS_F6A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the cross-band class lemma NS_PF_COVCLASS_CROSS_MCLS.        *)
(* ========================================================================= *)

let NS_PF_COVCLASS_RN_FINITE = prove
 (`!n0 n. FINITE {l:num | n0 <= l /\ l <= n + 2 /\ n <= l + 2}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..n+2` THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC);;

let NS_PF_COVCLASS_RN_CARD = prove
 (`!n0 n. CARD {l:num | n0 <= l /\ l <= n + 2 /\ n <= l + 2} <= 5`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD((n - 2)..(n + 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN
    ARITH_TAC;
    REWRITE_TAC[CARD_NUMSEG] THEN ARITH_TAC]);;

let NS_PF_COVCLASS_TERM_SMOOTH = prove
 (`!(c:ns69ctx) n0 alpha (B:num->real^(3,2)finite_sum->real^N) n l k.
     ns69_fixed c /\ ns_mcls c n0 alpha B /\ n0 <= l /\
     (!q. ~(B l q = vec 0)
          ==> q IN ns_ldom (ns69_h c) /\ &1 / &2 <= ns_qs (ns69_h c) (fstcart q) /\
              ns_qs (ns69_h c) (fstcart q) <= &2)
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. k % B l (ns_pf_covclass_lmap (ns69_h c) n l p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\p. (B:num->real^(3,2)finite_sum->real^N) l (ns_pf_covclass_lmap (ns69_h c) n l p)) =
                B l o ns_pf_covclass_lmap (ns69_h c) n l` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3}` THEN
  ASM_REWRITE_TAC[NS_PF_COVCLASS_W_OPEN] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `l:num`; `q:real^(3,2)finite_sum`] NS_PF_COVCLASS_SHELL_LMAP) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_COVCLASS_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[NS_PF_COVCLASS_LMAP_LINEAR];
    MATCH_MP_TAC NS_PF_COVCLASS_B_SMOOTH_W THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `n0:num`; `alpha:real`] THEN ASM_REWRITE_TAC[]]);;

let NS_PF_COVCLASS_TERM_ZPER = prove
 (`!(c:ns69ctx) n0 (B:num->real^(3,2)finite_sum->real^N) n l p a.
     n0 <= l /\ l <= n + 2 /\ n <= l + 2 /\ p IN ns_ldom (ns69_h c) /\ ns_zvec a /\
     (!l n k q. n0 <= l /\ l <= n + 2 /\ n <= l + 2 /\ ns_zvec k /\
                ns_chart (ns69_h c) n (ns_unchart (ns69_h c) l (fstcart q)) IN ns_cdom (ns69_h c)
                ==> B l (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) l) k) q) = B l q)
     ==> B l (ns_pf_covclass_lmap (ns69_h c) n l (ns_tshift a p)) =
         B l (ns_pf_covclass_lmap (ns69_h c) n l p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd")))))) THEN
  REWRITE_TAC[NS_PF_COVCLASS_LMAP_TSHIFT; NS_PF_COVCLASS_TMAP_CASES] THEN
  SUBGOAL_THEN `ns_chart (ns69_h c) n (ns_unchart (ns69_h c) l
                  (fstcart (ns_pf_covclass_lmap (ns69_h c) n l p))) IN ns_cdom (ns69_h c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_COVCLASS_LMAP_BACK] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REMOVE_THEN "cd" (MP_TAC o SPECL [`l:num`; `n:num`; `a:real^2`;
                                      `ns_pf_covclass_lmap (ns69_h c) n l p`]) THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "cd" (MP_TAC o SPECL [`l:num`; `n:num`;
                                      `ns_Jpow (ns_clev (ns69_h c) l - ns_clev (ns69_h c) n) a`;
                                      `ns_pf_covclass_lmap (ns69_h c) n l p`]) THEN
    ASM_SIMP_TAC[NS_PF_LABELS_JPOW_ZVEC] THEN
    SUBGOAL_THEN `ns_clev (ns69_h c) n - ns_clev (ns69_h c) l = 0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ns_Jipow]]]);;

let NS_PF_COVCLASS_TERM_ZERO = prove
 (`!(c:ns69ctx) n0 alpha (B:num->real^(3,2)finite_sum->real^N) n l p.
     ns69_fixed c /\ ns_mcls c n0 alpha B /\ n0 <= l /\
     (!q. ~(B l q = vec 0)
          ==> q IN ns_ldom (ns69_h c) /\ &1 / &2 <= ns_qs (ns69_h c) (fstcart q) /\
              ns_qs (ns69_h c) (fstcart q) <= &2) /\
     p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c)
     ==> B l (ns_pf_covclass_lmap (ns69_h c) n l p) = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sup") STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "sup" (MP_TAC o SPEC `ns_pf_covclass_lmap (ns69_h c) n l p`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_mcls c n0 alpha (B:num->real^(3,2)finite_sum->real^N)` THEN
  REWRITE_TAC[ns_mcls] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_pf_covclass_lmap (ns69_h c) n l p` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `l:num`; `p:real^(3,2)finite_sum`] NS_PF_COVCLASS_SHELL_LMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_cshell c)` THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
  REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The cross-band class lemma.                                               *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_CROSS_MCLS = prove
 (`!(c:ns69ctx) n0 alpha (B:num->real^(3,2)finite_sum->real^N) (kap:num->num->real) Kk.
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 alpha B /\
     (!l q. n0 <= l /\ ~(B l q = vec 0)
            ==> q IN ns_ldom (ns69_h c) /\ &1 / &2 <= ns_qs (ns69_h c) (fstcart q) /\
                ns_qs (ns69_h c) (fstcart q) <= &2) /\
     (!l n k q. n0 <= l /\ l <= n + 2 /\ n <= l + 2 /\ ns_zvec k /\
                ns_chart (ns69_h c) n (ns_unchart (ns69_h c) l (fstcart q)) IN ns_cdom (ns69_h c)
                ==> B l (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) l) k) q) = B l q) /\
     (!n l. l <= n + 2 /\ n <= l + 2 ==> abs(kap n l) <= Kk)
     ==> ns_mcls c n0 alpha
           (\n p. vsum {l | n0 <= l /\ l <= n + 2 /\ n <= l + 2}
                       (\l. kap n l % B l (ns_pf_covclass_lmap (ns69_h c) n l p)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sup") (CONJUNCTS_THEN2 (LABEL_TAC "cd") (LABEL_TAC "kb")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69_h c /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. n0 <= l
        ==> !q. ~((B:num->real^(3,2)finite_sum->real^N) l q = vec 0)
                ==> q IN ns_ldom (ns69_h c) /\ &1 / &2 <= ns_qs (ns69_h c) (fstcart q) /\
                    ns_qs (ns69_h c) (fstcart q) <= &2`
  (LABEL_TAC "sup1") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "sup" (MP_TAC o SPECL [`l:num`; `q:real^(3,2)finite_sum`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n l k. l IN {l | n0 <= l /\ l <= n + 2 /\ n <= l + 2}
            ==> smooth_map_on (ns_ldom (ns69_h c))
                  (\p. k % (B:num->real^(3,2)finite_sum->real^N) l (ns_pf_covclass_lmap (ns69_h c) n l p))`
  (LABEL_TAC "sm") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_COVCLASS_TERM_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`n0:num`; `alpha:real`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sup1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_mcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
      ASM_REWRITE_TAC[NS_PF_COVCLASS_RN_FINITE] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      BETA_TAC THEN USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN STRIP_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC NS_PF_COVCLASS_TERM_ZPER THEN
      EXISTS_TAC `n0:num` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `(B:num->real^(3,2)finite_sum->real^N) l (ns_pf_covclass_lmap (ns69_h c) n l p) = vec 0`
      (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO]) THEN
      MATCH_MP_TAC NS_PF_COVCLASS_TERM_ZERO THEN
      MAP_EVERY EXISTS_TAC [`n0:num`; `alpha:real`] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sup1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wbound] THEN X_GEN_TAC `bl:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_wbound (\n:num. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
              (\n:num. ns_shelld c) (\n:num. ns_shellw c) alpha (B:num->real^(3,2)finite_sum->real^N) /\
    (!j x. x IN (\n:num. if n0 <= n then ns_cshell c else {}) j
           ==> &1 <= ns_bS j * (\n:num. ns_shelld c) j x /\ &0 <= (\n:num. ns_shellw c) j x) /\
    (!j. &0 < ns_beps (ns69_h c) j)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_mcls c n0 alpha (B:num->real^(3,2)finite_sum->real^N)` THEN
      REWRITE_TAC[ns_mcls] THEN SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num`; `y:real^(3,2)finite_sum`] THEN BETA_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `y:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC NS_PF_CLASSES_GROWTH THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `LENGTH(bl:num list)` o MATCH_MP NS_PF_CLASSES_WB_UNIFORM) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `b0:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ub")))) THEN
  MP_TAC(SPEC `ns69_h c` NS_PF_COVCLASS_CLEV_GAP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `M:num` (LABEL_TAC "gap"))] THEN
  ABBREV_TAC `Q0 = (&5 * (&12 + &6 pow M)) pow (LENGTH(bl:num list)) *
                   (C0 * &2 rpow abs alpha * &9 pow b0)` THEN
  SUBGOAL_THEN `&0 <= Q0` ASSUME_TAC THENL
   [EXPAND_TAC "Q0" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RPOW_POS_LE; REAL_POW_LE; REAL_ARITH `&0 <= &2 /\ &0 <= &9`]];
    ALL_TAC] THEN
  EXISTS_TAC `&5 * abs Kk * Q0` THEN EXISTS_TAC `b0:num` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `R = ns_beps (ns69_h c) n rpow alpha * (ns_bS n * ns_shelld c x) pow b0 * ns_shellw c x` THEN
  SUBGOAL_THEN `&0 <= R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[ns_bS; REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bl:num list`; `ns_ldom (ns69_h c)`;
                 `\l p. (kap:num->num->real) n l %
                        (B:num->real^(3,2)finite_sum->real^N) l (ns_pf_covclass_lmap (ns69_h c) n l p)`;
                 `{l | n0 <= l /\ l <= n + 2 /\ n <= l + 2}`] NS_PF_CLASSES_ITERATED_PARTIAL_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_COVCLASS_RN_FINITE] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    BETA_TAC THEN USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum {l | n0 <= l /\ l <= n + 2 /\ n <= l + 2} (\l. abs Kk * Q0 * R)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SIMP_TAC[SUM_CONST; NS_PF_COVCLASS_RN_FINITE] THEN
    MP_TAC(SPECL [`n0:num`; `n:num`] NS_PF_COVCLASS_RN_CARD) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= abs Kk * Q0 * R` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&5 * abs Kk * Q0) * R = &5 * (abs Kk * Q0 * R)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[NS_PF_COVCLASS_RN_FINITE] THEN
  X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`bl:num list`; `ns_ldom (ns69_h c)`; `(kap:num->num->real) n l`;
                 `\p. (B:num->real^(3,2)finite_sum->real^N) l (ns_pf_covclass_lmap (ns69_h c) n l p)`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!q. ~((B:num->real^(3,2)finite_sum->real^N) l q = vec 0)
                      ==> q IN ns_ldom (ns69_h c) /\ &1 / &2 <= ns_qs (ns69_h c) (fstcart q) /\
                          ns_qs (ns69_h c) (fstcart q) <= &2` ASSUME_TAC THENL
     [USE_THEN "sup1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `B:num->real^(3,2)finite_sum->real^N`;
                   `n:num`; `l:num`; `&1`] NS_PF_COVCLASS_TERM_SMOOTH) THEN
    ASM_REWRITE_TAC[VECTOR_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Kk:real` THEN
    CONJ_TAC THENL [USE_THEN "kb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `B:num->real^(3,2)finite_sum->real^N`;
                 `n:num`; `l:num`; `M:num`; `bl:num list`; `C0:real`; `b0:num`;
                 `x:real^(3,2)finite_sum`] NS_PF_COVCLASS_TERM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "gap" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      USE_THEN "sup1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`lst:num list`; `y:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      REMOVE_THEN "ub" (MP_TAC o SPECL [`lst:num list`; `l:num`; `y:real^(3,2)finite_sum`]) THEN
      ASM_REWRITE_TAC[NS_PF_CLASSES_DIM5];
      UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) bl` THEN
      REWRITE_TAC[NS_PF_CLASSES_DIM5]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `l:num`; `alpha:real`; `C0:real`; `b0:num`;
                `x:real^(3,2)finite_sum`] NS_PF_COVCLASS_SCALE_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  EXPAND_TAC "Q0" THEN EXPAND_TAC "R" THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_COVCLASS_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: the band sums of products of cut amplitudes (class, support, *)
(* descent), the reading of the label sum of NS_PF_STATE_COV_IDENTITY as the *)
(* cross-band sum on the chart domain, and NS_PF_COVCLASS_BILINEAR.          *)
(* ========================================================================= *)

(* The slow support lies in 1/2 <= q/Q <= 2 on the chart domain.            *)
let NS_PF_COVCLASS_KSTAR_QS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab x.
     ns69_setup c g us /\ x IN ns_Kstar c g lab /\ x IN ns_cdom (ns69_h c)
     ==> &1 / &2 <= ns_qs (ns69_h c) x /\ ns_qs (ns69_h c) x <= &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  SUBGOAL_THEN
   `ns_Kstar c g lab SUBSET
    ((:real^3) DIFF {x | x IN ns_cdom (ns69_h c) /\
                         (\x. lift(ns_qs (ns69_h c) x)) x IN
                         ({y:real^1 | y$1 < &1 / &2} UNION {y | &2 < y$1})})`
  MP_TAC THENL
   [REWRITE_TAC[ns_Kstar] THEN MATCH_MP_TAC CLOSURE_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_UNION; GSYM drop; LIFT_DROP; ns_lcut;
                  REAL_ENTIRE; DE_MORGAN_THM] THEN
      X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN
      UNDISCH_TAC `ns_dyadic_profile (ns69g_chi g)` THEN REWRITE_TAC[ns_dyadic_profile] THEN
      DISCH_THEN(MP_TAC o SPEC `ns_qs (ns69_h c) y` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISJ2_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[closed; SET_RULE `(:real^3) DIFF ((:real^3) DIFF s) = s`] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[NS_PF_CLASSES_QS_SMOOTH];
        REWRITE_TAC[SUBSET; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[]];
      MATCH_MP_TAC NS_PF_CLASSES_OPEN_CDOM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC OPEN_UNION THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; IN_ELIM_THM; IN_UNION; GSYM drop; LIFT_DROP] THEN
  REAL_ARITH_TAC);;

(* Bands at least three apart.                                              *)
let NS_PF_COVCLASS_BQ_FAR = prove
 (`!n l. (n + 3 <= l ==> &8 <= ns_bQ n / ns_bQ l) /\
         (l + 3 <= n ==> ns_bQ n / ns_bQ l <= &1 / &8)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bQ; real_div; REAL_INV_INV] THEN
  SUBGOAL_THEN `&0 < &2 pow n /\ &0 < &2 pow l` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow (n + 3)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_ADD] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `&8 * &2 pow l <= &2 pow n` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow (l + 3)` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_ADD] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      REAL_ARITH_TAC]]);;

(* A cut amplitude read through the chart change of a band at distance >= 3 *)
(* vanishes on the chart domain.                                             *)
let NS_PF_COVCLASS_FAR_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N)
    lab n p.
     ns69_setup c g us /\ ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\
     p IN ns_ldom (ns69_h c) /\ ~(ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2)
     ==> a lab (ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`; `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N`;
                 `lab:num#(int#int#int)#bool`;
                 `ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p`] NS_PF_COVCLASS_CUT_COORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `fstcart(ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p)`] NS_PF_COVCLASS_KSTAR_QS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `ns_lband lab`; `p:real^(3,2)finite_sum`] NS_PF_COVCLASS_SHELL_LMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `inv(&4) < ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum)) /\
                ns_qs (ns69_h c) (fstcart p) < &4`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `ns_lband lab`] NS_PF_COVCLASS_BQ_FAR) THEN
  MP_TAC(SPECL [`n:num`; `ns_lband lab`] NS_PF_COVCLASS_BQ_RATIO) THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_bQ n / ns_bQ (ns_lband lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `r = ns_bQ n / ns_bQ (ns_lband lab)` THEN
  ABBREV_TAC `u = ns_qs (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` THEN
  ASM_CASES_TAC `n + 3 <= ns_lband lab` THENL
   [SUBGOAL_THEN `&8 <= r` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&8 * u <= r * u` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_lband lab + 3 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r <= &1 / &8` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `r * u <= &1 / &8 * u` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* The lifted chart point of the angle-zero physical point of a chart point. *)
let NS_PF_COVCLASS_LPT2_LMAP = prove
 (`!h n l (p:real^(3,2)finite_sum).
     p IN ns_ldom h
     ==> ns_lpt2 h l (ns_cpoint h n p (&0)) (ns_Jipow (ns_clev h n) (sndcart p)) =
         ns_pf_covclass_lmap h n l p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_lpt2; ns_pf_covclass_lmap; NS_PF_POLAR_CPOINT_POL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_PF_POLAR_MER_POL THEN REWRITE_TAC[NS_PF_LABELS_UNCHART] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT; NS_PF_LABELS_BQ_POS]);;

(* ------------------------------------------------------------------------- *)
(* The band sums of products of cut amplitudes.                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_BAND_MCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us P (Hs:int->bool) alpha beta
    (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ FINITE Hs /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     (!m. m IN Hs
          ==> ns_wcls_cut c g P alpha (\lab. a lab m) /\ ns_wcls_cut c g P beta (\lab. b lab m))
     ==> ns_mcls c (ns69g_n0 g) (alpha + beta)
           (\l q. vsum Hs (\m. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = l}
                                    (\lab. lift(Re(a lab m q * cnj(b lab m q))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wc")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_COVCLASS_MCLS_VSUM THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN BETA_TAC THEN
  USE_THEN "wc" (MP_TAC o C MATCH_MP (ASSUME `(m:int) IN Hs`)) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THEN
  EXISTS_TAC `\n (p:real^(3,2)finite_sum).
                lift(sum {lab | lab IN ns_labels c g /\ ns_lband lab = n /\ p IN ns_Edom c g lab}
                         (\lab. Re((a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p *
                                   cnj((b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p))))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `beta:real`;
                   `\lab:num#(int#int#int)#bool. (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                   `\lab:num#(int#int#int)#bool. (b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`]
                  NS_PF_CLASSES_MCLS_ZERO_HARMONIC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `\lab:num#(int#int#int)#bool. (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                 `\lab:num#(int#int#int)#bool. (b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                 `n:num`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_ZH_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

let NS_PF_COVCLASS_BAND_SUPPORT = prove
 (`!(c:ns69ctx) (g:ns69geo) us P (Hs:int->bool) alpha beta
    (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) l q.
     ns69_setup c g us /\
     (!m. m IN Hs
          ==> ns_wcls_cut c g P alpha (\lab. a lab m) /\ ns_wcls_cut c g P beta (\lab. b lab m)) /\
     ~(vsum Hs (\m. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = l}
                         (\lab. lift(Re(a lab m q * cnj(b lab m q))))) = vec 0)
     ==> q IN ns_ldom (ns69_h c) /\ &1 / &2 <= ns_qs (ns69_h c) (fstcart q) /\
         ns_qs (ns69_h c) (fstcart q) <= &2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wc") ASSUME_TAC)) THEN
  SUBGOAL_THEN `?m lab. m IN Hs /\ lab IN ns_labels c g /\
                        ~((a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q = vec 0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(vsum Hs (\m. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = l}
                  (\lab. lift(Re((a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q *
                                 cnj((b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q))))) = vec 0)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q = Cx(&0)`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; RE_CX; LIFT_NUM];
    ALL_TAC] THEN
  USE_THEN "wc" (MP_TAC o C MATCH_MP (ASSUME `(m:int) IN Hs`)) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `alpha:real`;
                 `\lab:num#(int#int#int)#bool. (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                 `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_COVCLASS_CUT_COORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_COVCLASS_KSTAR_QS THEN
  MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM]);;

let NS_PF_COVCLASS_BAND_CDESC = prove
 (`!(c:ns69ctx) (g:ns69geo) P (Hs:int->bool) alpha beta
    (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) l n k q.
     (!m. m IN Hs
          ==> ns_wcls_cut c g P alpha (\lab. a lab m) /\ ns_wcls_cut c g P beta (\lab. b lab m)) /\
     l <= n + 2 /\ n <= l + 2 /\ ns_zvec k /\
     ns_chart (ns69_h c) n (ns_unchart (ns69_h c) l (fstcart q)) IN ns_cdom (ns69_h c)
     ==> vsum Hs (\m. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = l}
                           (\lab. lift(Re(a lab m (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n -
                                                                         ns_clev (ns69_h c) l) k) q) *
                                          cnj(b lab m (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n -
                                                                         ns_clev (ns69_h c) l) k) q)))))) =
         vsum Hs (\m. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = l}
                           (\lab. lift(Re(a lab m q * cnj(b lab m q)))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wc") STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  USE_THEN "wc" (MP_TAC o C MATCH_MP (ASSUME `(m:int) IN Hs`)) THEN
  REWRITE_TAC[ns_wcls_cut] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT2 o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[ns_cdesc] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `q:real^(3,2)finite_sum`; `k:real^2`]) THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(SPECL [`n:num`; `q:real^(3,2)finite_sum`; `k:real^2`] th2) THEN MP_TAC th1)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

print_string "NS_PF_COVCLASS_F8A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: the label sum of NS_PF_STATE_COV_IDENTITY as the cross-band  *)
(* sum (on the chart domain), NS_PF_COVCLASS_BILINEAR, NS_PF_STATE_COV_CLASS. *)
(* ========================================================================= *)

let NS_PF_COVCLASS_LABELS_BANDS_FINITE = prove
 (`!(c:ns69ctx) (g:ns69geo) s.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE s
     ==> FINITE {lab | lab IN ns_labels c g /\ ns_lband lab IN s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE (s:num->bool)` THEN SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; EMPTY_GSPEC; FINITE_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{lab | lab IN ns_labels c g /\ ns_lband lab IN x INSERT s} =
                {lab | lab IN ns_labels c g /\ ns_lband lab = x} UNION
                {lab | lab IN ns_labels c g /\ ns_lband lab IN s}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ASM_SIMP_TAC[FINITE_UNION; NS_PF_CLASSES_LABELS_FINITE]]);;

let NS_PF_COVCLASS_BIL_IDENTITY = prove
 (`!(c:ns69ctx) (g:ns69geo) us P (Hs:int->bool) alpha beta
    (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) n p.
     ns69_setup c g us /\ FINITE Hs /\
     (!m. m IN Hs
          ==> ns_wcls_cut c g P alpha (\lab. a lab m) /\ ns_wcls_cut c g P beta (\lab. b lab m)) /\
     p IN ns_ldom (ns69_h c)
     ==> lift(sum (ns_labs_at c g (ns_cpoint (ns69_h c) n p (&0))
                                 (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))
                (\lab. (ns_bQ n rpow ns_aexp (ns69_h c) *
                        ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))) pow 2 *
                       sum Hs (\m. Re(a lab m (ns_lpt2 (ns69_h c) (ns_lband lab)
                                                 (ns_cpoint (ns69_h c) n p (&0))
                                                 (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))) *
                                      cnj(b lab m (ns_lpt2 (ns69_h c) (ns_lband lab)
                                                 (ns_cpoint (ns69_h c) n p (&0))
                                                 (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))))))) =
         vsum {l | ns69g_n0 g <= l /\ l <= n + 2 /\ n <= l + 2}
              (\l. (ns_bQ n rpow ns_aexp (ns69_h c) * ns_bQ l rpow (--(ns_aexp (ns69_h c)))) pow 2 %
                   vsum Hs (\m. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = l}
                                     (\lab. lift(Re(a lab m (ns_pf_covclass_lmap (ns69_h c) n l p) *
                                                    cnj(b lab m (ns_pf_covclass_lmap (ns69_h c) n l p)))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "wc") ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  SUBGOAL_THEN `!l. ns_lpt2 (ns69_h c) l (ns_cpoint (ns69_h c) n p (&0))
                      (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)) =
                    ns_pf_covclass_lmap (ns69_h c) n l p` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_COVCLASS_LPT2_LMAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_labs_at] THEN
  ABBREV_TAC `R = {l | ns69g_n0 g <= l /\ l <= n + 2 /\ n <= l + 2}` THEN
  ABBREV_TAC
   `Fl = \lab. (ns_bQ n rpow ns_aexp (ns69_h c) *
                ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))) pow 2 *
               sum Hs (\m. Re((a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
                                 (ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p) *
                              cnj((b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
                                 (ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p))))` THEN
  (* A label term vanishes as soon as the a-amplitudes vanish at its point. *)
  SUBGOAL_THEN
   `!lab. (!m. m IN Hs ==>
               (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
                 (ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p) = vec 0)
          ==> Fl lab = &0` (LABEL_TAC "fz") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Fl" THEN BETA_TAC THEN
    MATCH_MP_TAC(REAL_RING `y = &0 ==> x * y = &0`) THEN MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {lab | lab IN ns_labels c g /\
               ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p IN ns_Edom c g lab} Fl =
    sum {lab | lab IN ns_labels c g /\ ns_lband lab IN R} Fl` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `sum ({lab | lab IN ns_labels c g /\
                            ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p IN ns_Edom c g lab} INTER
                     {lab | lab IN ns_labels c g /\ ns_lband lab IN R}) Fl` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      STRIP_TAC THEN USE_THEN "fz" MATCH_MP_TAC THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(ns_lband lab IN R)` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ns69g_n0 g <= ns_lband lab` MP_TAC THENL
       [UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
      USE_THEN "wc" (MP_TAC o C MATCH_MP (ASSUME `(m:int) IN Hs`)) THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                     `alpha:real`;
                     `\lab:num#(int#int#int)#bool. (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                     `lab:num#(int#int#int)#bool`; `n:num`; `p:real^(3,2)finite_sum`]
                    NS_PF_COVCLASS_FAR_ZERO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "fz" MATCH_MP_TAC THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    USE_THEN "wc" (MP_TAC o C MATCH_MP (ASSUME `(m:int) IN Hs`)) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `\lab:num#(int#int#int)#bool. (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                   `lab:num#(int#int#int)#bool`;
                   `ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p`] NS_PF_CLASSES_CUT_EDOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {lab | lab IN ns_labels c g /\ ns_lband lab IN R} Fl =
    sum R (\l. sum {lab | lab IN ns_labels c g /\ ns_lband lab = l} Fl)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ns_lband`; `Fl:num#(int#int#int)#bool->real`;
                   `{lab | lab IN ns_labels c g /\ ns_lband lab IN R}`; `R:num->bool`] SUM_GROUP) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_COVCLASS_LABELS_BANDS_FINITE THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; EXPAND_TAC "R" THEN REWRITE_TAC[NS_PF_COVCLASS_RN_FINITE]];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [LIFT_SUM] THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN BETA_TAC THEN
  EXPAND_TAC "Fl" THEN
  SUBGOAL_THEN
   `sum {lab | lab IN ns_labels c g /\ ns_lband lab = l}
        (\lab. (ns_bQ n rpow ns_aexp (ns69_h c) *
                ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))) pow 2 *
               sum Hs (\m. Re((a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
                                 (ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p) *
                              cnj((b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
                                 (ns_pf_covclass_lmap (ns69_h c) n (ns_lband lab) p))))) =
    sum {lab | lab IN ns_labels c g /\ ns_lband lab = l}
        (\lab. (ns_bQ n rpow ns_aexp (ns69_h c) * ns_bQ l rpow (--(ns_aexp (ns69_h c)))) pow 2 *
               sum Hs (\m. Re(a lab m (ns_pf_covclass_lmap (ns69_h c) n l p) *
                              cnj(b lab m (ns_pf_covclass_lmap (ns69_h c) n l p)))))` SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL; LIFT_CMUL] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`\(lab:num#(int#int#int)#bool) (m:int).
                   Re((a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
                         (ns_pf_covclass_lmap (ns69_h c) n l p) *
                      cnj((b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
                         (ns_pf_covclass_lmap (ns69_h c) n l p)))`;
                 `{lab | lab IN ns_labels c g /\ ns_lband lab = l}`; `Hs:int->bool`] SUM_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CLASSES_LABELS_FINITE THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_SUM; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The quantitative bilinear form.                                           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_COVCLASS_BILINEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us P (Hs:int->bool) alpha beta
     (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
     (b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ FINITE Hs /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     (!m. m IN Hs
          ==> ns_wcls_cut c g P alpha (\lab. a lab m) /\ ns_wcls_cut c g P beta (\lab. b lab m))
     ==> ns_mcls c (ns69g_n0 g) (alpha + beta)
           (\n p. lift(sum (ns_labs_at c g (ns_cpoint (ns69_h c) n p (&0))
                                          (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))
                     (\lab. (ns_bQ n rpow ns_aexp (ns69_h c) *
                             ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))) pow 2 *
                            sum Hs (\m. Re(a lab m (ns_lpt2 (ns69_h c) (ns_lband lab)
                                                      (ns_cpoint (ns69_h c) n p (&0))
                                                      (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))) *
                                           cnj(b lab m (ns_lpt2 (ns69_h c) (ns_lband lab)
                                                      (ns_cpoint (ns69_h c) n p (&0))
                                                      (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  MP_TAC(ISPECL
   [`c:ns69ctx`; `ns69g_n0 g`; `alpha + beta:real`;
    `\l (q:real^(3,2)finite_sum).
       vsum Hs (\m. vsum {lab | lab IN ns_labels c g /\ ns_lband lab = l}
                         (\lab. lift(Re((a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q *
                                        cnj((b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q)))))`;
    `\n l. (ns_bQ n rpow ns_aexp (ns69_h c) * ns_bQ l rpow (--(ns_aexp (ns69_h c)))) pow 2`;
    `&16`] NS_PF_COVCLASS_CROSS_MCLS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COVCLASS_BAND_MCLS THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `P:num#(int#int#int)#bool->real->real`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`l:num`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_COVCLASS_BAND_SUPPORT THEN
      MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                            `Hs:int->bool`; `alpha:real`; `beta:real`;
                            `a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `l:num`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`l:num`; `n:num`; `k:real^2`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_COVCLASS_BAND_CDESC THEN
      MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_COVCLASS_KAP_BOUND THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THEN EXISTS_TAC (rand(concl th)) THEN
                       ASM_REWRITE_TAC[th]) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `Hs:int->bool`; `alpha:real`; `beta:real`;
                 `a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `n:num`; `p:real^(3,2)finite_sum`] NS_PF_COVCLASS_BIL_IDENTITY) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The covariance classes of a state.                                        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_STATE_COV_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us P (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ 6 <= ns69g_n0 g /\
    ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    (!m. m IN Hs ==> --m IN Hs) /\
    (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
    (!lab v. &0 < P lab v /\ P lab v <= &1) /\
    (!m i. m IN Hs /\ 1 <= i /\ i <= 3
           ==> ns_wcls c g P (&1 / &2) (\lab. ns_vamp c g us wpot lab m i))
    ==> !i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
              ==> ?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `6` THEN ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COVCLASS_SETUP_FACTS) THEN
  SUBGOAL_THEN
   `FINITE (Hs:int->bool) /\
    (!m i. m IN Hs /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) (&0)
                 (\lab. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_st_regular] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m k. m IN Hs /\ 1 <= k /\ k <= 3
          ==> ns_wcls_cut c g P (&1 / &2) (\lab. ns_vamp c g us wpot lab m k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_VAMP_CUT THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `&1 / &2 + &1 / &2` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`;
                 `Hs:int->bool`; `&1 / &2`; `&1 / &2`;
                 `\lab (m:int). ns_vamp c g us wpot lab m i`;
                 `\lab (m:int). ns_vamp c g us wpot lab m j`] NS_PF_COVCLASS_BILINEAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THEN EXISTS_TAC (rand(concl th)) THEN
                       ASM_REWRITE_TAC[th]) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`;
                `i:num`; `j:num`] NS_PF_STATE_COV_IDENTITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

print_string "NS_PF_COVCLASS_F9_LOADED\n";;

