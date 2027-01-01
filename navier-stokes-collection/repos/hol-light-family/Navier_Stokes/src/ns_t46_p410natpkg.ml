(* ========================================================================= *)
(* Unit ns_t46_p410natpkg: NS_T46P410B_NATPKG, the generic natural-profile   *)
(* package for the first collar (a piece of the proof of NS_T46P410_B3B6).   *)
(* Base: ns_t46_p410b_core2.ml.                                              *)
(*                                                                           *)
(* Fragment f0: generic tools.  Bounds, positive minima and Lipschitz        *)
(* constants in X of profiles smooth near a closed strip; a smoothness       *)
(* tactic for lift-expressions; open superlevel sets; bs^2 without sqrt.    *)
(* ========================================================================= *)

needs "src/ns_t46_p410b_core2.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_T46P410NP_BOUND2 = prove
 (`!V (f:real->real->real) a b.
     open V /\ smooth_map_on V (\w:real^2. lift(f (w$1) (w$2))) /\ ns_bp_cstrip a b SUBSET V
     ==> ?B. &0 <= B /\ !x eta. a <= x /\ x <= b /\ abs eta <= &1 ==> abs(f x eta) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:real^2. lift(f (w$1) (w$2))`; `V:real^2->bool`; `ns_bp_cstrip a b`;
                 `[]:num list`] NS_T46L49X_ITERATED_PARTIAL_BOUNDED) THEN
  ASM_REWRITE_TAC[NS_T46L49X_CSTRIP_COMPACT; iterated_partial] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN EXISTS_TAC `abs B` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
  REWRITE_TAC[NS_T46L49X_IN_CSTRIP; VECTOR_2; NORM_LIFT] THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let NS_T46P410NP_MIN2 = prove
 (`!V (f:real->real->real) a b.
     open V /\ smooth_map_on V (\w:real^2. lift(f (w$1) (w$2))) /\ ns_bp_cstrip a b SUBSET V /\
     a <= b /\ (!x eta. a <= x /\ x <= b /\ abs eta <= &1 ==> &0 < f x eta)
     ==> ?m. &0 < m /\ !x eta. a <= x /\ x <= b /\ abs eta <= &1 ==> m <= f x eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:real^2. (f:real->real->real) (w$1) (w$2)`; `ns_bp_cstrip a b`]
                CONTINUOUS_ATTAINS_INF) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_T46L49X_CSTRIP_COMPACT] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `vector[a; &0]:real^2` THEN
      REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:real^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "INF") o BETA_RULE)) THEN
  EXISTS_TAC `(f:real->real->real) ((w0:real^2)$1) (w0$2)` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(w0:real^2) IN ns_bp_cstrip a b` THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM];
    REPEAT STRIP_TAC THEN USE_THEN "INF" (MP_TAC o SPEC `vector[x;eta]:real^2`) THEN
    REWRITE_TAC[NS_T46L49X_IN_CSTRIP; VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let NS_T46P410NP_LIP2 = prove
 (`!V (f:real->real->real) a b.
     open V /\ smooth_map_on V (\w:real^2. lift(f (w$1) (w$2))) /\ ns_bp_cstrip a b SUBSET V
     ==> ?M. &0 <= M /\
             !x1 x2 eta. a <= x1 /\ x1 <= x2 /\ x2 <= b /\ abs eta <= &1
                         ==> abs(f x2 eta - f x1 eta) <= M * (x2 - x1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `\w:real^2. lift(f (w$1) (w$2))`; `a:real`; `b:real`]
                NS_T46P410B_X_LIP) THEN
  ASM_REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP]);;

(* Smoothness of lift-expressions built from smooth pieces.                  *)
let NS_T46P410NP_SMOOTH_TAC =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_ACCEPT_TAC NS_T46P410_SL_CONST ORELSE
          MATCH_MP_TAC NS_T46P410_SL_ADD ORELSE MATCH_MP_TAC NS_T46P410_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46P410_SL_MUL ORELSE MATCH_MP_TAC NS_T46P410_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46P410_SL_POW ORELSE MATCH_MP_TAC NS_T46P410_SL_DIV ORELSE
          MATCH_MP_TAC NS_T46P410_SL_COORD ORELSE MATCH_MP_TAC NS_T46P410_SL_DROP) THEN
         REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];;

(* bs^2 = 2 X U_X^2 / F^2 for X > 0 (no square root).                        *)
let NS_T46P410NP_BS2 = prove
 (`!(Fp:real^2->real^1) (U:real^2->real^1) X eta.
     &0 < X /\ ~(ns_pv Fp X eta = &0)
     ==> ns_profbs Fp U X eta pow 2 = &2 * X * ns_pX U X eta pow 2 / ns_pv Fp X eta pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_profbs; ns_profE] THEN
  REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL] THEN
  SUBGOAL_THEN `sqrt(&2 * X) pow 2 = &2 * X` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(ns_pv (Fp:real^2->real^1) X eta = &0)` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;

(* Open superlevel sets of continuous functions.                             *)
let NS_T46P410NP_OPEN_POS = prove
 (`!s (g:real^2->real).
     open s /\ smooth_map_on s (\w. lift(g w)) ==> open {w | w IN s /\ &0 < g w}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:real^2. lift(g w)`; `s:real^2->bool`; `{y:real^1 | y$1 > &0}`]
                CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; OPEN_HALFSPACE_COMPONENT_GT] THEN
  REWRITE_TAC[IN_ELIM_THM; LIFT_COMPONENT; real_gt]);;


(* ========================================================================= *)
(* Fragment f1: the profile quantities of p410b_nb are smooth on the box     *)
(* (star-shaped, Fn > 0); on the open set where X > 0 and a_n > 0 also the  *)
(* index v_n = a_n + bs_n^2 / a_n and (bs_n / a_n)^2 are smooth.            *)
(* ========================================================================= *)

let NS_T46P410NP_SMOOTH = prove
 (`!h (Pi0:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) a b e.
     a < &0 /\ &0 < b /\
     smooth_map_on (ns_bp_box a b e) Fn /\ smooth_map_on (ns_bp_box a b e) Un /\
     smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(Pi0(w$2))) /\
     (!w. w IN ns_bp_box a b e ==> &0 < drop(Fn w))
     ==> smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(ns_pv Un (w$1) (w$2))) /\
         smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(ns_peta Un (w$1) (w$2))) /\
         smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(ns_pv Fn (w$1) (w$2))) /\
         smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(ns_pv Fn (w$1) (w$2) pow 2)) /\
         smooth_map_on (ns_bp_box a b e)
           (\w:real^2. lift(&2 * ns_pv Fn (w$1) (w$2) * ns_peta Fn (w$1) (w$2))) /\
         smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(w$1 * ns_pX Un (w$1) (w$2))) /\
         smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(ns_profW h Un (w$1) (w$2))) /\
         smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(ns_profa Fn (w$1) (w$2))) /\
         smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(ns_profSq h Fn Un (w$1) (w$2))) /\
         smooth_map_on (ns_bp_box a b e)
           (\w:real^2. lift(ns_profSn h Un (p410_press Pi0 Fn) (w$1) (w$2))) /\
         smooth_map_on (ns_bp_box a b e)
           (\w:real^2. lift(&2 * w$1 * ns_pX Un (w$1) (w$2) pow 2 / ns_pv Fn (w$1) (w$2) pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `B = ns_bp_box a b e` THEN
  SUBGOAL_THEN `open (B:real^2->bool) /\ ns_bp_star B` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_SIMP_TAC[NS_T46P410_BOX_OPEN; NS_T46P410_BOX_STAR]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN B ==> ~(drop(Fn w) = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN B ==> ~(drop(Fn w) pow 2 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_EQ_0; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on B (\w:real^2. lift(ns_avg Un (w$1) (w$2))) /\
                smooth_map_on B (\w:real^2. lift(ns_avg_eta Un (w$1) (w$2)))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_AVG_ETA_EQ] THEN CONJ_TAC THEN MATCH_MP_TAC NS_AVG_SMOOTH THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_bp_star]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `B:real^2->bool`] NS_T46P410B_PRESS_PX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`h:real`; `B:real^2->bool`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `p410_press Pi0 (Fn:real^2->real^1)`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pv; ns_peta; ns_pX; ns_profW; ns_dd; ns_profa; ns_profSq; ns_profl;
              ns_profHc; NS_T46P410_VECTOR2_ETA] THEN
  NS_T46P410NP_SMOOTH_TAC);;

let NS_T46P410NP_VSMOOTH = prove
 (`!(Pi0:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) a b e V.
     a < &0 /\ &0 < b /\
     smooth_map_on (ns_bp_box a b e) Fn /\ smooth_map_on (ns_bp_box a b e) Un /\
     smooth_map_on (ns_bp_box a b e) (\w:real^2. lift(Pi0(w$2))) /\
     (!w. w IN ns_bp_box a b e ==> &0 < drop(Fn w)) /\
     V = {w:real^2 | w IN ns_bp_box a b e /\ &0 < w$1 /\ &0 < ns_profa Fn (w$1) (w$2)}
     ==> open V /\ V SUBSET ns_bp_box a b e /\
         smooth_map_on V
           (\w:real^2. lift(ns_profa Fn (w$1) (w$2) +
                            (&2 * w$1 * ns_pX Un (w$1) (w$2) pow 2 / ns_pv Fn (w$1) (w$2) pow 2) /
                            ns_profa Fn (w$1) (w$2))) /\
         smooth_map_on V
           (\w:real^2. lift((&2 * w$1 * ns_pX Un (w$1) (w$2) pow 2 / ns_pv Fn (w$1) (w$2) pow 2) /
                            ns_profa Fn (w$1) (w$2) pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `Pi0:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `a:real`; `b:real`; `e:real`] NS_T46P410NP_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `B = ns_bp_box a b e` THEN
  SUBGOAL_THEN `open (B:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[NS_T46P410_BOX_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `(V:real^2->bool) SUBSET B` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `open (V:real^2->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `open {w:real^2 | w IN B /\ &0 < w$1}` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`B:real^2->bool`; `\w:real^2. w$1`] NS_T46P410NP_OPEN_POS) THEN
      ASM_SIMP_TAC[NS_T46P410_SL_COORD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{w:real^2 | w IN B /\ &0 < w$1}`; `\w:real^2. ns_profa Fn (w$1) (w$2)`]
                  NS_T46P410NP_OPEN_POS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `B:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN V ==> ~(ns_profa Fn (w$1) (w$2) = &0) /\
                                      ~(ns_profa Fn (w$1) (w$2) pow 2 = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_POW_EQ_0; ARITH; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  UNDISCH_TAC `V = {w:real^2 | w IN B /\ &0 < w$1 /\ &0 < ns_profa Fn (w$1) (w$2)}` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `smooth_map_on V (\w:real^2. lift(ns_profa Fn (w$1) (w$2))) /\
                smooth_map_on V (\w:real^2. lift(&2 * w$1 * ns_pX Un (w$1) (w$2) pow 2 /
                                                 ns_pv Fn (w$1) (w$2) pow 2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `B:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_T46P410_SL_DIV THEN ASM_SIMP_TAC[NS_T46P410_SL_POW]]);;


(* ========================================================================= *)
(* Fragment f2: the constants by compactness on the closed strips            *)
(* [0, 4.1/Lam] x [-1,1] (sup bounds, the minimum of Fn) and                *)
(* [4/Lam, 4.1/Lam] x [-1,1] (Lipschitz constants in X, a_n, |bs_n / a_n|). *)
(* ========================================================================= *)

let NS_T46P410NP_NB_MONO = prove
 (`!h (Pi0:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) X Y eta Mb fm.
     p410b_nb h Pi0 Fn Un Y eta Mb fm /\ X <= Y ==> p410b_nb h Pi0 Fn Un X eta Mb fm`,
  REWRITE_TAC[p410b_nb] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410NP_ABS_LE_1_SQ = prove
 (`!t. abs t <= &1 + t pow 2`,
  GEN_TAC THEN MP_TAC(SPEC `abs t - &1 / &2` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `t:real` REAL_POW2_ABS) THEN REAL_ARITH_TAC);;

let NS_T46P410NP_CONSTS = prove
 (`!h (Pi0:real->real) Lam (Fn:real^2->real^1) (Un:real^2->real^1) e.
     &0 < h /\ h < &1 / &100 /\ &4 <= Lam /\ &0 < e /\
     smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) Un /\
     smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) (\w:real^2. lift(Pi0(w$2))) /\
     (!w. w IN ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e) ==> &0 < drop(Fn w)) /\
     (!X eta. &0 < X /\ X <= &41 / &10 / Lam /\ abs eta <= &1 ==> &0 < ns_profa Fn X eta)
     ==> ?Mb fm Lv.
           &1 <= Mb /\ &0 < fm /\ &0 <= Lv /\
           (!eta. abs eta <= &1 ==> p410b_nb h Pi0 Fn Un (&41 / &10 / Lam) eta Mb fm) /\
           (!p q eta. &4 / Lam <= p /\ p <= q /\ q <= &41 / &10 / Lam /\ abs eta <= &1
                      ==> abs(ns_pv Fn q eta - ns_pv Fn p eta) <= Mb * (q - p) /\
                          abs(ns_profa Fn q eta - ns_profa Fn p eta) <= Mb * (q - p) /\
                          abs(q * ns_pX Un q eta - p * ns_pX Un p eta) <= Mb * (q - p) /\
                          abs((ns_profa Fn q eta +
                               ns_profbs Fn Un q eta pow 2 / ns_profa Fn q eta) -
                              (ns_profa Fn p eta +
                               ns_profbs Fn Un p eta pow 2 / ns_profa Fn p eta)) <= Lv * (q - p)) /\
           (!p eta. &4 / Lam <= p /\ p <= &41 / &10 / Lam /\ abs eta <= &1
                    ==> ns_profa Fn p eta <= Mb /\
                        abs(ns_profbs Fn Un p eta / ns_profa Fn p eta) <= Mb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam /\ &4 / Lam <= &41 / &10 / Lam /\ &0 <= &41 / &10 / Lam`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_LE_DIV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Xb = &41 / &10 / Lam` THEN
  ABBREV_TAC `B = ns_bp_box (--e) (Xb + e) (&1 + e)` THEN
  SUBGOAL_THEN `open (B:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[NS_T46P410_BOX_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) Xb SUBSET B /\ ns_bp_cstrip (&4 / Lam) Xb SUBSET B`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[SUBSET; ns_bp_cstrip; ns_bp_box; IN_ELIM_THM] THEN
    CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`&0 < e`; `&0 < &4 / Lam`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `--e`; `Xb + e`; `&1 + e`] NS_T46P410NP_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&0 < e`; `&0 <= Xb`] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `--e`; `Xb + e`; `&1 + e`;
                `{w:real^2 | w IN B /\ &0 < w$1 /\ &0 < ns_profa Fn (w$1) (w$2)}`]
               NS_T46P410NP_VSMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`&0 < e`; `&0 <= Xb`] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  ABBREV_TAC `V2 = {w:real^2 | w IN B /\ &0 < w$1 /\ &0 < ns_profa Fn (w$1) (w$2)}` THEN
  SUBGOAL_THEN `ns_bp_cstrip (&4 / Lam) Xb SUBSET V2` ASSUME_TAC THENL
   [EXPAND_TAC "V2" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&4 / Lam <= (w:real^2)$1 /\ w$1 <= Xb /\ abs(w$2) <= &1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w:real^2) IN ns_bp_cstrip (&4 / Lam) Xb` THEN
      REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      MAP_EVERY UNDISCH_TAC [`&0 < &4 / Lam`; `&4 / Lam <= (w:real^2)$1`] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`&0 < &4 / Lam`; `&4 / Lam <= (w:real^2)$1`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* sup bounds on [0, Xb] *)
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_pv (Un:real^2->real^1)`; `&0`; `Xb:real`]
                NS_T46P410NP_BOUND2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_peta (Un:real^2->real^1)`; `&0`; `Xb:real`]
                NS_T46P410NP_BOUND2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `\X eta. ns_pv (Fn:real^2->real^1) X eta pow 2`; `&0`; `Xb:real`]
                NS_T46P410NP_BOUND2) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b3:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`;
                 `\X eta. &2 * ns_pv (Fn:real^2->real^1) X eta * ns_peta Fn X eta`; `&0`; `Xb:real`]
                NS_T46P410NP_BOUND2) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b4:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `\X eta. X * ns_pX (Un:real^2->real^1) X eta`; `&0`; `Xb:real`]
                NS_T46P410NP_BOUND2) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b5:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_profW h (Un:real^2->real^1)`; `&0`; `Xb:real`]
                NS_T46P410NP_BOUND2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b6:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_profa (Fn:real^2->real^1)`; `&0`; `Xb:real`]
                NS_T46P410NP_BOUND2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b7:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_profSq h (Fn:real^2->real^1) Un`; `&0`; `Xb:real`]
                NS_T46P410NP_BOUND2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b8:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_profSn h (Un:real^2->real^1) (p410_press Pi0 Fn)`; `&0`;
                 `Xb:real`] NS_T46P410NP_BOUND2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b9:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_pv (Fn:real^2->real^1)`; `&0`; `Xb:real`]
                NS_T46P410NP_BOUND2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `bF:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`V2:real^2->bool`;
                 `\X eta. (&2 * X * ns_pX (Un:real^2->real^1) X eta pow 2 /
                           ns_pv (Fn:real^2->real^1) X eta pow 2) / ns_profa Fn X eta pow 2`;
                 `&4 / Lam`; `Xb:real`] NS_T46P410NP_BOUND2) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `bR:real` STRIP_ASSUME_TAC)] THEN
  (* the minimum of Fn *)
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_pv (Fn:real^2->real^1)`; `&0`; `Xb:real`]
                NS_T46P410NP_MIN2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ns_bp_cstrip (&0) Xb SUBSET B` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NS_T46L49X_IN_CSTRIP];
    DISCH_THEN(X_CHOOSE_THEN `fm:real` STRIP_ASSUME_TAC)] THEN
  (* Lipschitz constants on [4/Lam, Xb] *)
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_pv (Fn:real^2->real^1)`; `&4 / Lam`; `Xb:real`]
                NS_T46P410NP_LIP2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `L1:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `ns_profa (Fn:real^2->real^1)`; `&4 / Lam`; `Xb:real`]
                NS_T46P410NP_LIP2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `L2:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `\X eta. X * ns_pX (Un:real^2->real^1) X eta`; `&4 / Lam`;
                 `Xb:real`] NS_T46P410NP_LIP2) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `L3:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`V2:real^2->bool`;
                 `\X eta. ns_profa (Fn:real^2->real^1) X eta +
                          (&2 * X * ns_pX (Un:real^2->real^1) X eta pow 2 /
                           ns_pv Fn X eta pow 2) / ns_profa Fn X eta`;
                 `&4 / Lam`; `Xb:real`] NS_T46P410NP_LIP2) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `Lv:real` STRIP_ASSUME_TAC)] THEN
  (* positivity of Fn on the strip *)
  SUBGOAL_THEN `!x eta. &0 <= x /\ x <= Xb /\ abs eta <= &1 ==> &0 < ns_pv (Fn:real^2->real^1) x eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `fm:real` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`&1 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + bF + L1 + L2 + L3 + (&1 + bR)`;
    `fm:real`; `Lv:real`] THEN
  ABBREV_TAC `Mb = &1 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + bF + L1 + L2 + L3 + (&1 + bR)` THEN
  SUBGOAL_THEN `&1 <= Mb /\ b1 <= Mb /\ b2 <= Mb /\ b3 <= Mb /\ b4 <= Mb /\ b5 <= Mb /\
                b6 <= Mb /\ b7 <= Mb /\ b8 <= Mb /\ b9 <= Mb /\ bF <= Mb /\ L1 <= Mb /\
                L2 <= Mb /\ L3 <= Mb /\ &1 + bR <= Mb` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Mb" THEN
    MAP_EVERY UNDISCH_TAC [`&0 <= b1`; `&0 <= b2`; `&0 <= b3`; `&0 <= b4`; `&0 <= b5`;
                           `&0 <= b6`; `&0 <= b7`; `&0 <= b8`; `&0 <= b9`; `&0 <= bF`;
                           `&0 <= L1`; `&0 <= L2`; `&0 <= L3`; `&0 <= bR`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `eta:real` THEN DISCH_TAC THEN REWRITE_TAC[p410b_nb] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b1:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b2:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b3:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b4:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b5:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b6:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b7:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b8:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b9:real` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `bF:real` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `!x b. abs x <= b ==> x <= b`) THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`p:real`; `q:real`; `eta:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= q - p` ASSUME_TAC THENL
     [UNDISCH_TAC `p:real <= q` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `L1 * (q - p)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `L2 * (q - p)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `L3 * (q - p)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `ns_profbs Fn Un q eta pow 2 = &2 * q * ns_pX Un q eta pow 2 / ns_pv Fn q eta pow 2 /\
        ns_profbs Fn Un p eta pow 2 = &2 * p * ns_pX Un p eta pow 2 / ns_pv Fn p eta pow 2`
      (fun th -> REWRITE_TAC[th]) THENL
       [SUBGOAL_THEN `&0 < p /\ &0 < q /\ p <= Xb /\ &0 <= p /\ &0 <= q` STRIP_ASSUME_TAC THENL
         [MAP_EVERY UNDISCH_TAC [`&0 < &4 / Lam`; `&4 / Lam <= p`; `p <= q`; `q <= Xb`] THEN
          REAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `&0 < ns_pv (Fn:real^2->real^1) p eta /\ &0 < ns_pv Fn q eta`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        CONJ_TAC THEN MATCH_MP_TAC NS_T46P410NP_BS2 THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
        ASM_SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`p:real`; `eta:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= p /\ &0 < p` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < &4 / Lam`; `&4 / Lam <= p`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b7:real` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `!x b. abs x <= b ==> x <= b`) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 + bR` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&1 + (ns_profbs Fn Un p eta / ns_profa Fn p eta) pow 2` THEN
      REWRITE_TAC[NS_T46P410NP_ABS_LE_1_SQ] THEN
      MATCH_MP_TAC(REAL_ARITH `!a b. a <= b ==> &1 + a <= &1 + b`) THEN
      REWRITE_TAC[REAL_POW_DIV] THEN
      SUBGOAL_THEN `ns_profbs Fn Un p eta pow 2 = &2 * p * ns_pX Un p eta pow 2 / ns_pv Fn p eta pow 2`
      SUBST1_TAC THENL
       [MATCH_MP_TAC NS_T46P410NP_BS2 THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `!x b. abs x <= b ==> x <= b`) THEN ASM_SIMP_TAC[]]]);;


(* ========================================================================= *)
(* Fragment f3: the choice of d0 (X0 e^d0 = X0 + dl, dl small against the   *)
(* Lipschitz constant of v_n) and the assembly of NS_T46P410B_NATPKG.         *)
(* ========================================================================= *)

let NS_T46P410B_NATPKG = prove
 (`!h (Pi0:real->real) Lam (Fn:real^2->real^1) (Un:real^2->real^1) e.
     &0 < h /\ h < &1 / &100 /\ &4 <= Lam /\ &0 < e /\
     smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) Fn /\
     smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) Un /\
     smooth_map_on (ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e)) (\w:real^2. lift(Pi0(w$2))) /\
     (!w. w IN ns_bp_box (--e) (&41 / &10 / Lam + e) (&1 + e) ==> &0 < drop(Fn w)) /\
     (!X eta. &0 < X /\ X <= &41 / &10 / Lam /\ abs eta <= &1 ==> &0 < ns_profa Fn X eta) /\
     (!eta. abs eta <= &1
            ==> &23 / &10 <= ns_profa Fn (&4 / Lam) eta +
                             ns_profbs Fn Un (&4 / Lam) eta pow 2 / ns_profa Fn (&4 / Lam) eta)
     ==> ?Mb fm c d0.
           &1 <= Mb /\ &0 < fm /\ &0 < c /\ c <= &1 / &20 /\ &0 < d0 /\
           &4 / Lam * exp d0 <= &41 / &10 / Lam /\
           (!eta. abs eta <= &1 ==> p410b_nb h Pi0 Fn Un (&4 / Lam * exp d0) eta Mb fm) /\
           (!p q eta. &4 / Lam <= p /\ p <= q /\ q <= &4 / Lam * exp d0 /\ abs eta <= &1
                      ==> abs(ns_pv Fn q eta - ns_pv Fn p eta) <= Mb * (q - p) /\
                          abs(ns_profa Fn q eta - ns_profa Fn p eta) <= Mb * (q - p) /\
                          abs(q * ns_pX Un q eta - p * ns_pX Un p eta) <= Mb * (q - p)) /\
           (!p eta. &4 / Lam <= p /\ p <= &4 / Lam * exp d0 /\ abs eta <= &1
                    ==> &0 < ns_profa Fn p eta /\ ns_profa Fn p eta <= Mb /\
                        &2 + &2 * c <= ns_profa Fn p eta +
                                       ns_profbs Fn Un p eta pow 2 / ns_profa Fn p eta /\
                        abs(ns_profbs Fn Un p eta / ns_profa Fn p eta) <= Mb)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "APOS") (LABEL_TAC "V0")))))))))) THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `Lam:real`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                `e:real`] NS_T46P410NP_CONSTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Mb:real` (X_CHOOSE_THEN `fm:real` (X_CHOOSE_THEN `Lv:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "NB") (CONJUNCTS_THEN2 (LABEL_TAC "LIP") (LABEL_TAC "AB")))))))))
  THEN
  SUBGOAL_THEN `&0 < Lam /\ &0 < &4 / Lam` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `dl = min (&1 / (&10 * Lam)) (&1 / (&5 * (Lv + &1)))` THEN
  SUBGOAL_THEN `&0 < dl /\ dl <= &1 / (&10 * Lam) /\ Lv * dl <= &1 / &5` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dl" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
      MAP_EVERY UNDISCH_TAC [`&0 < Lam`; `&0 <= Lv`] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MIN_LE; REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Lv * (&1 / (&5 * (Lv + &1)))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_MIN_LE; REAL_LE_REFL];
        REWRITE_TAC[REAL_ARITH `Lv * (&1 / x) = Lv / x`] THEN
        SUBGOAL_THEN `&0 < &5 * (Lv + &1)` ASSUME_TAC THENL
         [UNDISCH_TAC `&0 <= Lv` THEN REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN UNDISCH_TAC `&0 <= Lv` THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam + dl <= &41 / &10 / Lam` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam + &1 / (&10 * Lam)` THEN CONJ_TAC THENL
     [UNDISCH_TAC `dl <= &1 / (&10 * Lam)` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Mb:real`; `fm:real`; `&1 / &20`; `log(&1 + dl / (&4 / Lam))`] THEN
  SUBGOAL_THEN `&0 < dl / (&4 / Lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp(log(&1 + dl / (&4 / Lam))) = &4 / Lam + dl` SUBST1_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + dl / (&4 / Lam)` ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < dl / (&4 / Lam)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[EXP_LOG] THEN REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN UNDISCH_TAC `&0 < dl / (&4 / Lam)` THEN REAL_ARITH_TAC;
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410NP_NB_MONO THEN
    EXISTS_TAC `&41 / &10 / Lam` THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`p:real`; `q:real`; `eta:real`] THEN STRIP_TAC THEN
    USE_THEN "LIP" (MP_TAC o SPECL [`p:real`; `q:real`; `eta:real`]) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`q <= &4 / Lam + dl`; `&4 / Lam + dl <= &41 / &10 / Lam`] THEN
      REAL_ARITH_TAC;
      SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`p:real`; `eta:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `p <= &41 / &10 / Lam` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`p <= &4 / Lam + dl`; `&4 / Lam + dl <= &41 / &10 / Lam`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "AB" (MP_TAC o SPECL [`p:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "APOS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`&0 < &4 / Lam`; `&4 / Lam <= p`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "LIP" (MP_TAC o SPECL [`&4 / Lam`; `p:real`; `eta:real`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LE_REFL];
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)] THEN
    USE_THEN "V0" (MP_TAC o SPEC `eta:real`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `Lv * (p - &4 / Lam) <= &1 / &5` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Lv * dl` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `p <= &4 / Lam + dl` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REAL_ARITH_TAC]);;

