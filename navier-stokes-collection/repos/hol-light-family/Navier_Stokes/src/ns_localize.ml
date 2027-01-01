(* ========================================================================= *)
(* Localization of the local field (paper, Proposition 10.1): cutoffs.      *)
(* ========================================================================= *)

needs "src/ns_vcalc.ml";;
needs "src/ns_loc_iface.ml";;
needs "src/ns_qscale.ml";;
needs "src/ns_scaling.ml";;

prioritize_real();;

type_invention_error := true;;


let NS_DROP_SNDCART = prove
 (`!z:real^(3,1)finite_sum. drop(sndcart z) = z$4`,
  SIMP_TAC[drop; sndcart; LAMBDA_BETA; DIMINDEX_1; DIMINDEX_3; LE_REFL; ARITH]);;

let NS_FSTCART_COMPONENT = prove
 (`!(z:real^(3,1)finite_sum) i. 1 <= i /\ i <= 3 ==> fstcart z$i = z$i`,
  SIMP_TAC[fstcart; LAMBDA_BETA; DIMINDEX_3]);;

(* The axisymmetric coordinates (r^2, z, t) of a space-time point.          *)
let ns_axi_map = new_definition
 `ns_axi_map (z:real^(3,1)finite_sum) =
    vector[fstcart z$1 pow 2 + fstcart z$2 pow 2; fstcart z$3; drop(sndcart z)]:real^3`;;

let NS_AXI_MAP_ALT = prove
 (`ns_axi_map = \z:real^(3,1)finite_sum. vector[z$1 pow 2 + z$2 pow 2; z$3; z$4]:real^3`,
  REWRITE_TAC[FUN_EQ_THM; ns_axi_map; NS_DROP_SNDCART] THEN
  SIMP_TAC[NS_FSTCART_COMPONENT; ARITH]);;

let NS_AXI_MAP_SMOOTH = prove
 (`smooth_map_on (:real^(3,1)finite_sum) ns_axi_map`,
  MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`; `ns_axi_map`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_3; NS_AXI_MAP_ALT] THEN
  REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; OPEN_UNIV] THEN
  REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
  MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`; `\x:real^(3,1)finite_sum. lift(x$1)`; `2`]
         SMOOTH_MAP_ON_LIFT_POW) THEN
  MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`; `\x:real^(3,1)finite_sum. lift(x$2)`; `2`]
         SMOOTH_MAP_ON_LIFT_POW) THEN
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; OPEN_UNIV; LIFT_DROP; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The cutoff parameters and the cutoff (paper, proof of Proposition 10.1). *)
(* ------------------------------------------------------------------------- *)

let NS_LOC_TAU0_BOUNDS = prove
 (`!qstar. &0 < qstar
           ==> &0 < ns_loc_tau0 qstar /\ ns_loc_tau0 qstar <= &1 / &4 /\
               ns_loc_tau0 qstar <= qstar / &8`,
  REWRITE_TAC[ns_loc_tau0] THEN REAL_ARITH_TAC);;

let NS_LOC_Z0_POS = prove
 (`!h qstar. &0 < qstar ==> &0 < ns_loc_z0 h qstar`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_loc_z0] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC]);;

(* The bound (sqrt 2 |x3|)^(1/D) <= qstar / 8 below the z-cutoff, D = 1/2 - h. *)
let NS_LOC_RPOW_BOUND = prove
 (`!h qstar x. &0 < h /\ h < &1 / &2 /\ &0 < qstar /\
               x pow 2 < ns_loc_z0 h qstar pow 2 / &2
               ==> (sqrt(&2) * abs x) rpow (&2 / (&1 - &2 * h)) <= qstar / &8`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `b = (qstar / &8) rpow (&1 / &2 - h)` THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_loc_z0 h qstar pow 2 / &2 = (b / &2) pow 2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_loc_z0; REAL_POW_DIV] THEN
    SIMP_TAC[SQRT_POW_2; REAL_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs x < b / &2` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs x < abs(b / &2)` MP_TAC THENL
     [REWRITE_TAC[REAL_LT_SQUARE_ABS] THEN ASM_MESON_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2) <= &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2) * abs x <= b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * abs x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `b rpow (&2 / (&1 - &2 * h))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[NS_QSCALE_SQRT2_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "b" THEN
  SUBGOAL_THEN `&0 <= qstar / &8` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_RPOW] THEN
  SUBGOAL_THEN `(&1 / &2 - h) * &2 / (&1 - &2 * h) = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD `~(&1 - &2 * h = &0)
                             ==> (&1 / &2 - h) * &2 / (&1 - &2 * h) = &1`) THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL]]);;

(* The bound (10.3) on the support: q < qstar / 2.                          *)
let NS_LOC_QQ_BOUND = prove
 (`!h qstar (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ drop(sndcart z) < &1 /\
     &1 - ns_loc_tau0 qstar < drop(sndcart z) /\
     fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &2
     ==> ns_qq h z < qstar / &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_qq] THEN
  MP_TAC(SPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`;
                `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_Q_UPPER) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`; `fstcart(z:real^(3,1)finite_sum)$3`]
         NS_LOC_RPOW_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `qstar:real` NS_LOC_TAU0_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_SMOOTH_STEP_NZ = prove
 (`!t. ~(smooth_step t = &0) ==> &0 < t`,
  MESON_TAC[SMOOTH_STEP_0; REAL_NOT_LT]);;

let NS_DOWN_STEP_NZ = prove
 (`!a b s. a < b /\ ~(ns_down_step a b s = &0) ==> s < b`,
  MESON_TAC[NS_DOWN_STEP_0; REAL_NOT_LT]);;

(* Where the cutoff is nonzero.                                              *)
let NS_LOC_CUTOFF_NZ = prove
 (`!h qstar (z:real^(3,1)finite_sum).
     &0 < qstar /\ ~(ns_loc_cutoff h qstar z = &0)
     ==> fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &2 /\
         fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &2 /\
         &1 - ns_loc_tau0 qstar < drop(sndcart z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_loc_cutoff; REAL_ENTIRE; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `qstar:real` NS_LOC_TAU0_BOUNDS) THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`] NS_LOC_Z0_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_DOWN_STEP_NZ THEN EXISTS_TAC `&1 / &4` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_DOWN_STEP_NZ THEN
    EXISTS_TAC `ns_loc_z0 h qstar pow 2 / &4` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`ns_loc_z0 h qstar`; `2`] REAL_POW_LT) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < (drop(sndcart(z:real^(3,1)finite_sum)) - (&1 - ns_loc_tau0 qstar)) /
                       (ns_loc_tau0 qstar / &2)` MP_TAC THENL
     [MATCH_MP_TAC NS_SMOOTH_STEP_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ns_loc_tau0 qstar / &2` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC]);;

let NS_LOC_CUTOFF_SUPPORT = prove
 (`!h qstar (z:real^(3,1)finite_sum).
    &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ drop(sndcart z) < &1 /\ ~(ns_loc_cutoff h qstar z = &0)
    ==> ns_qq h z < qstar / &2 /\ &1 - ns_loc_tau0 qstar < drop(sndcart z) /\
        fstcart z IN ns_loc_support h qstar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`; `z:real^(3,1)finite_sum`] NS_LOC_CUTOFF_NZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_loc_support; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_LOC_QQ_BOUND THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_LOC_CUTOFF_ONE = prove
 (`!h qstar (z:real^(3,1)finite_sum).
    &0 < h /\ h < &1 / &2 /\ &0 < qstar /\
    &1 - ns_loc_tau0 qstar / &2 <= drop(sndcart z) /\
    fstcart z$1 pow 2 + fstcart z$2 pow 2 <= &1 / &4 /\
    fstcart z$3 pow 2 <= ns_loc_z0 h qstar pow 2 / &4
    ==> ns_loc_cutoff h qstar z = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `qstar:real` NS_LOC_TAU0_BOUNDS) THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`] NS_LOC_Z0_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_loc_cutoff] THEN
  SUBGOAL_THEN `ns_down_step (&1 / &4) (&1 / &2)
                  (fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2) = &1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_DOWN_STEP_1 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_down_step (ns_loc_z0 h qstar pow 2 / &4) (ns_loc_z0 h qstar pow 2 / &2)
                  (fstcart(z:real^(3,1)finite_sum)$3 pow 2) = &1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_DOWN_STEP_1 THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`ns_loc_z0 h qstar`; `2`] REAL_POW_LT) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_step((drop(sndcart(z:real^(3,1)finite_sum)) - (&1 - ns_loc_tau0 qstar)) /
                            (ns_loc_tau0 qstar / &2)) = &1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SMOOTH_STEP_1 THEN
    SUBGOAL_THEN `&0 < ns_loc_tau0 qstar / &2` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_LOC_SUPPORT_COMPACT = prove
 (`!h qstar. compact(ns_loc_support h qstar)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `cball(vec 0:real^3, sqrt(&1 + ns_loc_z0 h qstar pow 2))` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; ns_loc_support; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[NORM_POW_2; DOT_3] THEN
    MP_TAC(SPEC `ns_loc_z0 h qstar` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_loc_support h qstar =
    {x:real^3 | (\x. lift(x$1 pow 2 + x$2 pow 2)) x IN {y:real^1 | y$1 <= &1 / &2}} INTER
    {x:real^3 | (\x. lift(x$3 pow 2)) x IN {y:real^1 | y$1 <= ns_loc_z0 h qstar pow 2 / &2}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; ns_loc_support; GSYM drop; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
  REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE] THEN GEN_TAC THEN
  REWRITE_TAC[LIFT_ADD] THEN
  TRY(MATCH_MP_TAC CONTINUOUS_ADD THEN CONJ_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_LIFT_POW THEN
  SIMP_TAC[CONTINUOUS_AT_LIFT_COMPONENT; DIMINDEX_3; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The cutoff as a function of the axisymmetric coordinates (r^2, x3, t).   *)
(* ------------------------------------------------------------------------- *)

let ns_loc_cutoff_axi = new_definition
 `ns_loc_cutoff_axi h qstar (w:real^3) =
    ns_down_step (&1 / &4) (&1 / &2) (w$1) *
    ns_down_step (ns_loc_z0 h qstar pow 2 / &4) (ns_loc_z0 h qstar pow 2 / &2) (w$2 pow 2) *
    smooth_step((w$3 - (&1 - ns_loc_tau0 qstar)) / (ns_loc_tau0 qstar / &2))`;;

let NS_LOC_CUTOFF_AXI = prove
 (`!h qstar (z:real^(3,1)finite_sum).
     ns_loc_cutoff h qstar z = ns_loc_cutoff_axi h qstar (ns_axi_map z)`,
  REWRITE_TAC[ns_loc_cutoff; ns_loc_cutoff_axi; ns_axi_map; VECTOR_3]);;

let NS_LOC_CUTOFF_COMPOSE = prove
 (`!h qstar. (\z:real^(3,1)finite_sum. lift(ns_loc_cutoff h qstar z)) =
             (\w. lift(ns_loc_cutoff_axi h qstar w)) o ns_axi_map`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; NS_LOC_CUTOFF_AXI]);;

let NS_LOC_LIFT_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
         SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_LOC_DOWN_STEP_COMPOSE = prove
 (`!s (f:real^M->real) a b.
     open s /\ a < b /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(ns_down_step a b (f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `(:real^1)`; `\x:real^M. lift(f x)`;
                 `ns_down_step a b`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_SIMP_TAC[LIFT_DROP; OPEN_UNIV; IN_UNIV; NS_DOWN_STEP_SMOOTH]);;

let NS_LOC_LIFT_AFFINE = prove
 (`!s k a b. open s ==> smooth_map_on s (\x:real^M. lift((x$k - a) / b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift((x$k - a) / b)) = (\x. inv b % (lift(x$k) - lift a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_SUB; GSYM LIFT_CMUL; LIFT_EQ] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; SMOOTH_MAP_ON_CONST]);;

let NS_LOC_CUTOFF_AXI_SMOOTH = prove
 (`!h qstar. &0 < qstar
             ==> smooth_map_on (:real^3) (\w. lift(ns_loc_cutoff_axi h qstar w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `qstar:real` NS_LOC_TAU0_BOUNDS) THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`] NS_LOC_Z0_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_loc_cutoff_axi] THEN
  MATCH_MP_TAC NS_LOC_LIFT_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_LOC_DOWN_STEP_COMPOSE THEN
    SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_LIFT_COORDINATE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_LOC_LIFT_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_LOC_DOWN_STEP_COMPOSE THEN REWRITE_TAC[OPEN_UNIV] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`ns_loc_z0 h qstar`; `2`] REAL_POW_LT) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(:real^3)`; `\w:real^3. lift(w$2)`; `2`] SMOOTH_MAP_ON_LIFT_POW) THEN
    SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_LIFT_COORDINATE; LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real^3)`;
                 `\w:real^3. lift((w$3 - (&1 - ns_loc_tau0 qstar)) / (ns_loc_tau0 qstar / &2))`]
         SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE) THEN
  SIMP_TAC[OPEN_UNIV; NS_LOC_LIFT_AFFINE; LIFT_DROP]);;

let NS_LOC_CUTOFF_SMOOTH = prove
 (`!h qstar. &0 < h /\ h < &1 / &2 /\ &0 < qstar
    ==> smooth_map_on (:real^(3,1)finite_sum) (\z. lift(ns_loc_cutoff h qstar z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_LOC_CUTOFF_COMPOSE] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
  ASM_SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; NS_AXI_MAP_SMOOTH; NS_LOC_CUTOFF_AXI_SMOOTH]);;

(* ------------------------------------------------------------------------- *)
(* Open sets of space-time, and fields vanishing on open sets.              *)
(* ------------------------------------------------------------------------- *)

let NS_LOC_OPEN_LT = prove
 (`!(s:real^M->bool) (g:real^M->real^1) a.
     open s /\ g continuous_on s ==> open {z | z IN s /\ drop(g z) < a}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^M->real^1`; `s:real^M->bool`; `{y:real^1 | y$1 < a}`]
         CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM; drop]);;

let NS_LOC_OPEN_GT = prove
 (`!(s:real^M->bool) (g:real^M->real^1) a.
     open s /\ g continuous_on s ==> open {z | z IN s /\ a < drop(g z)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^M->real^1`; `s:real^M->bool`; `{y:real^1 | y$1 > a}`]
         CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; drop; real_gt]);;

let NS_LOC_QQ_CONTINUOUS = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> (\z. lift(ns_qq h z)) continuous_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  ASM_SIMP_TAC[NS_QQ_SMOOTH]);;

let NS_LOC_OPEN_QQ_LT = prove
 (`!h a. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < a}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `\z:real^(3,1)finite_sum. lift(ns_qq h z)`; `a:real`] NS_LOC_OPEN_LT) THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_LOC_QQ_CONTINUOUS; LIFT_DROP; IN_ELIM_THM]);;

let NS_LOC_OPEN_QQ_GT = prove
 (`!h a. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ a < ns_qq h z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `\z:real^(3,1)finite_sum. lift(ns_qq h z)`; `a:real`] NS_LOC_OPEN_GT) THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_LOC_QQ_CONTINUOUS; LIFT_DROP; IN_ELIM_THM]);;

let NS_LOC_DOMAIN_OPEN = prove
 (`!h qstar. &0 < h /\ h < &1 / &2 ==> open(ns_local_domain h qstar)`,
  SIMP_TAC[ns_local_domain; NS_LOC_OPEN_QQ_LT]);;

let NS_CURL_ZERO_LOCAL = prove
 (`!(a:real^(3,1)finite_sum->real^3) s z.
      open s /\ z IN s /\ (!y. y IN s ==> a y = vec 0) ==> ns_curl a z = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:real^(3,1)finite_sum->real^3`; `(\y. vec 0):real^(3,1)finite_sum->real^3`;
                 `s:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`] NS_CURL_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_curl; PARTIAL_DERIVATIVE_CONST; VEC_COMPONENT; REAL_SUB_REFL] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT]);;

let NS_DIV_ZERO_LOCAL = prove
 (`!(a:real^(3,1)finite_sum->real^3) s z.
      open s /\ z IN s /\ (!y. y IN s ==> a y = vec 0) ==> ns_div a z = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:real^(3,1)finite_sum->real^3`; `(\y. vec 0):real^(3,1)finite_sum->real^3`;
                 `s:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`] NS_DIV_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_div; PARTIAL_DERIVATIVE_CONST; VEC_COMPONENT; SUM_0]);;

let NS_RESIDUAL_ZERO = prove
 (`!nu z:real^(3,1)finite_sum. ns_residual nu (\z. vec 0) (\z. vec 0) z = vec 0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i ((\z. vec 0):real^(3,1)finite_sum->real^3) = (\z. vec 0)`
  ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_residual; ns_laplacian; ns_grad; PARTIAL_DERIVATIVE_CONST;
                  VEC_COMPONENT; VECTOR_MUL_LZERO; VECTOR_MUL_RZERO; VSUM_0] THEN
  REWRITE_TAC[CART_EQ] THEN
  SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; LAMBDA_BETA;
           VEC_COMPONENT; VSUM_0; DROP_VEC] THEN
  REAL_ARITH_TAC);;

let NS_RESIDUAL_ZERO_LOCAL = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) s z.
      open s /\ z IN s /\ (!y. y IN s ==> u y = vec 0 /\ p y = vec 0)
      ==> ns_residual nu u p z = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`nu:real`; `u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                 `(\y. vec 0):real^(3,1)finite_sum->real^3`;
                 `(\y. vec 0):real^(3,1)finite_sum->real^1`;
                 `s:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`] NS_RESIDUAL_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[NS_RESIDUAL_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The cutoff vanishes where q >= qstar / 2, and so do the localized fields. *)
(* ------------------------------------------------------------------------- *)

let NS_LOC_CUTOFF_ZERO_Q = prove
 (`!h qstar (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ drop(sndcart z) < &1 /\ qstar / &2 <= ns_qq h z
     ==> ns_loc_cutoff h qstar z = &0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ns_loc_cutoff h qstar (z:real^(3,1)finite_sum) = &0` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`; `z:real^(3,1)finite_sum`] NS_LOC_CUTOFF_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REAL_ARITH_TAC);;

let NS_LOC_CUTOFF_MUL_SMOOTH = prove
 (`!h qstar s (f:real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ open s /\ smooth_map_on s f
     ==> smooth_map_on s (\y. ns_loc_cutoff h qstar y % f y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                 `\y:real^(3,1)finite_sum. lift(ns_loc_cutoff h qstar y)`;
                 `f:real^(3,1)finite_sum->real^N`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  ASM_SIMP_TAC[SUBSET_UNIV; NS_LOC_CUTOFF_SMOOTH]);;

let NS_LOC_VEL_SMOOTH_DOMAIN = prove
 (`!h qstar (A:real^(3,1)finite_sum->real^3) Bth.
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\
     smooth_map_on (ns_local_domain h qstar) A /\ smooth_map_on (ns_local_domain h qstar) Bth
     ==> smooth_map_on (ns_local_domain h qstar)
           (\z. ns_curl (\y. ns_loc_cutoff h qstar y % A y) z + ns_loc_cutoff h qstar z % Bth z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h qstar)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_NS_CURL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_LOC_CUTOFF_MUL_SMOOTH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_LOC_CUTOFF_MUL_SMOOTH THEN ASM_REWRITE_TAC[]]);;

let NS_LOC_VEL_ZERO_Q = prove
 (`!h qstar (A:real^(3,1)finite_sum->real^3) Bth z.
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ drop(sndcart z) < &1 /\ qstar / &2 < ns_qq h z
     ==> ns_loc_velocity h qstar A Bth z = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_loc_velocity] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y:real^(3,1)finite_sum. drop(sndcart y) < &1 /\ qstar / &2 < ns_qq h y
                                         ==> ns_loc_cutoff h qstar y = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_LOC_CUTOFF_ZERO_Q THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  MATCH_MP_TAC NS_CURL_ZERO_LOCAL THEN
  EXISTS_TAC `{y:real^(3,1)finite_sum | drop(sndcart y) < &1 /\ qstar / &2 < ns_qq h y}` THEN
  ASM_SIMP_TAC[NS_LOC_OPEN_QQ_GT; IN_ELIM_THM; VECTOR_MUL_LZERO]);;

let NS_LOC_PRES_ZERO_Q = prove
 (`!h qstar (p:real^(3,1)finite_sum->real^1) z.
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ drop(sndcart z) < &1 /\ qstar / &2 < ns_qq h z
     ==> ns_loc_pressure h qstar p z = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_loc_pressure] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_loc_cutoff h qstar (z:real^(3,1)finite_sum) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_LOC_CUTOFF_ZERO_Q THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[VECTOR_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the localized fields on t < 1.                             *)
(* ------------------------------------------------------------------------- *)

(* A map agreeing with a smooth map on the local domain and vanishing where *)
(* q > qstar / 2 is smooth on t < 1.                                         *)
let NS_LOC_EXTEND_SMOOTH = prove
 (`!h qstar (f:real^(3,1)finite_sum->real^N) g.
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\
     smooth_map_on (ns_local_domain h qstar) g /\
     (!z. z IN ns_local_domain h qstar ==> f z = g z) /\
     (!z. drop(sndcart z) < &1 /\ qstar / &2 < ns_qq h z ==> f z = vec 0)
     ==> smooth_map_on {z | drop(sndcart z) < &1} f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN
  REWRITE_TAC[NS_QSCALE_OPEN_TIME] THEN
  X_GEN_TAC `x:real^(3,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ns_qq h (x:real^(3,1)finite_sum) < qstar` THENL
   [MAP_EVERY EXISTS_TAC [`ns_local_domain h qstar`; `g:real^(3,1)finite_sum->real^N`] THEN
    ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN] THEN
    REWRITE_TAC[ns_local_domain; SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    MAP_EVERY EXISTS_TAC
     [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ qstar / &2 < ns_qq h z}`;
      `(\z. vec 0):real^(3,1)finite_sum->real^N`] THEN
    ASM_SIMP_TAC[NS_LOC_OPEN_QQ_GT; SMOOTH_MAP_ON_CONST; SUBSET; IN_ELIM_THM] THEN
    ASM_REAL_ARITH_TAC]);;

let SMOOTH_MAP_ON_NS_RESIDUAL = prove
 (`!nu s (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1).
     open s /\ smooth_map_on s u /\ smooth_map_on s p
     ==> smooth_map_on s (ns_residual nu u p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_residual nu u p = (\z. ns_residual nu u p z)` SUBST1_TAC THENL
   [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[ns_residual] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `ns_grad p = (\z. (lambda k. drop(partial_derivative k p z)):real^3)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_grad]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LAMBDA THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                   `\j z. (u:real^(3,1)finite_sum->real^3) z$j % partial_derivative j u z`;
                   `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                   `\z. lift((u:real^(3,1)finite_sum->real^3) z$j)`;
                   `partial_derivative j (u:real^(3,1)finite_sum->real^3)`]
           SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_COMPONENT; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE;
                 ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN `ns_laplacian (u:real^(3,1)finite_sum->real^3) =
                (\z. vsum(1..3) (\j. partial_derivative j (partial_derivative j u) z))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_laplacian]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                 `\j. partial_derivative j (partial_derivative j (u:real^(3,1)finite_sum->real^3))`;
                 `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

let NS_LOC_FORCE_ALT = prove
 (`!h qstar (A:real^(3,1)finite_sum->real^3) Bth p.
     ns_loc_force h qstar A Bth p =
     ns_residual (&1) (ns_loc_velocity h qstar A Bth) (ns_loc_pressure h qstar p)`,
  REWRITE_TAC[FUN_EQ_THM; ns_loc_force]);;

let NS_LOC_FIELDS_SMOOTH = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
    ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
    ==> smooth_map_on {z | drop(sndcart z) < &1} (ns_loc_velocity h qstar A Bth) /\
        smooth_map_on {z | drop(sndcart z) < &1} (ns_loc_pressure h qstar p) /\
        smooth_map_on {z | drop(sndcart z) < &1} (ns_loc_force h qstar A Bth p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                              (ns_loc_velocity h qstar A Bth)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_LOC_EXTEND_SMOOTH THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `qstar:real`;
      `\z. ns_curl (\y. ns_loc_cutoff h qstar y % (A:real^(3,1)finite_sum->real^3) y) z +
           ns_loc_cutoff h qstar z % (Bth:real^(3,1)finite_sum->real^3) z`] THEN
    ASM_SIMP_TAC[NS_LOC_VEL_SMOOTH_DOMAIN; NS_LOC_VEL_ZERO_Q] THEN
    SIMP_TAC[ns_loc_velocity];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                              (ns_loc_pressure h qstar p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_LOC_EXTEND_SMOOTH THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `qstar:real`;
      `\z. ns_loc_cutoff h qstar z % (p:real^(3,1)finite_sum->real^1) z`] THEN
    ASM_SIMP_TAC[NS_LOC_CUTOFF_MUL_SMOOTH; NS_LOC_DOMAIN_OPEN; NS_LOC_PRES_ZERO_Q] THEN
    SIMP_TAC[ns_loc_pressure];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_LOC_FORCE_ALT] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_NS_RESIDUAL THEN ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME]);;

(* ------------------------------------------------------------------------- *)
(* Divergence of the localized velocity: div curl (c A) = 0 and             *)
(* div (c Bth) = c div Bth + grad c . Bth = 0, since c depends on x1, x2     *)
(* only through r^2 (paper, proof of Proposition 10.1).                     *)
(* ------------------------------------------------------------------------- *)

let NS_AXI_MAP_HAS_DERIVATIVE = prove
 (`!z:real^(3,1)finite_sum.
     (ns_axi_map has_derivative
      (\v. vector[(&2 * z$1) * v$1 + (&2 * z$2) * v$2; v$3; v$4]:real^3)) (at z)`,
  GEN_TAC THEN REWRITE_TAC[NS_AXI_MAP_ALT] THEN
  GEN_REWRITE_TAC I [HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REWRITE_TAC[HAS_DERIVATIVE_LIFT_COMPONENT] THEN
  REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\x:real. x pow 2`; `&2 * (z:real^(3,1)finite_sum)$1`;
                   `z:real^(3,1)finite_sum`; `1`] NS_QSCALE_HAS_DERIVATIVE_COORD_FN);
    MP_TAC(ISPECL [`\x:real. x pow 2`; `&2 * (z:real^(3,1)finite_sum)$2`;
                   `z:real^(3,1)finite_sum`; `2`] NS_QSCALE_HAS_DERIVATIVE_COORD_FN)] THEN
  SIMP_TAC[NS_QSCALE_HAS_REAL_DERIVATIVE_SQUARE]);;

let NS_AXI_MAP_PARTIAL = prove
 (`!z:real^(3,1)finite_sum.
     partial_derivative 1 ns_axi_map z = (&2 * fstcart z$1) % basis 1 /\
     partial_derivative 2 ns_axi_map z = (&2 * fstcart z$2) % basis 1`,
  GEN_TAC THEN
  MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_AXI_MAP_HAS_DERIVATIVE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
  SIMP_TAC[NS_FSTCART_COMPONENT; ARITH] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1; ARITH] THEN
  REAL_ARITH_TAC);;

let NS_AXI_COMPOSE_PARTIAL = prove
 (`!(g:real^3->real^N) (z:real^(3,1)finite_sum).
     g differentiable at (ns_axi_map z)
     ==> partial_derivative 1 (g o ns_axi_map) z =
         (&2 * fstcart z$1) % frechet_derivative g (at (ns_axi_map z)) (basis 1) /\
         partial_derivative 2 (g o ns_axi_map) z =
         (&2 * fstcart z$2) % frechet_derivative g (at (ns_axi_map z)) (basis 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_axi_map differentiable at (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [MESON_TAC[NS_AXI_MAP_HAS_DERIVATIVE; differentiable]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; NS_AXI_MAP_PARTIAL] THEN
  ASM_SIMP_TAC[LINEAR_CMUL; LINEAR_FRECHET_DERIVATIVE]);;

(* The x1- and x2-partials of the cutoff are x1 g and x2 g.                  *)
let NS_LOC_CUTOFF_PD12 = prove
 (`!h qstar (z:real^(3,1)finite_sum).
     &0 < qstar
     ==> ?g. drop(partial_derivative 1 (\z. lift(ns_loc_cutoff h qstar z)) z) = fstcart z$1 * g /\
             drop(partial_derivative 2 (\z. lift(ns_loc_cutoff h qstar z)) z) = fstcart z$2 * g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_LOC_CUTOFF_COMPOSE] THEN
  MP_TAC(ISPECL [`\w:real^3. lift(ns_loc_cutoff_axi h qstar w)`; `z:real^(3,1)finite_sum`]
         NS_AXI_COMPOSE_PARTIAL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; NS_LOC_CUTOFF_AXI_SMOOTH];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[DROP_CMUL] THEN
  EXISTS_TAC `&2 * drop(frechet_derivative (\w:real^3. lift(ns_loc_cutoff_axi h qstar w))
                          (at (ns_axi_map z)) (basis 1))` THEN
  REAL_ARITH_TAC);;

let NS_DIV_ADD = prove
 (`!(a:real^(3,1)finite_sum->real^3) b z.
     a differentiable at z /\ b differentiable at z
     ==> ns_div (\z. a z + b z) z = ns_div a z + ns_div b z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; VECTOR_ADD_COMPONENT; SUM_ADD_NUMSEG]);;

let NS_LOC_DIV_DOMAIN = prove
 (`!h qstar (A:real^(3,1)finite_sum->real^3) Bth z.
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\
     smooth_map_on (ns_local_domain h qstar) A /\ smooth_map_on (ns_local_domain h qstar) Bth /\
     z IN ns_local_domain h qstar /\
     Bth z$3 = &0 /\ fstcart z$1 * Bth z$1 + fstcart z$2 * Bth z$2 = &0 /\ ns_div Bth z = &0
     ==> ns_div (\z. ns_curl (\y. ns_loc_cutoff h qstar y % A y) z +
                     ns_loc_cutoff h qstar z % Bth z) z = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h qstar)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_local_domain h qstar)
                  (\y. ns_loc_cutoff h qstar y % (A:real^(3,1)finite_sum->real^3) y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_LOC_CUTOFF_MUL_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_local_domain h qstar)
                  (\y. ns_loc_cutoff h qstar y % (Bth:real^(3,1)finite_sum->real^3) y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_LOC_CUTOFF_MUL_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_curl (\y. ns_loc_cutoff h qstar y % (A:real^(3,1)finite_sum->real^3) y)`;
                 `\y. ns_loc_cutoff h qstar y % (Bth:real^(3,1)finite_sum->real^3) y`;
                 `z:real^(3,1)finite_sum`] NS_DIV_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_local_domain h qstar` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ns_div (ns_curl (\y. ns_loc_cutoff h qstar y %
                                     (A:real^(3,1)finite_sum->real^3) y)) z = &0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_DIV_CURL THEN EXISTS_TAC `ns_local_domain h qstar` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_local_domain h qstar`;
                 `\y:real^(3,1)finite_sum. lift(ns_loc_cutoff h qstar y)`;
                 `Bth:real^(3,1)finite_sum->real^3`; `z:real^(3,1)finite_sum`] NS_DIV_MUL) THEN
  REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; NS_LOC_CUTOFF_SMOOTH];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`; `z:real^(3,1)finite_sum`] NS_LOC_CUTOFF_PD12) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_GRAD_DOT_AZIMUTHAL THEN EXISTS_TAC `g:real` THEN ASM_REWRITE_TAC[]);;

let NS_LOC_DIV_FREE = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
    ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
    ==> !z. drop(sndcart z) < &1 ==> ns_div (ns_loc_velocity h qstar A Bth) z = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain h qstar` THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ns_div (\z. ns_curl (\y. ns_loc_cutoff h qstar y %
                                         (A:real^(3,1)finite_sum->real^3) y) z +
                            ns_loc_cutoff h qstar z % (Bth:real^(3,1)finite_sum->real^3) z) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_DIV_LOCAL THEN EXISTS_TAC `ns_local_domain h qstar` THEN
      ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; ns_loc_velocity];
      MATCH_MP_TAC NS_LOC_DIV_DOMAIN THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC NS_DIV_ZERO_LOCAL THEN
    EXISTS_TAC `{y:real^(3,1)finite_sum | drop(sndcart y) < &1 /\ qstar / &2 < ns_qq h y}` THEN
    ASM_SIMP_TAC[NS_LOC_OPEN_QQ_GT; IN_ELIM_THM; NS_LOC_VEL_ZERO_Q] THEN
    UNDISCH_TAC `~((z:real^(3,1)finite_sum) IN ns_local_domain h qstar)` THEN
    ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Vanishing of the localized fields (paper (10.2)) and agreement with the  *)
(* local fields near (0,1).                                                  *)
(* ------------------------------------------------------------------------- *)

(* A partial derivative vanishes where the map is constant along the line.  *)
let NS_PARTIAL_CONST_LINE = prove
 (`!(f:real^M->real^N) z i.
     f differentiable (at z) /\ (!s. f(z + s % basis i) = f z)
     ==> partial_derivative i f z = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN
  ABBREV_TAC `f' = frechet_derivative (f:real^M->real^N) (at z)` THEN
  SUBGOAL_THEN `((f:real^M->real^N) has_derivative f') (at z)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  SUBGOAL_THEN `((\t:real^1. (f:real^M->real^N)(z + drop t % basis i)) has_derivative
                 ((f':real^M->real^N) o (\d. drop d % basis i))) (at (vec 0))` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\t:real^1. (f:real^M->real^N)(z + drop t % basis i)) =
                  f o (\t. z + drop t % basis i)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN REWRITE_TAC[HAS_DERIVATIVE_LINE_PARAM] THEN
    ASM_REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t:real^1. (f:real^M->real^N)(z + drop t % basis i)) has_derivative
                 (\d. vec 0)) (at (vec 0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HAS_DERIVATIVE_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `(f':real^M->real^N) o (\d:real^1. drop d % basis i) = (\d. vec 0)` MP_TAC THENL
   [MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_AT THEN
    EXISTS_TAC `\t:real^1. (f:real^M->real^N)(z + drop t % basis i)` THEN
    EXISTS_TAC `vec 0:real^1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `lift(&1)`) THEN
  REWRITE_TAC[o_THM; LIFT_DROP; VECTOR_MUL_LID]);;

(* The curl only sees the time slice through the point.                     *)
let NS_CURL_ZERO_SLICE = prove
 (`!(a:real^(3,1)finite_sum->real^3) z.
     a differentiable (at z) /\
     (!y. drop(sndcart y) = drop(sndcart z) ==> a y = vec 0)
     ==> ns_curl a z = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3
                    ==> partial_derivative i (a:real^(3,1)finite_sum->real^3) z = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PARTIAL_CONST_LINE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:real` THEN
    SUBGOAL_THEN `(a:real^(3,1)finite_sum->real^3) z = vec 0 /\ a(z + s % basis i) = vec 0`
      (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[NS_DROP_SNDCART; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1; ARITH] THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= 3 ==> ~(4 = i)`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_curl; ARITH; VEC_COMPONENT; REAL_SUB_REFL] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT]);;

let NS_LOC_SUPPORT_CLOSED = prove
 (`!h qstar. closed(ns_loc_support h qstar)`,
  SIMP_TAC[COMPACT_IMP_CLOSED; NS_LOC_SUPPORT_COMPACT]);;

let NS_LOC_OPEN_OUTSIDE = prove
 (`!h qstar. open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                            ~(fstcart z IN ns_loc_support h qstar)}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                          ~(fstcart z IN ns_loc_support h qstar)} =
                {z | drop(sndcart z) < &1} INTER
                {z | fstcart z IN (:real^3) DIFF ns_loc_support h qstar}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[NS_QSCALE_OPEN_TIME] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[GSYM closed; NS_LOC_SUPPORT_CLOSED] THEN
  GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[LINEAR_FSTCART]);;

let NS_LOC_CUTOFF_ZERO_VANISH = prove
 (`!h qstar (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ drop(sndcart z) < &1 /\
     (drop(sndcart z) <= &1 - ns_loc_tau0 qstar \/ ~(fstcart z IN ns_loc_support h qstar))
     ==> ns_loc_cutoff h qstar z = &0`,
  MESON_TAC[NS_LOC_CUTOFF_SUPPORT; REAL_NOT_LT]);;

let NS_LOC_VEL_VANISH = prove
 (`!h qstar (A:real^(3,1)finite_sum->real^3) Bth z.
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ smooth_map_on (ns_local_domain h qstar) A /\
     drop(sndcart z) < &1 /\
     (drop(sndcart z) <= &1 - ns_loc_tau0 qstar \/ ~(fstcart z IN ns_loc_support h qstar))
     ==> ns_loc_velocity h qstar A Bth z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ns_loc_velocity] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_loc_cutoff h qstar (z:real^(3,1)finite_sum) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_LOC_CUTOFF_ZERO_VANISH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  UNDISCH_TAC `drop(sndcart(z:real^(3,1)finite_sum)) <= &1 - ns_loc_tau0 qstar \/
               ~(fstcart z IN ns_loc_support h qstar)` THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC NS_CURL_ZERO_SLICE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_local_domain h qstar` THEN
      ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; NS_LOC_CUTOFF_MUL_SMOOTH];
      X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ns_loc_cutoff h qstar (y:real^(3,1)finite_sum) = &0`
        (fun th -> REWRITE_TAC[th; VECTOR_MUL_LZERO]) THEN
      MATCH_MP_TAC NS_LOC_CUTOFF_ZERO_VANISH THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_CURL_ZERO_LOCAL THEN
    EXISTS_TAC `{y:real^(3,1)finite_sum | drop(sndcart y) < &1 /\
                                          ~(fstcart y IN ns_loc_support h qstar)}` THEN
    ASM_REWRITE_TAC[NS_LOC_OPEN_OUTSIDE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ns_loc_cutoff h qstar (y:real^(3,1)finite_sum) = &0`
      (fun th -> REWRITE_TAC[th; VECTOR_MUL_LZERO]) THEN
    MATCH_MP_TAC NS_LOC_CUTOFF_ZERO_VANISH THEN ASM_REWRITE_TAC[]]);;

let NS_LOC_PRES_VANISH = prove
 (`!h qstar (p:real^(3,1)finite_sum->real^1) z.
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ drop(sndcart z) < &1 /\
     (drop(sndcart z) <= &1 - ns_loc_tau0 qstar \/ ~(fstcart z IN ns_loc_support h qstar))
     ==> ns_loc_pressure h qstar p z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ns_loc_pressure] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_loc_cutoff h qstar (z:real^(3,1)finite_sum) = &0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_LOC_CUTOFF_ZERO_VANISH THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[VECTOR_MUL_LZERO]]);;

let NS_LOC_VANISH = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
    ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
    ==> !z. drop(sndcart z) < &1 /\
            (drop(sndcart z) <= &1 - ns_loc_tau0 qstar \/ ~(fstcart z IN ns_loc_support h qstar))
            ==> ns_loc_velocity h qstar A Bth z = vec 0 /\ ns_loc_pressure h qstar p z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_LOC_VEL_VANISH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_LOC_PRES_VANISH THEN ASM_REWRITE_TAC[]]);;

let NS_LOC_FORCE_VANISH = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
    ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
    ==> !z. drop(sndcart z) < &1 - ns_loc_tau0 qstar \/
            (drop(sndcart z) < &1 /\ ~(fstcart z IN ns_loc_support h qstar))
            ==> ns_loc_force h qstar A Bth p z = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "van" (MATCH_MP NS_LOC_VANISH th) THEN
                       STRIP_ASSUME_TAC(REWRITE_RULE[ns_local_field] th)) THEN
  MP_TAC(SPEC `qstar:real` NS_LOC_TAU0_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN REWRITE_TAC[ns_loc_force] THEN STRIP_TAC THENL
   [MATCH_MP_TAC NS_RESIDUAL_ZERO_LOCAL THEN
    EXISTS_TAC `{y:real^(3,1)finite_sum | drop(sndcart y) < &1 - ns_loc_tau0 qstar}` THEN
    ASM_REWRITE_TAC[NS_TIME_LT_OPEN; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "van" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; DISJ1_TAC THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_RESIDUAL_ZERO_LOCAL THEN
    EXISTS_TAC `{y:real^(3,1)finite_sum | drop(sndcart y) < &1 /\
                                          ~(fstcart y IN ns_loc_support h qstar)}` THEN
    ASM_REWRITE_TAC[NS_LOC_OPEN_OUTSIDE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The open set W near (0,1) where the cutoff is one.                       *)
let NS_LOC_AGREE_OPEN = prove
 (`!h qstar.
     open {z:real^(3,1)finite_sum | &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\
                                    drop(sndcart z) < &1 /\
                                    fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
                                    fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{z:real^(3,1)finite_sum | &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\
                              drop(sndcart z) < &1 /\
                              fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
                              fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4} =
    {z | z IN (:real^(3,1)finite_sum) /\ &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z)} INTER
    {z | z IN (:real^(3,1)finite_sum) /\ drop(sndcart z) < &1} INTER
    {z | z IN (:real^(3,1)finite_sum) /\ drop(lift(z$1 pow 2 + z$2 pow 2)) < &1 / &4} INTER
    {z | z IN (:real^(3,1)finite_sum) /\
         drop(lift(z$3 pow 2)) < ns_loc_z0 h qstar pow 2 / &4}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_UNIV; LIFT_DROP] THEN
    SIMP_TAC[NS_FSTCART_COMPONENT; ARITH];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC NS_LOC_OPEN_GT THEN
      REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[LINEAR_SNDCART] THEN NO_TAC) THEN
  MATCH_MP_TAC NS_LOC_OPEN_LT THEN REWRITE_TAC[OPEN_UNIV] THEN
  TRY(MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_SNDCART] THEN NO_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN REWRITE_TAC[IN_UNIV] THEN GEN_TAC THEN
  REWRITE_TAC[LIFT_ADD] THEN
  TRY(MATCH_MP_TAC CONTINUOUS_ADD THEN CONJ_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_LIFT_POW THEN
  SIMP_TAC[CONTINUOUS_AT_LIFT_COMPONENT; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1; ARITH]);;

let NS_LOC_AGREE_ONE = prove
 (`!h qstar (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\
     &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\ drop(sndcart z) < &1 /\
     fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
     fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4
     ==> ns_loc_cutoff h qstar z = &1 /\ z IN ns_local_domain h qstar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_loc_cutoff h qstar (z:real^(3,1)finite_sum) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_LOC_CUTOFF_ONE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`; `z:real^(3,1)finite_sum`] NS_LOC_CUTOFF_SUPPORT) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REAL_ARITH_TAC);;

let NS_LOC_AGREE_FIELDS = prove
 (`!h qstar (A:real^(3,1)finite_sum->real^3) Bth p z.
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\
     &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\ drop(sndcart z) < &1 /\
     fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
     fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4
     ==> ns_loc_velocity h qstar A Bth z = ns_curl A z + Bth z /\
         ns_loc_pressure h qstar p z = p z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`; `z:real^(3,1)finite_sum`] NS_LOC_AGREE_ONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_loc_velocity; ns_loc_pressure; VECTOR_MUL_LID] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_CURL_LOCAL THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\
                                        drop(sndcart z) < &1 /\
                                        fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
                                        fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4}` THEN
  ASM_REWRITE_TAC[NS_LOC_AGREE_OPEN; IN_ELIM_THM] THEN
  X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`; `y:real^(3,1)finite_sum`] NS_LOC_AGREE_ONE) THEN
  ASM_SIMP_TAC[VECTOR_MUL_LID]);;

let NS_LOC_AGREE = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
    ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
    ==> {z:real^(3,1)finite_sum | &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\ drop(sndcart z) < &1 /\
                                 fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
                                 fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4}
        SUBSET ns_local_domain h qstar /\
        !z. &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\ drop(sndcart z) < &1 /\
            fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
            fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4
            ==> ns_loc_velocity h qstar A Bth z = ns_curl A z + Bth z /\
                ns_loc_pressure h qstar p z = p z /\
                ns_loc_force h qstar A Bth p z = ns_residual (&1) (\z. ns_curl A z + Bth z) p z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `qstar:real`; `x:real^(3,1)finite_sum`] NS_LOC_AGREE_ONE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`; `A:real^(3,1)finite_sum->real^3`;
                `Bth:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                `z:real^(3,1)finite_sum`] NS_LOC_AGREE_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_loc_force] THEN
  MP_TAC(ISPECL [`&1`; `ns_loc_velocity h qstar A Bth`; `ns_loc_pressure h qstar p`;
                 `\z. ns_curl (A:real^(3,1)finite_sum->real^3) z + Bth z`;
                 `p:real^(3,1)finite_sum->real^1`;
                 `{z:real^(3,1)finite_sum | &1 - ns_loc_tau0 qstar / &2 < drop(sndcart z) /\
                                            drop(sndcart z) < &1 /\
                                            fstcart z$1 pow 2 + fstcart z$2 pow 2 < &1 / &4 /\
                                            fstcart z$3 pow 2 < ns_loc_z0 h qstar pow 2 / &4}`;
                 `z:real^(3,1)finite_sum`] NS_RESIDUAL_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_LOC_AGREE_OPEN; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `qstar:real`; `A:real^(3,1)finite_sum->real^3`;
                  `Bth:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                  `y:real^(3,1)finite_sum`] NS_LOC_AGREE_FIELDS) THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unboundedness of the localized velocity, along the ray of Theorem 3.1:   *)
(* tau^(1/2+h) u2 is close to e0 > 0 there while tau^(1/2+h) -> 0.          *)
(* ------------------------------------------------------------------------- *)

let NS_RPOW_SMALL = prove
 (`!a e. &0 < a /\ &0 < e ==> ?d. &0 < d /\ !t. &0 < t /\ t < d ==> t rpow a < e`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `e rpow (inv a)` THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(e rpow inv a) rpow a` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LT2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC NS_QSCALE_RPOW_EXP_INV THEN
    ASM_REAL_ARITH_TAC]);;

let NS_LOCAL_FIELD_PARAMS = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
    ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
    ==> &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ &0 < Xin /\ &0 < e0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let NS_LOCAL_FIELD_RAY = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
    ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
    ==> ?C tau1.
          &0 < tau1 /\
          !tau. &0 < tau /\ tau < tau1
                ==> abs(tau rpow (&1 / &2 + h) *
                        (ns_curl A (pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]) (lift(&1 - tau))) +
                         Bth (pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]) (lift(&1 - tau))))$2 -
                        e0)
                    <= C * tau rpow (&2 * h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_field] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `tau1:real`] THEN ASM_REWRITE_TAC[]);;

(* The ray point lies in the agreement set W for small tau.                 *)
let NS_LOC_RAY_IN_W = prove
 (`!h qstar Xin tau.
     &0 < h /\ h < &1 / &2 /\ &0 < qstar /\ &0 < Xin /\ &0 < tau /\
     tau < ns_loc_tau0 qstar / &2 /\ &8 * Xin * tau < &1
     ==> &1 - ns_loc_tau0 qstar / &2 <
           drop(sndcart(pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3)
                                  (lift(&1 - tau)))) /\
         drop(sndcart(pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3)
                                (lift(&1 - tau)))) < &1 /\
         fstcart(pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3) (lift(&1 - tau)))$1 pow 2 +
         fstcart(pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3) (lift(&1 - tau)))$2 pow 2
           < &1 / &4 /\
         fstcart(pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3) (lift(&1 - tau)))$3 pow 2
           < ns_loc_z0 h qstar pow 2 / &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; VECTOR_3] THEN
  SUBGOAL_THEN `sqrt(&2 * Xin * tau) pow 2 = &2 * Xin * tau` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_loc_z0 h qstar`; `2`] REAL_POW_LT) THEN
  ASM_SIMP_TAC[NS_LOC_Z0_POS] THEN ASM_REAL_ARITH_TAC);;

let NS_LOC_UNB_ARITH = prove
 (`!x y w b c e0.
     &0 < x /\ &0 < y /\ &0 < e0 /\ &0 < b /\
     abs(x * w - e0) <= c * y /\ abs w <= b /\
     x < e0 / (&2 * (b + &1)) /\ y < e0 / (&2 * (abs c + &1))
     ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * (b + &1) /\ &0 < &2 * (abs c + &1)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x * (&2 * (b + &1)) < e0 /\ y * (&2 * (abs c + &1)) < e0`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LT_RDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `x * w <= x * b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c * y <= abs c * y` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_LOC_UNBOUNDED = prove
 (`!h qstar Xa Xext Xin e0 Hd A Bth p.
    ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p
    ==> ~bounded (IMAGE (ns_loc_velocity h qstar A Bth) {z | drop(sndcart z) < &1})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "agr" o CONJUNCT2 o MATCH_MP NS_LOC_AGREE) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `tau1:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ray"))) o MATCH_MP NS_LOCAL_FIELD_RAY) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_LOCAL_FIELD_PARAMS) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_ELIM_THM; NOT_EXISTS_THM] THEN
  X_GEN_TAC `b:real` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")) THEN
  MP_TAC(SPECL [`&1 / &2 + h`; `e0 / (&2 * (b + &1))`] NS_RPOW_SMALL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `d1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1")))] THEN
  MP_TAC(SPECL [`&2 * h`; `e0 / (&2 * (abs C + &1))`] NS_RPOW_SMALL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `d2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2")))] THEN
  MP_TAC(SPEC `qstar:real` NS_LOC_TAU0_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?tau. &0 < tau /\ tau < tau1 /\ tau < ns_loc_tau0 qstar / &2 /\
                      &8 * Xin * tau < &1 /\ tau < d1 /\ tau < d2`
  STRIP_ASSUME_TAC THENL
   [ABBREV_TAC `m = min (min tau1 (ns_loc_tau0 qstar / &2)) (min (&1 / (&8 * Xin)) (min d1 d2))` THEN
    SUBGOAL_THEN `&0 < &8 * Xin /\ &0 < &1 / (&8 * Xin)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < m /\ m <= tau1 /\ m <= ns_loc_tau0 qstar / &2 /\
                  m <= &1 / (&8 * Xin) /\ m <= d1 /\ m <= d2` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `m / &2` THEN
    SUBGOAL_THEN `m / &2 < &1 / (&8 * Xin)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `qstar:real`; `Xin:real`; `tau:real`] NS_LOC_RAY_IN_W) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "agr" (MP_TAC o SPEC `pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3)
                                           (lift(&1 - tau))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  USE_THEN "bd" (MP_TAC o SPEC `pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3)
                                          (lift(&1 - tau))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  USE_THEN "ray" (MP_TAC o SPEC `tau:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "d1" (MP_TAC o SPEC `tau:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "d2" (MP_TAC o SPEC `tau:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC NS_LOC_UNB_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`tau rpow (&1 / &2 + h)`; `tau rpow (&2 * h)`;
    `(ns_curl A (pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3) (lift(&1 - tau))) +
      Bth (pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3) (lift(&1 - tau))))$2`;
    `b:real`; `C:real`; `e0:real`] THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(ns_curl A (pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3)
                                        (lift(&1 - tau))) +
                   Bth (pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]:real^3)
                                  (lift(&1 - tau))))` THEN
  ASM_REWRITE_TAC[COMPONENT_LE_NORM]);;

