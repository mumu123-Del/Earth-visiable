(* ========================================================================= *)
(* File ns_pf_step_meanup.ml: the (R) update of a mean update,               *)
(* NS_PF_TOOLS_MEAN_UPDATE_R (with an integer-phase hypothesis), on top of   *)
(* ns_pf_step_tools.ml and of the state smoothness lemmas                    *)
(* NS_PF_STATE_RES_SMOOTH (ns_pf_state_res.ml) and                           *)
(* NS_PF_STATE_RES_LIFT_SMOOTH (ns_pf_state_p81.ml).                         *)
(*                                                                           *)
(* Fragment f0: base facts and exact algebraic identities of a mean update. *)
(* ========================================================================= *)

needs "src/ns_pf_step_tools.ml";;
(* NS_PF_STATE_RES_SMOOTH is in ns_pf_state_res.ml (which needs              *)
(* ns_pf_state_p81.ml).                                                      *)
needs "src/ns_pf_state_res.ml";;

prioritize_real();;

type_invention_error := true;;

(* Smoothness of the base flat error and axisymmetry of the base fields.     *)
let NS_PF_MU_BASE_EQUIV = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_EB c) /\
         (!cc ss z. cc pow 2 + ss pow 2 = &1 /\ drop(sndcart z) < &1
             ==> ns69_AB c (ns_rot cc ss z) = ns_rot3 cc ss (ns69_AB c z) /\
                 ns69_BB c (ns_rot cc ss z) = ns_rot3 cc ss (ns69_BB c z) /\
                 ns69_EB c (ns_rot cc ss z) = ns_rot3 cc ss (ns69_EB c z) /\
                 ns69_pB c (ns_rot cc ss z) = ns69_pB c z)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* Exact identities.                                                          *)
let NS_PF_MU_ST_PR_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (pm:real^(3,2)finite_sum->real^1) pm'.
     ns_st_pr c g us Hs wpr pm' =
     (\z y. ns_st_pr c g us Hs wpr pm z y +
            (pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)))`,
  REWRITE_TAC[ns_st_pr; FUN_EQ_THM] THEN VECTOR_ARITH_TAC);;

let NS_PF_MU_ST_POT_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) dPsi.
     ns_st_pot c g us Hs wpot (\p. Psi p + dPsi p) =
     (\z y. ns_st_pot c g us Hs wpot Psi z y +
            drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z))`,
  REWRITE_TAC[ns_st_pot; FUN_EQ_THM; DROP_ADD] THEN VECTOR_ARITH_TAC);;

let NS_PF_MU_WAVE_TERM_ADD = prove
 (`!Phi (A:num->complex) B (x:real^3).
     ns_wave_term Phi (\i. A i + B i) x = ns_wave_term Phi A x + ns_wave_term Phi B x`,
  REWRITE_TAC[ns_wave_term; ns_cyl2cart; COMPLEX_ADD_RDISTRIB; RE_ADD; VECTOR_3] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_3] THEN
  REAL_ARITH_TAC);;

let NS_PF_MU_WAVE_FIELD_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f1 z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs
     ==> ns_wave_field c g us Hs a (\lab m i p. f lab m i p + f1 lab m i p) z y =
         ns_wave_field c g us Hs a f z y + ns_wave_field c g us Hs a f1 z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field] THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD; NS_PF_CORE_LABS_AT_FINITE] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[GSYM VECTOR_ADD_LDISTRIB] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[NS_PF_MU_WAVE_TERM_ADD]);;

(* ========================================================================= *)
(* Fragment f1: rotation equivariance of the lifted mean fields, of the     *)
(* azimuthal frame and of the graph curl.                                    *)
(* ========================================================================= *)

let NS_PF_MU_ETH_ROT = prove
 (`!cc ss (x:real^3). cc pow 2 + ss pow 2 = &1 ==> ns_eth (ns_rot3 cc ss x) = ns_rot3 cc ss (ns_eth x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(ns_rot3 cc ss x)$1 pow 2 + (ns_rot3 cc ss x)$2 pow 2 = (x:real^3)$1 pow 2 + x$2 pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_rot3; VECTOR_3] THEN UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[ns_eth] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* An azimuthal lifted field built from a meridional field is equivariant.   *)
let NS_PF_MU_AZI_EQUIV = prove
 (`!(G:real^(3,2)finite_sum->real^1) cc ss (z:real^(3,1)finite_sum) (y:real^2).
     cc pow 2 + ss pow 2 = &1
     ==> drop(G(pastecart (ns_mer (ns_rot cc ss z)) y)) % ns_eth (fstcart (ns_rot cc ss z)) =
         ns_rot3 cc ss (drop(G(pastecart (ns_mer z) y)) % ns_eth (fstcart z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_CORE_MER_ROT; NS_PF_TOOLS_ROT_FST; NS_PF_MU_ETH_ROT] THEN
  MP_TAC(SPECL [`cc:real`; `ss:real`] NS_PF_TOOLS_ROT3_LINEAR) THEN SIMP_TAC[LINEAR_CMUL]);;

let NS_PF_MU_MER_INV = prove
 (`!(G:real^(3,2)finite_sum->real^N) cc ss (z:real^(3,1)finite_sum) (y:real^2).
     cc pow 2 + ss pow 2 = &1
     ==> G(pastecart (ns_mer (ns_rot cc ss z)) y) = G(pastecart (ns_mer z) y)`,
  SIMP_TAC[NS_PF_CORE_MER_ROT]);;

(* The graph curl of an equivariant field is equivariant.                     *)
let NS_PF_MU_GCURL_EQUIV = prove
 (`!h cc ss (Fv:real^(3,1)finite_sum->real^2->real^3) (S:real^((3,1)finite_sum,2)finite_sum->bool)
    (z:real^(3,1)finite_sum) (y:real^2).
     cc pow 2 + ss pow 2 = &1 /\ open S /\ pastecart z y IN S /\ pastecart (ns_rot cc ss z) y IN S /\
     smooth_map_on S (\w. Fv (fstcart w) (sndcart w)) /\
     (!z' y'. pastecart z' y' IN S ==> Fv (ns_rot cc ss z') y' = ns_rot3 cc ss (Fv z' y'))
     ==> ns_gcurl h Fv (ns_rot cc ss z) y = ns_rot3 cc ss (ns_gcurl h Fv z y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `cc:real`; `ss:real`; `ns_rot3 cc ss`; `Fv:real^(3,1)finite_sum->real^2->real^3`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_TOOLS_GP_EQUIV1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_TOOLS_ROT3_LINEAR] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_TOOLS_JOINT_DIFF THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  REWRITE_TAC[ns_gcurl] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* ========================================================================= *)
(* Fragment f2: the off-axis lifted domain ns_pf_mu_Sd (that of the state    *)
(* smoothness lemmas of ns_pf_state_res.ml and ns_pf_state_p81.ml) and       *)
(* smoothness of the pieces of a mean update there.                          *)
(* ========================================================================= *)

let ns_pf_mu_Sd = new_definition
 `ns_pf_mu_Sd (c:ns69ctx) (g:ns69geo) =
    {w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}`;;

let ns_pf_mu_azi = new_definition
 `ns_pf_mu_azi (G:real^(3,2)finite_sum->real^1) =
    \z:real^(3,1)finite_sum. \y:real^2. drop(G(pastecart (ns_mer z) y)) % ns_eth (fstcart z)`;;

let NS_PF_MU_SD = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c
     ==> open(ns_pf_mu_Sd c g) /\
         (!w. w IN ns_pf_mu_Sd c g ==> &0 < ns_rr2 (fstcart w)) /\
         (!cc ss w. cc pow 2 + ss pow 2 = &1 /\ w IN ns_pf_mu_Sd c g
                    ==> pastecart (ns_rot cc ss (fstcart w)) (sndcart w) IN ns_pf_mu_Sd c g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_mu_Sd] THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_FSTD; NS_PF_STATE_OPEN_D]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_mu_Sd; IN_ELIM_THM; ns_pfst_D; FSTCART_PASTECART] THEN
  SIMP_TAC[NS_PF_TOOLS_LD_ROT; NS_PF_CORE_RR2_ROT]);;

let NS_PF_MU_SD_LD = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) (y:real^2).
     z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\ &0 < ns_rr2 z
     ==> pastecart z y IN ns_pf_mu_Sd c g`,
  REWRITE_TAC[ns_pf_mu_Sd; ns_pfst_D; ns_pfst_qb; IN_ELIM_THM; FSTCART_PASTECART; ns_local_domain] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `ns69g_n0 g` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC);;

(* Mean-field facts of a regular state.                                       *)
let NS_PF_MU_REGULAR_MEANS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm.
     ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> FINITE Hs /\ ~(&0 IN Hs) /\
         smooth_map_on (ns_creg c g) Psi /\ smooth_map_on (ns_creg c g) vth /\
         smooth_map_on (ns_creg c g) pm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]);;

let NS_PF_MU_AZI_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (G:real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ smooth_map_on (ns_creg c g) G
     ==> smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_pf_mu_azi G (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_mu_Sd; ns_pf_mu_azi] THEN
  MATCH_MP_TAC NS_PF_STATE_ETHLIFT_SMOOTH THEN ASM_REWRITE_TAC[]);;

let NS_PF_MU_LIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (G:real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ smooth_map_on (ns_creg c g) G
     ==> smooth_map_on (ns_pf_mu_Sd c g) (\w. G(pastecart (ns_mer (fstcart w)) (sndcart w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_mu_Sd] THEN
  MATCH_MP_TAC NS_PF_STATE_MERLIFT_SMOOTH THEN ASM_REWRITE_TAC[]);;

(* The wave velocity is smooth off the axis.                                  *)
let NS_PF_MU_WAVE_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on (ns_pf_mu_Sd c g)
           (\w. ns_wave_pot c g us Hs wpot (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g)
           (\w. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pf_mu_Sd c g)
                  (\w. ns_wave_pot c g us Hs wpot (fstcart w) (sndcart w))` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_pf_mu_Sd c g =
                  {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_pfst_qb g)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[ns_pf_mu_Sd; ns_pfst_D; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN
    UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_st_regular] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_MU_SD) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f3: pointwise calculus of graph operators (additivity of the    *)
(* graph curl, locality of the graph residual, linearity in the pressure).  *)
(* ========================================================================= *)

let NS_PF_MU_GCURL_ADD = prove
 (`!h (U1:real^(3,1)finite_sum->real^2->real^3) U2 (z:real^(3,1)finite_sum) (y:real^2).
     (\w. U1 (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
     (\w. U2 (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gcurl h (\z y. U1 z y + U2 z y) z y = ns_gcurl h U1 z y + ns_gcurl h U2 z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gcurl] THEN
  ASM_SIMP_TAC[NS_PF_CORE_GP_ADD] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* Germ locality of Frechet derivatives and graph partials (no regularity). *)
let NS_PF_MU_FD_GERM = prove
 (`!(f:real^M->real^N) g x d.
     &0 < d /\ (!x'. dist(x',x) < d ==> f x' = g x')
     ==> frechet_derivative f (at x) = frechet_derivative g (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[frechet_derivative] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `f':real^M->real^N` THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THENL
   [MAP_EVERY EXISTS_TAC [`f:real^M->real^N`; `d:real`] THEN ASM_SIMP_TAC[];
    MAP_EVERY EXISTS_TAC [`g:real^M->real^N`; `d:real`] THEN ASM_SIMP_TAC[]]);;

let NS_PF_MU_GP_GERM = prove
 (`!h (U1:real^(3,1)finite_sum->real^2->real^N) U2 i (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\
     (!w. w IN S ==> U1 (fstcart w) (sndcart w) = U2 (fstcart w) (sndcart w))
     ==> ns_gpartial h i U1 z y = ns_gpartial h i U2 z y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_gpartial; partial_derivative] THEN BINOP_TAC THEN AP_THM_TAC THEN
  MATCH_MP_TAC NS_PF_MU_FD_GERM THEN EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THENL
   [X_GEN_TAC `z':real^(3,1)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z':real^(3,1)finite_sum) (y:real^2)` o
      check (fun th -> is_forall(concl th) && can (find_term (fun t -> t = `U2:real^(3,1)finite_sum->real^2->real^N`)) (concl th))) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[DIST_PASTECART_CANCEL] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y':real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y':real^2)` o
      check (fun th -> is_forall(concl th) && can (find_term (fun t -> t = `U2:real^(3,1)finite_sum->real^2->real^N`)) (concl th))) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[DIST_PASTECART_CANCEL] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[]]);;

(* The graph residual only depends on the fields near the point.             *)
let NS_PF_MU_GRES_LOCAL = prove
 (`!h (U1:real^(3,1)finite_sum->real^2->real^3) U2 (P1:real^(3,1)finite_sum->real^2->real^1) P2
    (S:real^((3,1)finite_sum,2)finite_sum->bool) (z:real^(3,1)finite_sum) (y:real^2).
     open S /\ pastecart z y IN S /\
     (!w. w IN S ==> U1 (fstcart w) (sndcart w) = U2 (fstcart w) (sndcart w) /\
                     P1 (fstcart w) (sndcart w) = P2 (fstcart w) (sndcart w))
     ==> ns_gresidual h U1 P1 z y = ns_gresidual h U2 P2 z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i w. w IN S ==> ns_gpartial h i (U1:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w) =
                                 ns_gpartial h i U2 (fstcart w) (sndcart w)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_MU_GP_GERM THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (U1:real^(3,1)finite_sum->real^2->real^3) z y = ns_gpartial h i U2 z y`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_MU_GP_GERM THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (P1:real^(3,1)finite_sum->real^2->real^1) z y = ns_gpartial h i P2 z y`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_MU_GP_GERM THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ns_gpartial h j (ns_gpartial h j (U1:real^(3,1)finite_sum->real^2->real^3)) z y =
                    ns_gpartial h j (ns_gpartial h j U2) z y` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_MU_GP_GERM THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U1:real^(3,1)finite_sum->real^2->real^3) z y = U2 z y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
      check (fun th -> can (find_term (fun t -> t = `P2:real^(3,1)finite_sum->real^2->real^1`)) (concl th) &&
                       is_forall(concl th))) THEN
    ASM_SIMP_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  REWRITE_TAC[ns_gresidual] THEN ASM_REWRITE_TAC[]);;

(* Linearity in the pressure.                                                 *)
let NS_PF_MU_GRES_PADD = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P1:real^(3,1)finite_sum->real^2->real^1) P2
    (z:real^(3,1)finite_sum) (y:real^2).
     (\w. P1 (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
     (\w. P2 (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gresidual h U (\z y. P1 z y + P2 z y) z y =
         ns_gresidual h U P2 z y + (lambda i. drop(ns_gpartial h i P1 z y)):real^3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gresidual] THEN ASM_SIMP_TAC[NS_PF_CORE_GP_ADD] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; DROP_ADD] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f4: the increments of a mean update on the off-axis domain.     *)
(* ========================================================================= *)

let NS_PF_MU_AZI_ADD = prove
 (`!(A:real^(3,2)finite_sum->real^1) B.
     ns_pf_mu_azi (\p. A p + B p) = (\z y. ns_pf_mu_azi A z y + ns_pf_mu_azi B z y)`,
  REWRITE_TAC[ns_pf_mu_azi; FUN_EQ_THM; DROP_ADD] THEN VECTOR_ARITH_TAC);;

(* Smoothness of the increments.                                              *)
let NS_PF_MU_INCR_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm'.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm'
     ==> smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_pf_mu_azi dPsi (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_pf_mu_azi dv (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g)
           (\w. pm'(pastecart (ns_mer (fstcart w)) (sndcart w)) - pm(pastecart (ns_mer (fstcart w)) (sndcart w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_MU_SD) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_MU_REGULAR_MEANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p`; `\p. (vth:real^(3,2)finite_sum->real^1) p + dv p`;
                 `pm':real^(3,2)finite_sum->real^1`] NS_PF_MU_REGULAR_MEANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns_pf_mu_azi dPsi (fstcart w) (sndcart w)) =
                  (\w. ns_pf_mu_azi (\p. Psi p + dPsi p) (fstcart w) (sndcart w) -
                       ns_pf_mu_azi Psi (fstcart w) (sndcart w))` SUBST1_TAC THENL
     [REWRITE_TAC[NS_PF_MU_AZI_ADD; FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[NS_PF_MU_AZI_SMOOTH];
    SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns_pf_mu_azi dv (fstcart w) (sndcart w)) =
                  (\w. ns_pf_mu_azi (\p. vth p + dv p) (fstcart w) (sndcart w) -
                       ns_pf_mu_azi vth (fstcart w) (sndcart w))` SUBST1_TAC THENL
     [REWRITE_TAC[NS_PF_MU_AZI_ADD; FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[NS_PF_MU_AZI_SMOOTH];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[NS_PF_MU_LIFT_SMOOTH]]);;

(* The velocity of the updated state.                                         *)
let NS_PF_MU_VEL_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm' (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' /\
     pastecart z y IN ns_pf_mu_Sd c g
     ==> ns_st_vel c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) z y =
         ns_st_vel c g us Hs wpot Psi vth z y +
         (ns_gcurl (ns69_h c) (ns_pf_mu_azi dPsi) z y + ns_pf_mu_azi dv z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_MU_SD) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`;
                 `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                 `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] NS_PF_MU_INCR_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`;
                 `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] NS_PF_STATE_POT_SMOOTH) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_mu_Sd] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_st_vel; NS_PF_MU_ST_POT_DIFF] THEN
  SUBGOAL_THEN `(\z y. ns_st_pot c g us Hs wpot Psi z y + drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) =
                (\z y. ns_st_pot c g us Hs wpot Psi z y + ns_pf_mu_azi dPsi z y)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_mu_azi]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_st_pot c g us Hs wpot Psi`; `ns_pf_mu_azi dPsi`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_GCURL_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_pf_mu_Sd c g` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_pf_mu_azi; DROP_ADD; VECTOR_ADD_RDISTRIB] THEN VECTOR_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f5: the residual change of a mean update on the off-axis domain *)
(* is the residual change A of axisymmetric data plus the F1 cross terms.    *)
(* ========================================================================= *)

let ns_pf_mu_W = new_definition
 `ns_pf_mu_W (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
             (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) =
    ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot)`;;

let ns_pf_mu_V = new_definition
 `ns_pf_mu_V (c:ns69ctx) (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) =
    \z:real^(3,1)finite_sum. \y:real^2. ns_gcurl (ns69_h c) (ns_pf_mu_azi dPsi) z y + ns_pf_mu_azi dv z y`;;

let ns_pf_mu_Q = new_definition
 `ns_pf_mu_Q (pm:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1) =
    \z:real^(3,1)finite_sum. \y:real^2. pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)`;;

let ns_pf_mu_M = new_definition
 `ns_pf_mu_M (c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot (Psi:real^(3,2)finite_sum->real^1) vth =
    \z:real^(3,1)finite_sum. \y:real^2.
      ns_st_vel c g us Hs wpot Psi vth z y - ns_pf_mu_W c g us Hs wpot z y`;;

let ns_pf_mu_A = new_definition
 `ns_pf_mu_A (c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot (Psi:real^(3,2)finite_sum->real^1) vth dPsi dv pm pm' =
    \z:real^(3,1)finite_sum. \y:real^2.
      ns_gresidual (ns69_h c)
        (\z y. ns_pf_mu_M c g us Hs wpot Psi vth z y + ns_pf_mu_V c dPsi dv z y) (ns_pf_mu_Q pm pm') z y -
      ns_gresidual (ns69_h c) (ns_pf_mu_M c g us Hs wpot Psi vth) (\z y. vec 0) z y`;;

let ns_pf_mu_cross = new_definition
 `ns_pf_mu_cross h (W:real^(3,1)finite_sum->real^2->real^3) (V:real^(3,1)finite_sum->real^2->real^3) =
    \z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) + vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y)`;;

(* Smoothness of all pieces on the off-axis domain.                           *)
let NS_PF_MU_PIECES_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm'.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm'
     ==> smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_st_vel c g us Hs wpot Psi vth (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_st_pr c g us Hs wpr pm (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g)
           (\w. ns_st_vel c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_st_pr c g us Hs wpr pm' (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_pf_mu_W c g us Hs wpot (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_pf_mu_V c dPsi dv (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_pf_mu_Q pm pm' (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pf_mu_Sd c g) (\w. ns_pf_mu_M c g us Hs wpot Psi vth (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_MU_SD) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_STATE_VEL_PR_SMOOTH) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p`; `\p. (vth:real^(3,2)finite_sum->real^1) p + dv p`;
                 `pm':real^(3,2)finite_sum->real^1`] NS_PF_STATE_VEL_PR_SMOOTH) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_MU_WAVE_SMOOTH) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                 `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] NS_PF_MU_INCR_SMOOTH) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_mu_Sd] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_pf_mu_W; ns_pf_mu_V; ns_pf_mu_Q; ns_pf_mu_M] THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns_gcurl`)) (concl th))) THEN
    REWRITE_TAC[]]);;

(* Vector bookkeeping of the decomposition.                                  *)
let NS_PF_MU_COMB = prove
 (`!a b e gU gM vVV vVW vWV c d:real^3.
     a - b = gU + vVV /\ gU = gM + vVW + vWV /\ gM = c - d - vVV
     ==> a - e - (b - e) = c - d + (vWV + vVW)`,
  REPEAT GEN_TAC THEN VECTOR_ARITH_TAC);;

(* The decomposition of the residual change on the off-axis domain.          *)
let NS_PF_MU_DECOMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm' (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' /\
     pastecart z y IN ns_pf_mu_Sd c g
     ==> ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' z y -
         ns_st_res c g us Hs wpot wpr Psi vth pm z y =
         ns_pf_mu_A c g us Hs wpot Psi vth dPsi dv pm pm' z y +
         ns_pf_mu_cross (ns69_h c) (ns_pf_mu_W c g us Hs wpot) (ns_pf_mu_V c dPsi dv) z y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!w. w IN ns_pf_mu_Sd c g
        ==> ns_st_vel c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) (fstcart w) (sndcart w) =
            ns_st_vel c g us Hs wpot Psi vth (fstcart w) (sndcart w) +
            ns_pf_mu_V c dPsi dv (fstcart w) (sndcart w) /\
            ns_st_pr c g us Hs wpr pm' (fstcart w) (sndcart w) =
            ns_st_pr c g us Hs wpr pm (fstcart w) (sndcart w) + ns_pf_mu_Q pm pm' (fstcart w) (sndcart w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_pf_mu_V; ns_pf_mu_Q] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_VEL_DIFF THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `pm:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[PASTECART_FST_SND];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                     `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                     `pm:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`]
             NS_PF_MU_ST_PR_DIFF) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                 `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] NS_PF_MU_PIECES_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_st_res; ns_pf_mu_A; ns_pf_mu_cross] THEN
  SUBGOAL_THEN
   `ns_gresidual (ns69_h c) (ns_st_vel c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p))
                 (ns_st_pr c g us Hs wpr pm') z y =
    ns_gresidual (ns69_h c) (\z y. ns_st_vel c g us Hs wpot Psi vth z y + ns_pf_mu_V c dPsi dv z y)
                 (\z y. ns_st_pr c g us Hs wpr pm z y + ns_pf_mu_Q pm pm' z y) z y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_GRES_LOCAL THEN EXISTS_TAC `ns_pf_mu_Sd c g` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `U = ns_st_vel c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1) vth` THEN
  ABBREV_TAC `Pr = ns_st_pr c g us Hs wpr (pm:real^(3,2)finite_sum->real^1)` THEN
  ABBREV_TAC `W = ns_pf_mu_W c g us Hs wpot` THEN
  ABBREV_TAC `V = ns_pf_mu_V c (dPsi:real^(3,2)finite_sum->real^1) dv` THEN
  ABBREV_TAC `Q = ns_pf_mu_Q (pm:real^(3,2)finite_sum->real^1) pm'` THEN
  ABBREV_TAC `M = ns_pf_mu_M c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1) vth` THEN
  SUBGOAL_THEN `(U:real^(3,1)finite_sum->real^2->real^3) = (\z y. M z y + W z y)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "M"; "W"] THEN REWRITE_TAC[ns_pf_mu_M; FUN_EQ_THM] THEN
    REPEAT GEN_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_MU_COMB THEN
  MAP_EVERY EXISTS_TAC
   [`ns_glin (ns69_h c) (U:real^(3,1)finite_sum->real^2->real^3) Pr V Q z y`;
    `ns_glin (ns69_h c) (M:real^(3,1)finite_sum->real^2->real^3) Pr V Q z y`;
    `vsum(1..3) (\j. (V:real^(3,1)finite_sum->real^2->real^3) z y$j % ns_gpartial (ns69_h c) j V z y)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_glin] THEN VECTOR_ARITH_TAC;
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THEN
    MATCH_MP_TAC NS_PF_CORE_GLIN_SPLIT THEN EXISTS_TAC `ns_pf_mu_Sd c g` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_glin] THEN
    MP_TAC(ISPECL [`ns69_h c`; `\z y. (M:real^(3,1)finite_sum->real^2->real^3) z y + V z y`;
                   `Pr:real^(3,1)finite_sum->real^2->real^1`; `Q:real^(3,1)finite_sum->real^2->real^1`;
                   `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_GRES_PADD) THEN
    MP_TAC(ISPECL [`ns69_h c`; `M:real^(3,1)finite_sum->real^2->real^3`;
                   `Pr:real^(3,1)finite_sum->real^2->real^1`; `\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^1`;
                   `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_GRES_PADD) THEN
    REWRITE_TAC[VECTOR_ADD_RID; ETA_AX; DIFFERENTIABLE_CONST] THEN
    SUBGOAL_THEN `(\w. (Pr:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w))
                    differentiable (at (pastecart z y)) /\
                  (\w. (Q:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w))
                    differentiable (at (pastecart z y))` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_PF_TOOLS_JOINT_DIFF THEN
      EXISTS_TAC `ns_pf_mu_Sd c g` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f6: near the axis (X < Xa) a mean update changes nothing: the    *)
(* mean fields of both states vanish there (Lemma NS_PF_SB_MEAN_ZERO), so    *)
(* the residuals agree and the cross terms vanish (germ locality).           *)
(* ========================================================================= *)

let NS_PF_MU_GCURL_LOCAL = prove
 (`!h (F1:real^(3,1)finite_sum->real^2->real^3) F2 (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\
     (!w. w IN S ==> F1 (fstcart w) (sndcart w) = F2 (fstcart w) (sndcart w))
     ==> ns_gcurl h F1 z y = ns_gcurl h F2 z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gcurl] THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (F1:real^(3,1)finite_sum->real^2->real^3) z y = ns_gpartial h i F2 z y`
    (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC NS_PF_MU_GP_GERM THEN
  EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_MU_GP_ZERO = prove
 (`!h i (z:real^(3,1)finite_sum) (y:real^2).
     ns_gpartial h i (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^N) z y = vec 0`,
  REWRITE_TAC[ns_gpartial; partial_derivative; FRECHET_DERIVATIVE_CONST_AT; VECTOR_ADD_LID]);;

let NS_PF_MU_GCURL_ZERO = prove
 (`!h (z:real^(3,1)finite_sum) (y:real^2).
     ns_gcurl h (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3) z y = vec 0`,
  REWRITE_TAC[ns_gcurl; NS_PF_MU_GP_ZERO; VEC_COMPONENT; REAL_SUB_REFL] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT]);;

let NS_PF_MU_NEAR_OPEN = prove
 (`!h qb a. &0 < h /\ h < &1 / &2
            ==> open {w:real^((3,1)finite_sum,2)finite_sum |
                        fstcart w IN ns_local_domain h qb /\ ns_XX h (fstcart w) < a}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `qb:real`; `a:real`] NS_PF_SB_OPEN_DOM_XLT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o INST_TYPE [`:2`,`:N`] o MATCH_MP NS_PF_SB_OPEN_FST_PRE) THEN
  REWRITE_TAC[IN_ELIM_THM]);;

(* The mean fields of a state with the axis and class clauses vanish where   *)
(* X < Xa on the local domain.                                               *)
let NS_PF_MU_NEAR_MEANS = prove
 (`!(c:ns69ctx) (g:ns69geo) (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\
     (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) Psi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) vth /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm /\
     z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\ ns_XX (ns69_h c) z < ns69_Xa c
     ==> Psi(pastecart (ns_mer z) y) = vec 0 /\ vth(pastecart (ns_mer z) y) = vec 0 /\
         pm(pastecart (ns_mer z) y) = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_MEAN_ZERO THENL
   [MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`];
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c)`; `&9 / &10`];
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `ns69g_n0 g`; `&2 * ns_aexp (ns69_h c)`; `&9 / &10`]] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* Near the axis the residual is unchanged and the cross terms vanish.       *)
let NS_PF_MU_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm' (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\
     (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) Psi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) vth /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm /\
     (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0 /\ pm' p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) (\p. Psi p + dPsi p) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) (\p. vth p + dv p) /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm' /\
     z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\ ns_XX (ns69_h c) z < ns69_Xa c
     ==> ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' z y =
         ns_st_res c g us Hs wpot wpr Psi vth pm z y /\
         ns_pf_mu_cross (ns69_h c) (ns_pf_mu_W c g us Hs wpot) (ns_pf_mu_V c dPsi dv) z y = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `N = {w:real^((3,1)finite_sum,2)finite_sum |
                     fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
                     ns_XX (ns69_h c) (fstcart w) < ns69_Xa c}` THEN
  SUBGOAL_THEN `open (N:real^((3,1)finite_sum,2)finite_sum->bool) /\ pastecart z y IN N` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[NS_PF_MU_NEAR_OPEN; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN N
        ==> (Psi:real^(3,2)finite_sum->real^1) (pastecart (ns_mer (fstcart w)) (sndcart w)) = vec 0 /\
            (vth:real^(3,2)finite_sum->real^1) (pastecart (ns_mer (fstcart w)) (sndcart w)) = vec 0 /\
            (pm:real^(3,2)finite_sum->real^1) (pastecart (ns_mer (fstcart w)) (sndcart w)) = vec 0 /\
            (dPsi:real^(3,2)finite_sum->real^1) (pastecart (ns_mer (fstcart w)) (sndcart w)) = vec 0 /\
            (dv:real^(3,2)finite_sum->real^1) (pastecart (ns_mer (fstcart w)) (sndcart w)) = vec 0 /\
            (pm':real^(3,2)finite_sum->real^1) (pastecart (ns_mer (fstcart w)) (sndcart w)) = vec 0`
  (LABEL_TAC "van") THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p`;
                   `\p. (vth:real^(3,2)finite_sum->real^1) p + dv p`; `pm':real^(3,2)finite_sum->real^1`;
                   `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`; `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`]
           NS_PF_MU_NEAR_MEANS) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `Psi:real^(3,2)finite_sum->real^1`;
                   `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`;
                   `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`; `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`]
           NS_PF_MU_NEAR_MEANS) THEN
    ASM_SIMP_TAC[VECTOR_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN N
        ==> ns_st_pot c g us Hs wpot (\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p) (fstcart w) (sndcart w) =
            ns_st_pot c g us Hs wpot Psi (fstcart w) (sndcart w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "van" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(w:real^((3,1)finite_sum,2)finite_sum) IN N`))) THEN REWRITE_TAC[ns_st_pot] THEN ASM_REWRITE_TAC[VECTOR_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN N
        ==> ns_st_vel c g us Hs wpot (\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p) (\p. vth p + dv p)
              (fstcart w) (sndcart w) =
            ns_st_vel c g us Hs wpot Psi vth (fstcart w) (sndcart w) /\
            ns_st_pr c g us Hs wpr pm' (fstcart w) (sndcart w) =
            ns_st_pr c g us Hs wpr pm (fstcart w) (sndcart w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "van" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(w:real^((3,1)finite_sum,2)finite_sum) IN N`))) THEN REWRITE_TAC[ns_st_vel; ns_st_pr] THEN ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC NS_PF_MU_GCURL_LOCAL THEN
    EXISTS_TAC `N:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN N ==> ns_pf_mu_V c (dPsi:real^(3,2)finite_sum->real^1) dv (fstcart w) (sndcart w) = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_pf_mu_V] THEN
    SUBGOAL_THEN `ns_gcurl (ns69_h c) (ns_pf_mu_azi (dPsi:real^(3,2)finite_sum->real^1)) (fstcart w) (sndcart w) =
                  ns_gcurl (ns69_h c) (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3) (fstcart w) (sndcart w)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_GCURL_LOCAL THEN
      EXISTS_TAC `N:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[PASTECART_FST_SND] THEN
      X_GEN_TAC `w':real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "van" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(w':real^((3,1)finite_sum,2)finite_sum) IN N`))) THEN ASM_REWRITE_TAC[ns_pf_mu_azi; DROP_VEC; VECTOR_MUL_LZERO];
      ALL_TAC] THEN
    USE_THEN "van" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(w:real^((3,1)finite_sum,2)finite_sum) IN N`))) THEN ASM_REWRITE_TAC[NS_PF_MU_GCURL_ZERO; ns_pf_mu_azi; DROP_VEC; VECTOR_MUL_LZERO;
                                   VECTOR_ADD_LID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_st_res] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_PF_MU_GRES_LOCAL THEN
    EXISTS_TAC `N:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_mu_V c (dPsi:real^(3,2)finite_sum->real^1) dv z y = vec 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)`) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ns_gpartial (ns69_h c) j (ns_pf_mu_V c (dPsi:real^(3,2)finite_sum->real^1) dv) z y = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN `ns_gpartial (ns69_h c) j (ns_pf_mu_V c (dPsi:real^(3,2)finite_sum->real^1) dv) z y =
                  ns_gpartial (ns69_h c) j (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3) z y`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_GP_GERM THEN
      EXISTS_TAC `N:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[NS_PF_MU_GP_ZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_mu_cross; VEC_COMPONENT; VECTOR_MUL_LZERO; VECTOR_MUL_RZERO; VSUM_0;
                  VECTOR_ADD_LID]);;

(* ========================================================================= *)
(* Fragment f7: the angular mean along one orbit: integrability of the orbit *)
(* integrand (smooth fields on open rotation-invariant off-axis sets, or     *)
(* physical fields smooth on the local domain), linearity, the orbit-local   *)
(* axisymmetric mean, the mean of zero.  (The orbit smoothness and frame     *)
(* lemmas follow those of ns_pf_step1.ml, which depends on this file.)       *)
(* ========================================================================= *)

let ns_pf_mu_orbint = new_definition
 `ns_pf_mu_orbint (V:real^(3,1)finite_sum->real^2->real^3) z y <=>
    (\t. ns_cylc (fstcart (ns_rot (cos(drop t)) (sin(drop t)) z))
                 (V (ns_rot (cos(drop t)) (sin(drop t)) z) y))
    integrable_on interval[lift(&0),lift(&2 * pi)]`;;

let NS_PF_MU_ORBIT_SMOOTH = prove
 (`!(z:real^(3,1)finite_sum) (y:real^2).
     smooth_map_on (:real^1) (\t. pastecart (ns_rot (cos(drop t)) (sin(drop t)) z) y)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\t:real^1. lift(cos(drop t))) /\
                smooth_map_on (:real^1) (\t:real^1. lift(sin(drop t)))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COS; MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_SIN] THEN
    REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID];
    ALL_TAC] THEN
  REWRITE_TAC[ns_rot] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
         TRY CONJ_TAC) THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
  CONJ_TAC THENL [MATCH_MP_TAC NS_PF_CYCLE_SM_SUB; MATCH_MP_TAC NS_PF_CYCLE_SM_ADD] THEN
  REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; ETA_AX]);;

let NS_PF_MU_FRAME_SMOOTH = prove
 (`!(S:real^((3,1)finite_sum,2)finite_sum->bool).
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w))
     ==> smooth_map_on S (\w. ns_er (fstcart (fstcart w))) /\
         smooth_map_on S (\w. ns_eth (fstcart (fstcart w)))`,
  REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN `!F0:real^(3,1)finite_sum->real^3.
                   smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} F0
                   ==> smooth_map_on (S:real^((3,1)finite_sum,2)finite_sum->bool) (\w. F0 (fstcart w))`
    MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (F0:real^(3,1)finite_sum->real^3) (fstcart w)) =
                  F0 o fstcart` SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[NS_FL_OPEN_RR2_POS];
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
      SUBGOAL_THEN `(fstcart:real^((3,1)finite_sum,2)finite_sum->real^(3,1)finite_sum) = fstcart o (\x. x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[LINEAR_FSTCART; SMOOTH_MAP_ON_ID]];
    ALL_TAC]) THEN
  REWRITE_TAC[NS_PF_SB_ER_SMOOTH; NS_PF_SB_ETH_SMOOTH]);;

let NS_PF_MU_CYLC_SMOOTH = prove
 (`!(S:real^((3,1)finite_sum,2)finite_sum->bool) (V:real^(3,1)finite_sum->real^2->real^3).
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\ smooth_map_on S (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on S (\w. ns_cylc (fstcart (fstcart w)) (V (fstcart w) (sndcart w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `S:real^((3,1)finite_sum,2)finite_sum->bool` NS_PF_MU_FRAME_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ns_cylc] THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_TOOLS_SM_COMPONENT THEN ASM_REWRITE_TAC[]]);;

(* Orbits in an open off-axis set where the field is smooth are integrable. *)
let NS_PF_MU_ORBINT_SMOOTH = prove
 (`!(S:real^((3,1)finite_sum,2)finite_sum->bool) (V:real^(3,1)finite_sum->real^2->real^3) z y.
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\ smooth_map_on S (\w. V (fstcart w) (sndcart w)) /\
     (!t. pastecart (ns_rot (cos(drop t)) (sin(drop t)) z) y IN S)
     ==> ns_pf_mu_orbint V z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_mu_orbint] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MP_TAC(ISPECL [`S:real^((3,1)finite_sum,2)finite_sum->bool`; `V:real^(3,1)finite_sum->real^2->real^3`]
         NS_PF_MU_CYLC_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. ns_cylc (fstcart (ns_rot (cos(drop t)) (sin(drop t)) z))
                        ((V:real^(3,1)finite_sum->real^2->real^3) (ns_rot (cos(drop t)) (sin(drop t)) z) y)) =
    (\w. ns_cylc (fstcart (fstcart w)) (V (fstcart w) (sndcart w))) o
    (\t. pastecart (ns_rot (cos(drop t)) (sin(drop t)) z) y)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    REWRITE_TAC[NS_PF_MU_ORBIT_SMOOTH];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

(* The orbit of a point of the off-axis domain is integrable for smooth     *)
(* fields there.                                                             *)
let NS_PF_MU_ORBINT_SD = prove
 (`!(c:ns69ctx) (g:ns69geo) (V:real^(3,1)finite_sum->real^2->real^3) z y.
     ns69_fixed c /\ smooth_map_on (ns_pf_mu_Sd c g) (\w. V (fstcart w) (sndcart w)) /\
     pastecart z y IN ns_pf_mu_Sd c g
     ==> ns_pf_mu_orbint V z y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_MU_ORBINT_SMOOTH THEN EXISTS_TAC `ns_pf_mu_Sd c g` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:real^1` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`cos(drop t)`; `sin(drop t)`; `pastecart (z:real^(3,1)finite_sum) (y:real^2)`]) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_TOOLS_COS_SIN]);;

(* Physical fields smooth on the local domain have integrable orbits at the *)
(* physical point.                                                           *)
let NS_PF_MU_ORBINT_PHYS = prove
 (`!h qb (V:real^(3,1)finite_sum->real^2->real^3) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h qb) (ns_phys h V) /\
     z IN ns_local_domain h qb
     ==> ns_pf_mu_orbint V z (ns_yph h (ns_mer z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `qb:real`; `ns_phys h (V:real^(3,1)finite_sum->real^2->real^3)`;
                 `z:real^(3,1)finite_sum`] NS_PF_TOOLS_GSLICE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C CONJ (SPEC `fstcart(z:real^(3,1)finite_sum)` NS_PF_CORE_CYLC_LINEAR)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRABLE_LINEAR) THEN
  REWRITE_TAC[ns_pf_mu_orbint] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `t:real^1` THEN
  SUBGOAL_THEN `cos(drop t) pow 2 + sin(drop t) pow 2 = &1` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_TOOLS_COS_SIN]; ALL_TAC] THEN
  REWRITE_TAC[ns_phys] THEN ASM_SIMP_TAC[NS_PF_CORE_MER_ROT] THEN
  ABBREV_TAC `u = (V:real^(3,1)finite_sum->real^2->real^3) (ns_rot (cos(drop t)) (sin(drop t)) z)
                    (ns_yph h (ns_mer z))` THEN
  REWRITE_TAC[NS_PF_TOOLS_ROT_FST] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM(MATCH_MP NS_PF_TOOLS_ROT3_INV (ASSUME
    `cos(drop t) pow 2 + sin(drop t) pow 2 = &1`))] THEN
  ASM_SIMP_TAC[NS_PF_TOOLS_CYLC_ROT3]);;

(* Linearity of the angular mean along an integrable orbit.                 *)
let NS_PF_MU_CYL2CART_LINEAR = prove
 (`!x:real^3. linear (ns_cyl2cart x)`,
  GEN_TAC THEN REWRITE_TAC[linear; ns_cyl2cart; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_MU_AMEAN_ADD = prove
 (`!(V1:real^(3,1)finite_sum->real^2->real^3) V2 z y.
     ns_pf_mu_orbint V1 z y /\ ns_pf_mu_orbint V2 z y
     ==> ns_amean (\z y. V1 z y + V2 z y) z y = ns_amean V1 z y + ns_amean V2 z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_orbint] THEN STRIP_TAC THEN REWRITE_TAC[ns_amean] THEN
  REWRITE_TAC[MATCH_MP LINEAR_ADD (SPEC `x:real^3` NS_PF_CORE_CYLC_LINEAR)] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; VECTOR_ADD_LDISTRIB;
               MATCH_MP LINEAR_ADD (SPEC `fstcart(z:real^(3,1)finite_sum)` NS_PF_MU_CYL2CART_LINEAR)]);;

let NS_PF_MU_ORBINT_ADD = prove
 (`!(V1:real^(3,1)finite_sum->real^2->real^3) V2 z y.
     ns_pf_mu_orbint V1 z y /\ ns_pf_mu_orbint V2 z y ==> ns_pf_mu_orbint (\z y. V1 z y + V2 z y) z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_orbint] THEN STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP LINEAR_ADD (SPEC `x:real^3` NS_PF_CORE_CYLC_LINEAR)] THEN
  MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC[]);;

let NS_PF_MU_ORBINT_SUB = prove
 (`!(V1:real^(3,1)finite_sum->real^2->real^3) V2 z y.
     ns_pf_mu_orbint V1 z y /\ ns_pf_mu_orbint V2 z y ==> ns_pf_mu_orbint (\z y. V1 z y - V2 z y) z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_orbint] THEN STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP LINEAR_SUB (SPEC `x:real^3` NS_PF_CORE_CYLC_LINEAR)] THEN
  MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC[]);;

let NS_PF_MU_ORBIT_EQ = prove
 (`!(V:real^(3,1)finite_sum->real^2->real^3) V' z y.
     (!t. V (ns_rot (cos(drop t)) (sin(drop t)) z) y = V' (ns_rot (cos(drop t)) (sin(drop t)) z) y)
     ==> ns_amean V z y = ns_amean V' z y /\ (ns_pf_mu_orbint V z y <=> ns_pf_mu_orbint V' z y)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_amean; ns_pf_mu_orbint]);;

let NS_PF_MU_AMEAN_ZERO_FIELD = prove
 (`!(z:real^(3,1)finite_sum) (y:real^2).
     ns_amean (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3) z y = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_amean] THEN
  REWRITE_TAC[MATCH_MP LINEAR_0 (SPEC `x:real^3` NS_PF_CORE_CYLC_LINEAR)] THEN
  REWRITE_TAC[INTEGRAL_0; VECTOR_MUL_RZERO] THEN
  REWRITE_TAC[MATCH_MP LINEAR_0 (SPEC `fstcart(z:real^(3,1)finite_sum)` NS_PF_MU_CYL2CART_LINEAR)]);;

(* The orbit-local axisymmetric mean (NS_PF_TOOLS_AXI_MEAN at one point).   *)
let NS_PF_MU_AXI_MEAN_AT = prove
 (`!(V:real^(3,1)finite_sum->real^2->real^3) z y.
    (!cc ss. cc pow 2 + ss pow 2 = &1 ==> V (ns_rot cc ss z) y = ns_rot3 cc ss (V z y))
    ==> ns_amean V z y = V z y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_amean] THEN
  SUBGOAL_THEN
   `!s:real^1. ns_cylc (fstcart (ns_rot (cos(drop s)) (sin(drop s)) z))
                       ((V:real^(3,1)finite_sum->real^2->real^3) (ns_rot (cos(drop s)) (sin(drop s)) z) y) =
               ns_cylc (fstcart z) (V z y)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_TOOLS_COS_SIN; NS_PF_TOOLS_ROT_FST; NS_PF_TOOLS_CYLC_ROT3];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_CONST] THEN
  SUBGOAL_THEN `content(interval[lift(&0),lift(&2 * pi)]) = &2 * pi` SUBST1_TAC THENL
   [SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID] THEN
  ASM_CASES_TAC `&0 < (fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2` THENL
   [ASM_SIMP_TAC[NS_PF_TOOLS_CYL2CART_CYLC]; ALL_TAC] THEN
  SUBGOAL_THEN `(fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2 = &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$2` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_TOOLS_CYL2CART_CYLC_AXIS] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NS_PF_TOOLS_ROT3_QUARTER THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `&1`]) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_rot (&0) (&1) (z:real^(3,1)finite_sum) = z` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `(fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2 = &0` THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP (REAL_ARITH `a pow 2 + b pow 2 = &0 /\ &0 <= a pow 2 /\ &0 <= b pow 2
                                                      ==> a pow 2 = &0 /\ b pow 2 = &0`)
                                  (CONJ th (CONJ (SPEC `(fstcart (z:real^(3,1)finite_sum))$1` REAL_LE_POW_2)
                                                 (SPEC `(fstcart (z:real^(3,1)finite_sum))$2` REAL_LE_POW_2))))) THEN
    REWRITE_TAC[REAL_POW_EQ_0; ARITH] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_rot] THEN GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC;
    MESON_TAC[]]);;

(* ========================================================================= *)
(* Fragment f8: rotation equivariance on the off-axis domain of the         *)
(* axisymmetric part M of the velocity, of the mean increment V, of the     *)
(* pressure increment Q, and hence of the axisymmetric residual change A.   *)
(* ========================================================================= *)

let NS_PF_MU_SD_POINT = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) (y:real^2).
     pastecart z y IN ns_pf_mu_Sd c g ==> drop(sndcart z) < &1 /\ &0 < ns_rr2 z`,
  REWRITE_TAC[ns_pf_mu_Sd; ns_pfst_D; ns_local_domain; IN_ELIM_THM; FSTCART_PASTECART] THEN
  SIMP_TAC[]);;

let NS_PF_MU_SD_ROT = prove
 (`!(c:ns69ctx) (g:ns69geo) cc ss (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\ cc pow 2 + ss pow 2 = &1 /\ pastecart z y IN ns_pf_mu_Sd c g
     ==> pastecart (ns_rot cc ss z) y IN ns_pf_mu_Sd c g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`cc:real`; `ss:real`; `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] o
             CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]);;

(* The axisymmetric potential part K = (state potential) - (wave potential). *)
let NS_PF_MU_K_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on (ns_pf_mu_Sd c g)
           (\w. ns_st_pot c g us Hs wpot Psi (fstcart w) (sndcart w) -
                ns_wave_pot c g us Hs wpot (fstcart w) (sndcart w)) /\
         (!cc ss z y. cc pow 2 + ss pow 2 = &1 /\ pastecart z y IN ns_pf_mu_Sd c g
            ==> ns_st_pot c g us Hs wpot Psi (ns_rot cc ss z) y - ns_wave_pot c g us Hs wpot (ns_rot cc ss z) y =
                ns_rot3 cc ss (ns_st_pot c g us Hs wpot Psi z y - ns_wave_pot c g us Hs wpot z y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_pf_mu_Sd] THEN MATCH_MP_TAC NS_PF_STATE_POT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                     `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                     `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                     `pm:real^(3,2)finite_sum->real^1`] NS_PF_MU_WAVE_SMOOTH) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_SD_POINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_MU_BASE_EQUIV) THEN
  DISCH_THEN(MP_TAC o SPECL [`cc:real`; `ss:real`; `z:real^(3,1)finite_sum`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_st_pot; VECTOR_ARITH `(a + w + b) - w:real^3 = a + b`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Psi:real^(3,2)finite_sum->real^1`; `cc:real`; `ss:real`; `z:real^(3,1)finite_sum`;
                 `y:real^2`] NS_PF_MU_AZI_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP LINEAR_ADD (SPECL [`cc:real`; `ss:real`] NS_PF_TOOLS_ROT3_LINEAR)]);;

(* On the off-axis domain M = curl K + B_base + v_theta e_theta.             *)
let NS_PF_MU_M_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\ pastecart z y IN ns_pf_mu_Sd c g
     ==> ns_pf_mu_M c g us Hs wpot Psi vth z y =
         ns_gcurl (ns69_h c) (\z y. ns_st_pot c g us Hs wpot Psi z y - ns_wave_pot c g us Hs wpot z y) z y +
         ns69_BB c z + ns_pf_mu_azi vth z y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_MU_K_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_MU_WAVE_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_st_pot c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1) =
    (\z y. (ns_st_pot c g us Hs wpot Psi z y - ns_wave_pot c g us Hs wpot z y) + ns_wave_pot c g us Hs wpot z y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_gcurl (ns69_h c) (ns_st_pot c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1)) z y =
    ns_gcurl (ns69_h c) (\z y. ns_st_pot c g us Hs wpot Psi z y - ns_wave_pot c g us Hs wpot z y) z y +
    ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) z y`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
    MP_TAC(ISPECL [`ns69_h c`;
                   `\z:real^(3,1)finite_sum. \y:real^2.
                      ns_st_pot c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1) z y -
                      ns_wave_pot c g us Hs wpot z y`;
                   `ns_wave_pot c g us Hs wpot`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_GCURL_ADD) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_TOOLS_JOINT_DIFF THEN EXISTS_TAC `ns_pf_mu_Sd c g` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_mu_M; ns_pf_mu_W; ns_st_vel; ns_pf_mu_azi] THEN ASM_REWRITE_TAC[] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_MU_M_EQUIV = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    cc ss (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     cc pow 2 + ss pow 2 = &1 /\ pastecart z y IN ns_pf_mu_Sd c g
     ==> ns_pf_mu_M c g us Hs wpot Psi vth (ns_rot cc ss z) y =
         ns_rot3 cc ss (ns_pf_mu_M c g us Hs wpot Psi vth z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (ns_rot cc ss (z:real^(3,1)finite_sum)) (y:real^2) IN ns_pf_mu_Sd c g` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_SD_ROT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_MU_K_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_SD_POINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_MU_M_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`ns69_h c`; `cc:real`; `ss:real`;
                 `\z:real^(3,1)finite_sum. \y:real^2.
                    ns_st_pot c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1) z y -
                    ns_wave_pot c g us Hs wpot z y`;
                 `ns_pf_mu_Sd c g`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_GCURL_EQUIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`z':real^(3,1)finite_sum`; `y':real^2`] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns_rot3`)) (concl th) &&
                                                         can (find_term (fun t -> t = `ns_wave_pot`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_MU_BASE_EQUIV) THEN
  DISCH_THEN(MP_TAC o SPECL [`cc:real`; `ss:real`; `z:real^(3,1)finite_sum`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`vth:real^(3,2)finite_sum->real^1`; `cc:real`; `ss:real`; `z:real^(3,1)finite_sum`;
                 `y:real^2`] NS_PF_MU_AZI_EQUIV) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_mu_azi] THEN
  REWRITE_TAC[ns_pf_mu_azi] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP LINEAR_ADD (SPECL [`cc:real`; `ss:real`] NS_PF_TOOLS_ROT3_LINEAR)]);;

let NS_PF_MU_V_EQUIV = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm' cc ss (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' /\
     cc pow 2 + ss pow 2 = &1 /\ pastecart z y IN ns_pf_mu_Sd c g
     ==> ns_pf_mu_V c dPsi dv (ns_rot cc ss z) y = ns_rot3 cc ss (ns_pf_mu_V c dPsi dv z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (ns_rot cc ss (z:real^(3,1)finite_sum)) (y:real^2) IN ns_pf_mu_Sd c g` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_SD_ROT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                 `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] NS_PF_MU_INCR_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_mu_V] THEN
  MP_TAC(ISPECL [`ns69_h c`; `cc:real`; `ss:real`; `ns_pf_mu_azi (dPsi:real^(3,2)finite_sum->real^1)`;
                 `ns_pf_mu_Sd c g`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_GCURL_EQUIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_mu_azi] THEN
    MATCH_MP_TAC NS_PF_MU_AZI_EQUIV THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`dv:real^(3,2)finite_sum->real^1`; `cc:real`; `ss:real`; `z:real^(3,1)finite_sum`;
                 `y:real^2`] NS_PF_MU_AZI_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ns_pf_mu_azi] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ns_pf_mu_azi (dv:real^(3,2)finite_sum->real^1) (ns_rot cc ss z) y =
                ns_rot3 cc ss (ns_pf_mu_azi dv z y)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_mu_azi] THEN MATCH_MP_TAC NS_PF_MU_AZI_EQUIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP LINEAR_ADD (SPECL [`cc:real`; `ss:real`] NS_PF_TOOLS_ROT3_LINEAR)]);;

let NS_PF_MU_Q_INV = prove
 (`!(pm:real^(3,2)finite_sum->real^1) pm' cc ss (z:real^(3,1)finite_sum) (y:real^2).
     cc pow 2 + ss pow 2 = &1 ==> ns_pf_mu_Q pm pm' (ns_rot cc ss z) y = ns_pf_mu_Q pm pm' z y`,
  SIMP_TAC[ns_pf_mu_Q; NS_PF_CORE_MER_ROT]);;

let NS_PF_MU_A_EQUIV = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm' cc ss (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' /\
     cc pow 2 + ss pow 2 = &1 /\ pastecart z y IN ns_pf_mu_Sd c g
     ==> ns_pf_mu_A c g us Hs wpot Psi vth dPsi dv pm pm' (ns_rot cc ss z) y =
         ns_rot3 cc ss (ns_pf_mu_A c g us Hs wpot Psi vth dPsi dv pm pm' z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                 `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] NS_PF_MU_PIECES_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `M = ns_pf_mu_M c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1) vth` THEN
  ABBREV_TAC `V = ns_pf_mu_V c (dPsi:real^(3,2)finite_sum->real^1) dv` THEN
  ABBREV_TAC `Q = ns_pf_mu_Q (pm:real^(3,2)finite_sum->real^1) pm'` THEN
  SUBGOAL_THEN
   `!cc ss z y. cc pow 2 + ss pow 2 = &1 /\ pastecart z y IN ns_pf_mu_Sd c g
                ==> (M:real^(3,1)finite_sum->real^2->real^3) (ns_rot cc ss z) y = ns_rot3 cc ss (M z y) /\
                    (V:real^(3,1)finite_sum->real^2->real^3) (ns_rot cc ss z) y = ns_rot3 cc ss (V z y) /\
                    (Q:real^(3,1)finite_sum->real^2->real^1) (ns_rot cc ss z) y = Q z y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["M"; "V"; "Q"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_M_EQUIV THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `pm:real^(3,2)finite_sum->real^1`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_MU_V_EQUIV THEN
      MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`; `Hs:int->bool`;
                            `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                            `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                            `pm:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_MU_Q_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_mu_A] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns69_h c`; `\z y. (M:real^(3,1)finite_sum->real^2->real^3) z y + V z y`;
                 `Q:real^(3,1)finite_sum->real^2->real^1`; `ns_pf_mu_Sd c g`] NS_PF_TOOLS_GRES_EQUIV) THEN
  MP_TAC(ISPECL [`ns69_h c`; `M:real^(3,1)finite_sum->real^2->real^3`;
                 `\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^1`; `ns_pf_mu_Sd c g`] NS_PF_TOOLS_GRES_EQUIV) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> ASM_SIMP_TAC[th])] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MATCH_MP LINEAR_ADD (SPECL [`cc:real`; `ss:real`] NS_PF_TOOLS_ROT3_LINEAR)]];
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th])] THEN
  REWRITE_TAC[MATCH_MP LINEAR_SUB (SPECL [`cc:real`; `ss:real`] NS_PF_TOOLS_ROT3_LINEAR)]);;

(* ========================================================================= *)
(* Fragment f9: the pointwise identity of the new flat remainder on the     *)
(* local domain:  G' = G + (Y - mean Y), with G, G' the (R) remainders of   *)
(* the old and new state (new wave family f + f1) and Y the F1 remainder.  *)
(* First as pure orbit algebra (abstract fields), then for the state data. *)
(* ========================================================================= *)

let ns_pf_mu_Y = new_definition
 `ns_pf_mu_Y (c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot (dPsi:real^(3,2)finite_sum->real^1) dv f1 =
    \z:real^(3,1)finite_sum. \y:real^2.
      ns_pf_mu_cross (ns69_h c) (ns_pf_mu_W c g us Hs wpot) (ns_pf_mu_V c dPsi dv) z y -
      ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f1 z y`;;

let ns_pf_mu_G = new_definition
 `ns_pf_mu_G (c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm f =
    \z:real^(3,1)finite_sum. \y:real^2.
      ns_st_res c g us Hs wpot wpr Psi vth pm z y -
      ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm) z y -
      ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y`;;

let NS_PF_MU_COMB2 = prove
 (`!r r' ar ar' w w' y ay a x wf1 aE aA aX aW:real^3.
     r' = r + (a + x) /\ ar' = ar + aE /\ aE = aA + aX /\ aA = a /\ aX = ay + aW /\ aW = vec 0 /\
     w' = w + wf1 /\ y = x - wf1
     ==> r' - ar' - w' = (r - ar - w) + (y - ay)`,
  REPEAT GEN_TAC THEN VECTOR_ARITH_TAC);;

(* Off the axis: the orbit algebra with an equivariant A.                   *)
let NS_PF_MU_ALG_OFF = prove
 (`!(R:real^(3,1)finite_sum->real^2->real^3) R' A X Y WF1 Wf Wf' z y0.
     (!t. R' (ns_rot (cos(drop t)) (sin(drop t)) z) y0 =
          R (ns_rot (cos(drop t)) (sin(drop t)) z) y0 +
          (A (ns_rot (cos(drop t)) (sin(drop t)) z) y0 + X (ns_rot (cos(drop t)) (sin(drop t)) z) y0)) /\
     R' z y0 = R z y0 + (A z y0 + X z y0) /\
     ns_pf_mu_orbint R z y0 /\ ns_pf_mu_orbint R' z y0 /\ ns_pf_mu_orbint X z y0 /\
     ns_pf_mu_orbint Y z y0 /\
     (!cc ss. cc pow 2 + ss pow 2 = &1 ==> A (ns_rot cc ss z) y0 = ns_rot3 cc ss (A z y0)) /\
     (!z y. Y z y = X z y - WF1 z y) /\
     ns_amean WF1 z y0 = vec 0 /\
     Wf' z y0 = Wf z y0 + WF1 z y0
     ==> R' z y0 - ns_amean R' z y0 - Wf' z y0 =
         (R z y0 - ns_amean R z y0 - Wf z y0) + (Y z y0 - ns_amean Y z y0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_mu_orbint (\z y. (A:real^(3,1)finite_sum->real^2->real^3) z y + X z y) z y0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\z y. (A:real^(3,1)finite_sum->real^2->real^3) z y + X z y`;
                   `\z y. (R':real^(3,1)finite_sum->real^2->real^3) z y - R z y`;
                   `z:real^(3,1)finite_sum`; `y0:real^2`] NS_PF_MU_ORBIT_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN MATCH_MP_TAC NS_PF_MU_ORBINT_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_mu_orbint (A:real^(3,1)finite_sum->real^2->real^3) z y0` ASSUME_TAC THENL
   [SUBGOAL_THEN `(A:real^(3,1)finite_sum->real^2->real^3) =
                  (\z y. (\z y. A z y + X z y) z y - X z y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN REWRITE_TAC[] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_MU_ORBINT_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_mu_orbint (WF1:real^(3,1)finite_sum->real^2->real^3) z y0` ASSUME_TAC THENL
   [SUBGOAL_THEN `(WF1:real^(3,1)finite_sum->real^2->real^3) = (\z y. X z y - Y z y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_MU_ORBINT_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_amean (R':real^(3,1)finite_sum->real^2->real^3) z y0 =
                ns_amean R z y0 + ns_amean (\z y. A z y + X z y) z y0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R':real^(3,1)finite_sum->real^2->real^3`;
                   `\z y. (R:real^(3,1)finite_sum->real^2->real^3) z y + (A z y + X z y)`;
                   `z:real^(3,1)finite_sum`; `y0:real^2`] NS_PF_MU_ORBIT_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`R:real^(3,1)finite_sum->real^2->real^3`;
                   `\z y. (A:real^(3,1)finite_sum->real^2->real^3) z y + X z y`;
                   `z:real^(3,1)finite_sum`; `y0:real^2`] NS_PF_MU_AMEAN_ADD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_amean (\z y. (A:real^(3,1)finite_sum->real^2->real^3) z y + X z y) z y0 =
                ns_amean A z y0 + ns_amean X z y0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_AMEAN_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_amean (A:real^(3,1)finite_sum->real^2->real^3) z y0 = A z y0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_AXI_MEAN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_amean (X:real^(3,1)finite_sum->real^2->real^3) z y0 =
                ns_amean Y z y0 + ns_amean WF1 z y0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`X:real^(3,1)finite_sum->real^2->real^3`;
                   `\z y. (Y:real^(3,1)finite_sum->real^2->real^3) z y + WF1 z y`;
                   `z:real^(3,1)finite_sum`; `y0:real^2`] NS_PF_MU_ORBIT_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN GEN_TAC THEN VECTOR_ARITH_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC NS_PF_MU_AMEAN_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_MU_COMB2 THEN
  MAP_EVERY EXISTS_TAC
   [`(A:real^(3,1)finite_sum->real^2->real^3) z y0`; `(X:real^(3,1)finite_sum->real^2->real^3) z y0`;
    `(WF1:real^(3,1)finite_sum->real^2->real^3) z y0`;
    `ns_amean (\z y. (A:real^(3,1)finite_sum->real^2->real^3) z y + X z y) z y0`;
    `ns_amean (A:real^(3,1)finite_sum->real^2->real^3) z y0`;
    `ns_amean (X:real^(3,1)finite_sum->real^2->real^3) z y0`;
    `ns_amean (WF1:real^(3,1)finite_sum->real^2->real^3) z y0`] THEN
  REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_MESON_TAC[]));;

(* Near the axis: nothing changes along the orbit.                          *)
let NS_PF_MU_ALG_NEAR = prove
 (`!(R:real^(3,1)finite_sum->real^2->real^3) R' Y WF1 Wf Wf' z y0.
     (!t. R' (ns_rot (cos(drop t)) (sin(drop t)) z) y0 = R (ns_rot (cos(drop t)) (sin(drop t)) z) y0) /\
     R' z y0 = R z y0 /\
     (!t. Y (ns_rot (cos(drop t)) (sin(drop t)) z) y0 = vec 0) /\ Y z y0 = vec 0 /\
     Wf' z y0 = Wf z y0 + WF1 z y0 /\ WF1 z y0 = vec 0
     ==> R' z y0 - ns_amean R' z y0 - Wf' z y0 =
         (R z y0 - ns_amean R z y0 - Wf z y0) + (Y z y0 - ns_amean Y z y0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R':real^(3,1)finite_sum->real^2->real^3`; `R:real^(3,1)finite_sum->real^2->real^3`;
                 `z:real^(3,1)finite_sum`; `y0:real^2`] NS_PF_MU_ORBIT_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`Y:real^(3,1)finite_sum->real^2->real^3`;
                 `\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3`;
                 `z:real^(3,1)finite_sum`; `y0:real^2`] NS_PF_MU_ORBIT_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[NS_PF_MU_AMEAN_ZERO_FIELD] THEN VECTOR_ARITH_TAC);;

(* Smoothness of the cross terms on an open off-axis set.                   *)
let NS_PF_MU_X_SMOOTH = prove
 (`!h (W:real^(3,1)finite_sum->real^2->real^3) V (S:real^((3,1)finite_sum,2)finite_sum->bool).
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. W (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on S (\w. ns_pf_mu_cross h W V (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_mu_cross] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`S:real^((3,1)finite_sum,2)finite_sum->bool`;
                   `\w:real^((3,1)finite_sum,2)finite_sum. lift((W:real^(3,1)finite_sum->real^2->real^3)
                                                                (fstcart w) (sndcart w)$j)`;
                   `\w:real^((3,1)finite_sum,2)finite_sum. ns_gpartial h j (V:real^(3,1)finite_sum->real^2->real^3)
                                                             (fstcart w) (sndcart w)`]
           SMOOTH_MAP_ON_MUL_DROP_OPEN);
    MP_TAC(ISPECL [`S:real^((3,1)finite_sum,2)finite_sum->bool`;
                   `\w:real^((3,1)finite_sum,2)finite_sum. lift((V:real^(3,1)finite_sum->real^2->real^3)
                                                                (fstcart w) (sndcart w)$j)`;
                   `\w:real^((3,1)finite_sum,2)finite_sum. ns_gpartial h j (W:real^(3,1)finite_sum->real^2->real^3)
                                                             (fstcart w) (sndcart w)`]
           SMOOTH_MAP_ON_MUL_DROP_OPEN)] THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_TOOLS_SM_COMPONENT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_TOOLS_GP_SMOOTH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_TOOLS_SM_COMPONENT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_TOOLS_GP_SMOOTH THEN ASM_REWRITE_TAC[]]);;

let NS_PF_MU_XX_ROT = prove
 (`!h cc ss (z:real^(3,1)finite_sum).
     cc pow 2 + ss pow 2 = &1 ==> ns_XX h (ns_rot cc ss z) = ns_XX h z`,
  SIMP_TAC[ns_XX; NS_PF_CORE_RR2_ROT; NS_PF_TOOLS_QQ_ROT]);;

(* ========================================================================= *)
(* Fragment f10: the pointwise identity of the new (R) remainder for the    *)
(* state data on the local domain (near the axis and off the axis).         *)
(* ========================================================================= *)

let NS_PF_MU_IDENT_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm' (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f1 bw1
    (z:real^(3,1)finite_sum).
     ns69_setup c g us /\ 1 <= ns69g_n0 g /\ FINITE Hs /\
     (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) Psi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) vth /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm /\
     (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0 /\ pm' p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) (\p. Psi p + dPsi p) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) (\p. vth p + dv p) /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm' /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) bw1 (\lab. f1 lab m i)) /\
     z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\ ns_XX (ns69_h c) z < ns69_Xa c
     ==> ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm'
                                (\lab m i p. f lab m i p + f1 lab m i p)) z =
         ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr Psi vth pm f) z +
         (ns_phys (ns69_h c) (ns_pf_mu_Y c g us Hs wpot dPsi dv f1) z -
          ns_phys (ns69_h c) (ns_amean (ns_pf_mu_Y c g us Hs wpot dPsi dv f1)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN
   `!z':real^(3,1)finite_sum.
      z' IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\ ns_XX (ns69_h c) z' < ns69_Xa c
      ==> !y. ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' z' y =
              ns_st_res c g us Hs wpot wpr Psi vth pm z' y /\
              ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f1 z' y = vec 0 /\
              ns_pf_mu_Y c g us Hs wpot dPsi dv f1 z' y = vec 0`
  (LABEL_TAC "nr") THENL
   [X_GEN_TAC `z':real^(3,1)finite_sum` THEN STRIP_TAC THEN X_GEN_TAC `y:real^2` THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                   `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`;
                   `z':real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_NEAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
                    (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z' y = vec 0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_ZERO THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `bw1:real`] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `z' IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` THEN
      SIMP_TAC[ns_local_domain; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_pf_mu_Y; VECTOR_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ns_rot (cos(drop t)) (sin(drop t)) z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
        ns_XX (ns69_h c) (ns_rot (cos(drop t)) (sin(drop t)) z) < ns69_Xa c`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_TOOLS_LD_ROT; NS_PF_MU_XX_ROT; NS_PF_TOOLS_COS_SIN]; ALL_TAC] THEN
  REWRITE_TAC[ns_phys; ns_pf_mu_G] THEN
  MATCH_MP_TAC NS_PF_MU_ALG_NEAR THEN
  EXISTS_TAC `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
                (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN
    USE_THEN "nr" (MP_TAC o SPEC `ns_rot (cos(drop t)) (sin(drop t)) z`) THEN ASM_SIMP_TAC[];
    USE_THEN "nr" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `t:real^1` THEN
    USE_THEN "nr" (MP_TAC o SPEC `ns_rot (cos(drop t)) (sin(drop t)) z`) THEN ASM_SIMP_TAC[];
    USE_THEN "nr" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_MU_WAVE_FIELD_ADD THEN ASM_REWRITE_TAC[];
    USE_THEN "nr" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[]]);;

let NS_PF_MU_IDENT_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm' (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f1
    (z:real^(3,1)finite_sum).
     ns69_setup c g us /\ 1 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' /\
     smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
       (ns_phys (ns69_h c) (ns_pf_mu_Y c g us Hs wpot dPsi dv f1)) /\
     z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\ &0 < ns_rr2 z
     ==> ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm'
                                (\lab m i p. f lab m i p + f1 lab m i p)) z =
         ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr Psi vth pm f) z +
         (ns_phys (ns69_h c) (ns_pf_mu_Y c g us Hs wpot dPsi dv f1) z -
          ns_phys (ns69_h c) (ns_amean (ns_pf_mu_Y c g us Hs wpot dPsi dv f1)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `FINITE (Hs:int->bool) /\ ~(&0 IN Hs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_st_regular]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                 `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] NS_PF_MU_PIECES_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `pastecart z (ns_yph (ns69_h c) (ns_mer z)) IN ns_pf_mu_Sd c g` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_SD_LD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. pastecart (ns_rot (cos(drop t)) (sin(drop t)) z) (ns_yph (ns69_h c) (ns_mer z)) IN
                    ns_pf_mu_Sd c g` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_MU_SD_ROT THEN ASM_REWRITE_TAC[NS_PF_TOOLS_COS_SIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z' y'. pastecart z' y' IN ns_pf_mu_Sd c g
            ==> ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' z' y' =
                ns_st_res c g us Hs wpot wpr Psi vth pm z' y' +
                (ns_pf_mu_A c g us Hs wpot Psi vth dPsi dv pm pm' z' y' +
                 ns_pf_mu_cross (ns69_h c) (ns_pf_mu_W c g us Hs wpot) (ns_pf_mu_V c dPsi dv) z' y')`
  (LABEL_TAC "dec") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                   `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`;
                   `z':real^(3,1)finite_sum`; `y':real^2`] NS_PF_MU_DECOMP) THEN
    ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_STATE_RES_LIFT_SMOOTH) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p`;
                 `\p. (vth:real^(3,2)finite_sum->real^1) p + dv p`;
                 `pm':real^(3,2)finite_sum->real^1`] NS_PF_STATE_RES_LIFT_SMOOTH) THEN
  ASM_REWRITE_TAC[GSYM ns_pf_mu_Sd] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_pf_mu_Sd c g)
      (\w. ns_pf_mu_cross (ns69_h c) (ns_pf_mu_W c g us Hs wpot) (ns_pf_mu_V c dPsi dv) (fstcart w) (sndcart w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_X_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_phys; ns_pf_mu_G] THEN
  MATCH_MP_TAC NS_PF_MU_ALG_OFF THEN
  MAP_EVERY EXISTS_TAC
   [`ns_pf_mu_A c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1) vth dPsi dv pm pm'`;
    `ns_pf_mu_cross (ns69_h c) (ns_pf_mu_W c g us Hs wpot) (ns_pf_mu_V c (dPsi:real^(3,2)finite_sum->real^1) dv)`;
    `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
       (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN USE_THEN "dec" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "dec" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_MU_ORBINT_SD THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_MU_ORBINT_SD THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_MU_ORBINT_SD THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_MU_ORBINT_PHYS THEN
    EXISTS_TAC `ns_bQ (ns69g_n0 g) / &2` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_MU_A_EQUIV THEN
    EXISTS_TAC `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_pf_mu_Y];
    MATCH_MP_TAC NS_PF_CORE_AMEAN_WAVE_AT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_MU_WAVE_FIELD_ADD THEN ASM_REWRITE_TAC[]]);;

let NS_PF_MU_IDENT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) wpot wpr (Psi:real^(3,2)finite_sum->real^1) vth pm
    dPsi dv pm' (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f1 bw1
    (z:real^(3,1)finite_sum).
     ns69_setup c g us /\ 1 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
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
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) bw1 (\lab. f1 lab m i)) /\
     smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
       (ns_phys (ns69_h c) (ns_pf_mu_Y c g us Hs wpot dPsi dv f1)) /\
     z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm'
                                (\lab m i p. f lab m i p + f1 lab m i p)) z =
         ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr Psi vth pm f) z +
         (ns_phys (ns69_h c) (ns_pf_mu_Y c g us Hs wpot dPsi dv f1) z -
          ns_phys (ns69_h c) (ns_amean (ns_pf_mu_Y c g us Hs wpot dPsi dv f1)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `FINITE (Hs:int->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[ns_st_regular]; ALL_TAC] THEN
  ASM_CASES_TAC `ns_XX (ns69_h c) z < ns69_Xa c` THENL
   [MATCH_MP_TAC NS_PF_MU_IDENT_NEAR THEN EXISTS_TAC `bw1:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_MU_IDENT_OFF THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THENL
     [UNDISCH_TAC `~(ns_XX (ns69_h c) z < ns69_Xa c)` THEN ASM_SIMP_TAC[NS_PF_SB_XX_AXIS];
      MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Fragment f11: flat bounds on the local domain and                         *)
(* NS_PF_TOOLS_MEAN_UPDATE_R (with the integer-phase hypothesis): the new    *)
(* remainder is G + (Y - mean Y), flat by the old (R) bound, the F1 bound    *)
(* and NS_PF_TOOLS_AMEAN_FLAT.                                               *)
(* ========================================================================= *)

let ns_pf_mu_flat = new_definition
 `ns_pf_mu_flat h qb (F0:real^(3,1)finite_sum->real^3) <=>
    !l N. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?C. !z. z IN ns_local_domain h qb
                      ==> norm(iterated_partial l F0 z) <= C * ns_qq h z pow N`;;

let NS_PF_MU_IP_SUB = prove
 (`!l (s:real^M->bool) (f:real^M->real^N) g x.
     open s /\ smooth_map_on s f /\ smooth_map_on s g /\ x IN s
     ==> iterated_partial l (\y. f y - g y) x = iterated_partial l f x - iterated_partial l g x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. (f:real^M->real^N) y - g y) = (\y. f y + (--) (g y))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`; `\y. (--) ((g:real^M->real^N) y)`;
                 `x:real^M`] NS_FL_ITERATED_PARTIAL_ADD) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_NEG_OPEN] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `g:real^M->real^N`; `(--):real^N->real^N`;
                 `x:real^M`] NS_FL_ITERATED_PARTIAL_LINEAR) THEN
  ASM_REWRITE_TAC[LINEAR_NEGATION] THEN DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_MU_FLAT_COMB = prove
 (`!h qb (G':real^(3,1)finite_sum->real^3) G Y K.
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (ns_local_domain h qb) G /\ smooth_map_on (ns_local_domain h qb) Y /\
     smooth_map_on (ns_local_domain h qb) K /\
     ns_pf_mu_flat h qb G /\ ns_pf_mu_flat h qb Y /\ ns_pf_mu_flat h qb K /\
     (!z. z IN ns_local_domain h qb ==> G' z = G z + (Y z - K z))
     ==> ns_pf_mu_flat h qb G'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_flat] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (ns_local_domain h qb)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `N:num`] THEN DISCH_TAC THEN
  UNDISCH_TAC `!l N. ALL (\i. 1 <= i /\ i <= 4) l
                     ==> (?C. !z. z IN ns_local_domain h qb
                                  ==> norm (iterated_partial l (G:real^(3,1)finite_sum->real^3) z) <=
                                      C * ns_qq h z pow N)` THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `N:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  UNDISCH_TAC `!l N. ALL (\i. 1 <= i /\ i <= 4) l
                     ==> (?C. !z. z IN ns_local_domain h qb
                                  ==> norm (iterated_partial l (Y:real^(3,1)finite_sum->real^3) z) <=
                                      C * ns_qq h z pow N)` THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `N:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  UNDISCH_TAC `!l N. ALL (\i. 1 <= i /\ i <= 4) l
                     ==> (?C. !z. z IN ns_local_domain h qb
                                  ==> norm (iterated_partial l (K:real^(3,1)finite_sum->real^3) z) <=
                                      C * ns_qq h z pow N)` THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `N:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C3:real`) THEN
  EXISTS_TAC `C1 + C2 + C3` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (G':real^(3,1)finite_sum->real^3) z =
    iterated_partial l G z + (iterated_partial l Y z - iterated_partial l K z)` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `iterated_partial l (\z. (G:real^(3,1)finite_sum->real^3) z + (Y z - K z)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_FL_ITERATED_PARTIAL_LOCAL THEN EXISTS_TAC `ns_local_domain h qb` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qb`; `G:real^(3,1)finite_sum->real^3`;
                   `\z. (Y:real^(3,1)finite_sum->real^3) z - K z`; `z:real^(3,1)finite_sum`]
           NS_FL_ITERATED_PARTIAL_ADD) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_SUB_OPEN] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC NS_PF_MU_IP_SUB THEN
    EXISTS_TAC `ns_local_domain h qb` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(iterated_partial l (G:real^(3,1)finite_sum->real^3) z) +
              norm(iterated_partial l (Y:real^(3,1)finite_sum->real^3) z) +
              norm(iterated_partial l (K:real^(3,1)finite_sum->real^3) z)` THEN
  CONJ_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum`)) THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* The update lemma in the notation of this file.                            *)
let NS_PF_MU_MAIN = prove
 (`!(c:ns69ctx) (g:ns69geo) us bw bw1 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
    ns69_setup c g us /\
    (!lab. lab IN ns_labels c g ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
    (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
             ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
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
    (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) bw (\lab. f lab m i)) /\
    (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
    ns_pf_mu_flat (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
      (ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr Psi vth pm f)) /\
    (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) bw1 (\lab. f1 lab m i)) /\
    (!lab m i p. f1 lab (--m) i p = cnj(f1 lab m i p)) /\
    ns_pf_mu_flat (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
      (ns_phys (ns69_h c) (ns_pf_mu_Y c g us Hs wpot dPsi dv f1)) /\
    smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
      (ns_phys (ns69_h c) (ns_pf_mu_Y c g us Hs wpot dPsi dv f1))
    ==> ?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
          (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                 ==> ns_wcls_cut c g (ns_lenv c g us) (min bw bw1) (\lab. f' lab m i)) /\
          (!lab m i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
          ns_pf_mu_flat (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
            (ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' f'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g /\ &0 < ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup; ns_geo_base] THEN
    MESON_TAC[NS_PF_CYCLE_SLOT_R0; ARITH_RULE `4 <= n ==> 1 <= n`];
    ALL_TAC] THEN
  EXISTS_TAC `\lab m i p. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p +
                          f1 lab m i p` THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `min bw bw1`;
                   `\lab:num#(int#int#int)#bool. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                   `\lab:num#(int#int#int)#bool. (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`]
           NS_PF_CORE_WCUT_ADD_LENV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `bw:real`; EXISTS_TAC `bw1:real`] THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[CNJ_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_bQ (ns69g_n0 g) / &2`; `ns_pf_mu_Y c g us Hs wpot dPsi dv f1`]
         NS_PF_TOOLS_AMEAN_FLAT) THEN
  REWRITE_TAC[GSYM ns_pf_mu_flat] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
                  (ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr Psi vth pm f))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_mu_G] THEN MATCH_MP_TAC NS_PF_STATE_RES_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_MU_FLAT_COMB THEN
  MAP_EVERY EXISTS_TAC
   [`ns_phys (ns69_h c) (ns_pf_mu_G c g us Hs wpot wpr Psi vth pm f)`;
    `ns_phys (ns69_h c) (ns_pf_mu_Y c g us Hs wpot dPsi dv f1)`;
    `ns_phys (ns69_h c) (ns_amean (ns_pf_mu_Y c g us Hs wpot dPsi dv f1))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_MU_IDENT THEN
  EXISTS_TAC `bw1:real` THEN ASM_REWRITE_TAC[]);;

(* NS_PF_TOOLS_MEAN_UPDATE_R, the (R) update of a mean update.               *)
let NS_PF_TOOLS_MEAN_UPDATE_R = prove
 (`!(c:ns69ctx) (g:ns69geo) us bw bw1 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
    let h = ns69_h c and n0 = ns69g_n0 g and P = ns_lenv c g us in
    let W = ns_gcurl h (ns_wave_pot c g us Hs wpot) in
    let V = \z y. ns_gcurl h (\z y. drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                  drop(dv(pastecart (ns_mer z) y)) % ns_eth (fstcart z) in
    ns69_setup c g us /\
    (!lab. lab IN ns_labels c g ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
    (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab ==> &0 < P lab v /\ P lab v <= &1) /\
    ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
    ns_Mcls c n0 (ns_aexp h - &1 / &2) (&9 / &10) Psi /\
    ns_Mcls c n0 (ns_aexp h) (&9 / &10) vth /\
    ns_Mcls c n0 (&2 * ns_aexp h) (&9 / &10) pm /\
    ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' /\
    (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0 /\ pm' p = vec 0) /\
    ns_Mcls c n0 (ns_aexp h - &1 / &2) (&9 / &10) (\p. Psi p + dPsi p) /\
    ns_Mcls c n0 (ns_aexp h) (&9 / &10) (\p. vth p + dv p) /\
    ns_Mcls c n0 (&2 * ns_aexp h) (&9 / &10) pm' /\
    (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P bw (\lab. f lab m i)) /\
    (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
    (!l N. ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C. !z. z IN ns_local_domain h (ns_bQ n0 / &2)
                       ==> norm(iterated_partial l
                                  (ns_phys h (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z y -
                                                    ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm) z y -
                                                    ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f z y))
                                  z)
                           <= C * ns_qq h z pow N) /\
    (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P bw1 (\lab. f1 lab m i)) /\
    (!lab m i p. f1 lab (--m) i p = cnj(f1 lab m i p)) /\
    (!l N. ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C. !z. z IN ns_local_domain h (ns_bQ n0 / &2)
                       ==> norm(iterated_partial l
                                  (ns_phys h (\z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) +
                                                    vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y) -
                                                    ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f1 z y))
                                  z)
                           <= C * ns_qq h z pow N) /\
    smooth_map_on (ns_local_domain h (ns_bQ n0 / &2))
      (ns_phys h (\z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) +
                        vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y) -
                        ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f1 z y))
    ==> ?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
          (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P (min bw bw1) (\lab. f' lab m i)) /\
          (!lab m i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
          (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                 ==> ?C. !z. z IN ns_local_domain h (ns_bQ n0 / &2)
                             ==> norm(iterated_partial l
                                        (ns_phys h (\z y. ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p)
                                                                    (\p. vth p + dv p) pm' z y -
                                                          ns_amean (ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p)
                                                                                (\p. vth p + dv p) pm') z y -
                                                          ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f' z y))
                                        z)
                                 <= C * ns_qq h z pow N)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPEC_ALL NS_PF_MU_MAIN) THEN
  REWRITE_TAC[ns_pf_mu_flat; ns_pf_mu_G; ns_pf_mu_Y; ns_pf_mu_cross; ns_pf_mu_W; ns_pf_mu_V; ns_pf_mu_azi;
              VECTOR_ARITH `(a + b) - c:real^3 = a + (b - c)`]);;

