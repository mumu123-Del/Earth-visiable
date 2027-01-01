(* ========================================================================= *)
(* File ns_pf_mean_update.ml: the mean-update class calculus                 *)
(* NS_PF_MEAN_UPDATE_CLASSES: for mean increments (dPsi, dv, pm') of a       *)
(* regular state, the Proposition 8.1 differences of the tangential mean     *)
(* residuals (minus their fast-time terms), of g_r and of the defects (8.15) *)
(* have the classes of the increments.  Shared by Step 3 (ns_pf_step3) and   *)
(* Lemma 8.8 (ns_pf_rankupd).                                                *)
(*                                                                           *)
(* Fragment f0: linearization of the chart operators on an open set.        *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_radial_l82.ml";;
needs "src/ns_pf_rankupd_views.ml";;
needs "src/ns_pf_sb_basejets.ml";;
needs "src/ns_pf_wavecurl_f0.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_PF_MU_PD_ADD_LOC = prove
 (`!s (f:real^(3,2)finite_sum->real^N) d f' i p.
     open s /\ p IN s /\ smooth_map_on s f /\ smooth_map_on s d /\ (!q. q IN s ==> f' q = f q + d q)
     ==> partial_derivative i f' p = partial_derivative i f p + partial_derivative i d p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative i (f':real^(3,2)finite_sum->real^N) p =
                partial_derivative i (\q. f q + d q) p` SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_MU_COPS_ADD_LOC = prove
 (`!h n s (f:real^(3,2)finite_sum->real^N) d f' p.
     open s /\ p IN s /\ smooth_map_on s f /\ smooth_map_on s d /\ (!q. q IN s ==> f' q = f q + d q)
     ==> ns_cop_t h n f' p = ns_cop_t h n f p + ns_cop_t h n d p /\
         ns_cop_r h n f' p = ns_cop_r h n f p + ns_cop_r h n d p /\
         ns_cop_z h n f' p = ns_cop_z h n f p + ns_cop_z h n d p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f':real^(3,2)finite_sum->real^N) p =
                    partial_derivative i f p + partial_derivative i d p` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_MU_PD_ADD_LOC THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_cop_t; ns_cop_r; ns_cop_z; ns_tdir] THEN VECTOR_ARITH_TAC);;

(* The chart operators preserve smoothness off the axis.                    *)
let NS_PF_MU_COP_SMOOTH = prove
 (`!h n s (f:real^(3,2)finite_sum->real^N).
     open s /\ (!q. q IN s ==> &0 < (fstcart q)$1) /\ smooth_map_on s f
     ==> smooth_map_on s (ns_cop_t h n f) /\ smooth_map_on s (ns_cop_r h n f) /\
         smooth_map_on s (ns_cop_z h n f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. smooth_map_on s (partial_derivative i (f:real^(3,2)finite_sum->real^N))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!v. smooth_map_on s (ns_tdir v (f:real^(3,2)finite_sum->real^N))` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `ns_tdir v (f:real^(3,2)finite_sum->real^N) =
                  (\p. v$1 % partial_derivative 4 f p + v$2 % partial_derivative 5 f p)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_tdir]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ns_cop_t h n (f:real^(3,2)finite_sum->real^N) =
                  (\p. --(ns_beps h n) % partial_derivative 3 f p + ns_cfac h n % ns_tdir ns_vt f p)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_cop_t]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    SUBGOAL_THEN `ns_cop_r h n (f:real^(3,2)finite_sum->real^N) =
                  (\p. partial_derivative 1 f p +
                       drop(lift(ns_Mfac h n * ns_dr h * (fstcart p)$1 rpow (ns_dr h - &1))) %
                       ns_tdir ns_vr f p)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_cop_r; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[LIFT_CMUL] THEN
      REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[]) THEN
      MP_TAC(ISPECL [`s:real^(3,2)finite_sum->bool`; `\p:real^(3,2)finite_sum. lift((fstcart p)$1)`;
                     `ns_dr h - &1`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
      ASM_SIMP_TAC[LIFT_DROP; NS_PF_SB_SMOOTH_FST_COMP];
      REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `ns_cop_z h n (f:real^(3,2)finite_sum->real^N) =
                  (\p. ns_beps h n % partial_derivative 2 f p)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_cop_z]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX]]);;

(* Second-order chart operators, linearized.                                *)
let NS_PF_MU_COP2_ADD_LOC = prove
 (`!h n s (f:real^(3,2)finite_sum->real^N) d f' p.
     open s /\ p IN s /\ (!q. q IN s ==> &0 < (fstcart q)$1) /\
     smooth_map_on s f /\ smooth_map_on s d /\ (!q. q IN s ==> f' q = f q + d q)
     ==> ns_cop_r h n (ns_cop_r h n f') p = ns_cop_r h n (ns_cop_r h n f) p + ns_cop_r h n (ns_cop_r h n d) p /\
         ns_cop_z h n (ns_cop_z h n f') p = ns_cop_z h n (ns_cop_z h n f) p + ns_cop_z h n (ns_cop_z h n d) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; `f:real^(3,2)finite_sum->real^N`]
         NS_PF_MU_COP_SMOOTH) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; `d:real^(3,2)finite_sum->real^N`]
         NS_PF_MU_COP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`;
                   `ns_cop_r h n (f:real^(3,2)finite_sum->real^N)`; `ns_cop_r h n (d:real^(3,2)finite_sum->real^N)`;
                   `ns_cop_r h n (f':real^(3,2)finite_sum->real^N)`; `p:real^(3,2)finite_sum`]
           NS_PF_MU_COPS_ADD_LOC);
    MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`;
                   `ns_cop_z h n (f:real^(3,2)finite_sum->real^N)`; `ns_cop_z h n (d:real^(3,2)finite_sum->real^N)`;
                   `ns_cop_z h n (f':real^(3,2)finite_sum->real^N)`; `p:real^(3,2)finite_sum`]
           NS_PF_MU_COPS_ADD_LOC)] THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; `f:real^(3,2)finite_sum->real^N`;
                    `d:real^(3,2)finite_sum->real^N`; `f':real^(3,2)finite_sum->real^N`; `q:real^(3,2)finite_sum`]
            NS_PF_MU_COPS_ADD_LOC) THEN
     ASM_SIMP_TAC[];
     SIMP_TAC[]]));;

(* Smoothness of real^1 lifts of products and sums.                         *)
let NS_PF_MU_SM_MUL = prove
 (`!s (a:real^(3,2)finite_sum->real) b.
     open s /\ smooth_map_on s (\q. lift(a q)) /\ smooth_map_on s (\q. lift(b q))
     ==> smooth_map_on s (\q. lift(a q * b q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,2)finite_sum->bool`; `\q:real^(3,2)finite_sum. lift(a q)`;
                 `\q:real^(3,2)finite_sum. lift(b q)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_MU_SM_ADD = prove
 (`!s (a:real^(3,2)finite_sum->real) b.
     open s /\ smooth_map_on s (\q. lift(a q)) /\ smooth_map_on s (\q. lift(b q))
     ==> smooth_map_on s (\q. lift(a q + b q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,2)finite_sum->bool`; `\q:real^(3,2)finite_sum. lift(a q)`;
                 `\q:real^(3,2)finite_sum. lift(b q)`] SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_MU_SM_CMUL = prove
 (`!s k (a:real^(3,2)finite_sum->real).
     open s /\ smooth_map_on s (\q. lift(a q)) ==> smooth_map_on s (\q. lift(k * a q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[]);;

let NS_PF_MU_SM_DROP = prove
 (`!s (W:real^(3,2)finite_sum->real^1).
     smooth_map_on s W ==> smooth_map_on s (\q. lift(drop(W q)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_PF_MU_SM_POW2 = prove
 (`!s (a:real^(3,2)finite_sum->real).
     open s /\ smooth_map_on s (\q. lift(a q)) ==> smooth_map_on s (\q. lift(a q pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
  MATCH_MP_TAC NS_PF_MU_SM_MUL THEN ASM_REWRITE_TAC[]);;

(* Repeated decomposition of lifted polynomial expressions.                 *)
let NS_PF_MU_SM_TAC =
  REPEAT (FIRST_ASSUM ACCEPT_TAC ORELSE
          ((MATCH_MP_TAC NS_PF_MU_SM_CMUL ORELSE MATCH_MP_TAC NS_PF_MU_SM_ADD ORELSE
            MATCH_MP_TAC NS_PF_MU_SM_POW2 ORELSE MATCH_MP_TAC NS_PF_MU_SM_MUL ORELSE
            MATCH_MP_TAC NS_PF_MU_SM_DROP) THEN REPEAT CONJ_TAC)) THEN
  ASM_SIMP_TAC[ETA_AX; ARITH; SMOOTH_MAP_ON_CONST];;

print_string "NS_PF_MEAN_UPDATE_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: the three rows of Proposition 8.1 (as stated in              *)
(* NS_PF_STATE_PROP_8_1_LDOM and NS_PF_STATE_PROP_8_1_RADIAL) as functions   *)
(* of the mean correction mc, the covariance W, the base chart velocity B0,  *)
(* the chart stress Sg and the mean pressure view PV.                        *)
(* ========================================================================= *)

let ns_pf_mu_rowth = new_definition
 `ns_pf_mu_rowth h n (mc:real^(3,2)finite_sum->real^3) (W:num->num->real^(3,2)finite_sum->real^1)
                 (B0:real^(3,2)finite_sum->real^3) (Sg:real^(3,2)finite_sum->real^2) (p:real^(3,2)finite_sum) =
    drop(ns_cop_t h n (\q. lift(mc q$2)) p) +
    drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$2 + mc q$1 * B0 q$2 + mc q$1 * mc q$2 + drop(W 1 2 q))) p) +
    &2 / (fstcart p)$1 * (B0 p$1 * mc p$2 + mc p$1 * B0 p$2 + mc p$1 * mc p$2 + drop(W 1 2 p)) +
    drop(ns_cop_z h n (\q. lift(B0 q$3 * mc q$2 + B0 q$2 * mc q$3 + mc q$3 * mc q$2 + drop(W 3 2 q))) p) -
    ns_beps h n *
    (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$2))) p) +
     inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(mc q$2)) p) +
     drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$2))) p) - mc p$2 / (fstcart p)$1 pow 2) -
    (drop(ns_cop_r h n (\q. lift(Sg q$1)) p) + &2 / (fstcart p)$1 * Sg p$1)`;;

let ns_pf_mu_rowz = new_definition
 `ns_pf_mu_rowz h n (mc:real^(3,2)finite_sum->real^3) (W:num->num->real^(3,2)finite_sum->real^1)
                (B0:real^(3,2)finite_sum->real^3) (Sg:real^(3,2)finite_sum->real^2)
                (PV:real^(3,2)finite_sum->real^1) (p:real^(3,2)finite_sum) =
    drop(ns_cop_t h n (\q. lift(mc q$3)) p) +
    drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$3 + mc q$1 * B0 q$3 + mc q$1 * mc q$3 + drop(W 1 3 q))) p) +
    inv((fstcart p)$1) * (B0 p$1 * mc p$3 + mc p$1 * B0 p$3 + mc p$1 * mc p$3 + drop(W 1 3 p)) +
    drop(ns_cop_z h n (\q. lift(&2 * B0 q$3 * mc q$3 + mc q$3 pow 2 + drop(W 3 3 q) + drop(PV q))) p) -
    ns_beps h n *
    (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$3))) p) +
     inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(mc q$3)) p) +
     drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$3))) p)) -
    (drop(ns_cop_r h n (\q. lift(Sg q$2)) p) + inv((fstcart p)$1) * Sg p$2)`;;

let ns_pf_mu_rowr = new_definition
 `ns_pf_mu_rowr h n (mc:real^(3,2)finite_sum->real^3) (W:num->num->real^(3,2)finite_sum->real^1)
                (B0:real^(3,2)finite_sum->real^3) (p:real^(3,2)finite_sum) =
    --(drop(ns_cop_t h n (\q. lift(mc q$1)) p) +
       drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$1 + mc q$1 * B0 q$1 + mc q$1 * mc q$1 + drop(W 1 1 q))) p) +
       inv((fstcart p)$1) * ((B0 p$1 * mc p$1 + mc p$1 * B0 p$1 + mc p$1 * mc p$1 + drop(W 1 1 p)) -
                             (B0 p$2 * mc p$2 + mc p$2 * B0 p$2 + mc p$2 * mc p$2 + drop(W 2 2 p))) +
       drop(ns_cop_z h n (\q. lift(B0 q$3 * mc q$1 + B0 q$1 * mc q$3 + mc q$3 * mc q$1 + drop(W 3 1 q))) p) -
       ns_beps h n *
       (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$1))) p) +
        inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(mc q$1)) p) +
        drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$1))) p) - mc p$1 / (fstcart p)$1 pow 2))`;;

(* The rows of a regular state (Proposition 8.1 on ldom).                   *)
let NS_PF_MU_MRES_ROWS = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 =
         ns_pf_mu_rowth (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n) (ns_st_cov c g us Hs wpot Psi vth n)
                        (\q. ns_bchart c n (fstcart q)) (\q. ns_bstress c n (fstcart q)) p /\
         ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 =
         ns_pf_mu_rowz (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n) (ns_st_cov c g us Hs wpot Psi vth n)
                       (\q. ns_bchart c n (fstcart q)) (\q. ns_bstress c n (fstcart q))
                       (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm) p /\
         drop(ns_st_gr c g us Hs wpot wpr Psi vth n p) =
         ns_pf_mu_rowr (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n) (ns_st_cov c g us Hs wpot Psi vth n)
                       (\q. ns_bchart c n (fstcart q)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
         NS_PF_STATE_PROP_8_1_LDOM) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
         NS_PF_STATE_PROP_8_1_RADIAL) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[ns_pf_mu_rowth; ns_pf_mu_rowz; ns_pf_mu_rowr]);;

print_string "NS_PF_MEAN_UPDATE_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the row differences for mc' = mc + K, W' = W (on an open    *)
(* set off the axis where all coefficients are smooth).                      *)
(* ========================================================================= *)

let NS_PF_MU_ROWTH_ADD = prove
 (`!h n s (mc:real^(3,2)finite_sum->real^3) mc' (K:real^(3,2)finite_sum->real^3)
    (W:num->num->real^(3,2)finite_sum->real^1) W' (B0:real^(3,2)finite_sum->real^3)
    (Sg:real^(3,2)finite_sum->real^2) p.
     open s /\ p IN s /\ (!q. q IN s ==> &0 < (fstcart q)$1) /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (\q. lift(mc q$i)) /\ smooth_map_on s (\q. lift(K q$i)) /\
                              smooth_map_on s (\q. lift(B0 q$i))) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> smooth_map_on s (W i j)) /\
     (!q. q IN s ==> mc' q = mc q + K q) /\
     (!i j q. q IN s ==> W' i j q = W i j q)
     ==> ns_pf_mu_rowth h n mc' W' B0 Sg p - ns_pf_mu_rowth h n mc W B0 Sg p =
         drop(ns_cop_t h n (\q. lift(K q$2)) p) +
         drop(ns_cop_r h n (\q. lift(B0 q$1 * K q$2 + K q$1 * B0 q$2 + K q$1 * mc q$2 + mc q$1 * K q$2 +
                                     K q$1 * K q$2)) p) +
         &2 / (fstcart p)$1 *
         (B0 p$1 * K p$2 + K p$1 * B0 p$2 + K p$1 * mc p$2 + mc p$1 * K p$2 + K p$1 * K p$2) +
         drop(ns_cop_z h n (\q. lift(B0 q$3 * K q$2 + B0 q$2 * K q$3 + K q$3 * mc q$2 + mc q$3 * K q$2 +
                                     K q$3 * K q$2)) p) -
         ns_beps h n *
         (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(K q$2))) p) +
          inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(K q$2)) p) +
          drop(ns_cop_z h n (ns_cop_z h n (\q. lift(K q$2))) p) - K p$2 / (fstcart p)$1 pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on s (\q. lift((mc:real^(3,2)finite_sum->real^3) q$1)) /\
    smooth_map_on s (\q. lift((mc:real^(3,2)finite_sum->real^3) q$2)) /\
    smooth_map_on s (\q. lift((mc:real^(3,2)finite_sum->real^3) q$3)) /\
    smooth_map_on s (\q. lift((K:real^(3,2)finite_sum->real^3) q$1)) /\
    smooth_map_on s (\q. lift((K:real^(3,2)finite_sum->real^3) q$2)) /\
    smooth_map_on s (\q. lift((K:real^(3,2)finite_sum->real^3) q$3)) /\
    smooth_map_on s (\q. lift((B0:real^(3,2)finite_sum->real^3) q$1)) /\
    smooth_map_on s (\q. lift((B0:real^(3,2)finite_sum->real^3) q$2)) /\
    smooth_map_on s (\q. lift((B0:real^(3,2)finite_sum->real^3) q$3)) /\
    smooth_map_on s (\q. lift(drop((W:num->num->real^(3,2)finite_sum->real^1) 1 2 q))) /\
    smooth_map_on s (\q. lift(drop((W:num->num->real^(3,2)finite_sum->real^1) 3 2 q)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH; LIFT_DROP; ETA_AX]; ALL_TAC] THEN
  (* first-order pieces *)
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`;
                 `\q:real^(3,2)finite_sum. lift((mc:real^(3,2)finite_sum->real^3) q$2)`;
                 `\q:real^(3,2)finite_sum. lift((K:real^(3,2)finite_sum->real^3) q$2)`;
                 `\q:real^(3,2)finite_sum. lift((mc':real^(3,2)finite_sum->real^3) q$2)`;
                 `p:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VECTOR_ADD_COMPONENT; LIFT_ADD]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`;
                 `\q:real^(3,2)finite_sum. lift((mc:real^(3,2)finite_sum->real^3) q$2)`;
                 `\q:real^(3,2)finite_sum. lift((K:real^(3,2)finite_sum->real^3) q$2)`;
                 `\q:real^(3,2)finite_sum. lift((mc':real^(3,2)finite_sum->real^3) q$2)`;
                 `p:real^(3,2)finite_sum`] NS_PF_MU_COP2_ADD_LOC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VECTOR_ADD_COMPONENT; LIFT_ADD]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`;
                 `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                                               mc q$1 * B0 q$2 +
                                               mc q$1 * mc q$2 + drop((W:num->num->real^(3,2)finite_sum->real^1) 1 2 q))`;
                 `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (K:real^(3,2)finite_sum->real^3) q$2 +
                                               K q$1 * B0 q$2 + K q$1 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                                               mc q$1 * K q$2 + K q$1 * K q$2)`;
                 `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc':real^(3,2)finite_sum->real^3) q$2 +
                                               mc' q$1 * B0 q$2 + mc' q$1 * mc' q$2 +
                                               drop((W':num->num->real^(3,2)finite_sum->real^1) 1 2 q))`;
                 `p:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [NS_PF_MU_SM_TAC; NS_PF_MU_SM_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_ADD_COMPONENT; GSYM LIFT_ADD] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`;
                 `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                                               B0 q$2 * mc q$3 + mc q$3 * mc q$2 +
                                               drop((W:num->num->real^(3,2)finite_sum->real^1) 3 2 q))`;
                 `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (K:real^(3,2)finite_sum->real^3) q$2 +
                                               B0 q$2 * K q$3 + K q$3 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                                               mc q$3 * K q$2 + K q$3 * K q$2)`;
                 `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (mc':real^(3,2)finite_sum->real^3) q$2 +
                                               B0 q$2 * mc' q$3 + mc' q$3 * mc' q$2 +
                                               drop((W':num->num->real^(3,2)finite_sum->real^1) 3 2 q))`;
                 `p:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [NS_PF_MU_SM_TAC; NS_PF_MU_SM_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_ADD_COMPONENT; GSYM LIFT_ADD] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(mc':real^(3,2)finite_sum->real^3) p = mc p + K p /\
                (W':num->num->real^(3,2)finite_sum->real^1) 1 2 p = W 1 2 p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_mu_rowth; DROP_ADD; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;


(* The smoothness atoms of the three rows, from the component hypotheses.   *)
let NS_PF_MU_ATOMS_TAC =
  SUBGOAL_THEN
   `smooth_map_on s (\q. lift((mc:real^(3,2)finite_sum->real^3) q$1)) /\
    smooth_map_on s (\q. lift((mc:real^(3,2)finite_sum->real^3) q$2)) /\
    smooth_map_on s (\q. lift((mc:real^(3,2)finite_sum->real^3) q$3)) /\
    smooth_map_on s (\q. lift((K:real^(3,2)finite_sum->real^3) q$1)) /\
    smooth_map_on s (\q. lift((K:real^(3,2)finite_sum->real^3) q$2)) /\
    smooth_map_on s (\q. lift((K:real^(3,2)finite_sum->real^3) q$3)) /\
    smooth_map_on s (\q. lift((B0:real^(3,2)finite_sum->real^3) q$1)) /\
    smooth_map_on s (\q. lift((B0:real^(3,2)finite_sum->real^3) q$2)) /\
    smooth_map_on s (\q. lift((B0:real^(3,2)finite_sum->real^3) q$3)) /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> smooth_map_on s (\q. lift(drop((W:num->num->real^(3,2)finite_sum->real^1) i j q))))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH; LIFT_DROP; ETA_AX]; ALL_TAC];;

(* First- and second-order linearization of one mean-correction row.       *)
let NS_PF_MU_ROW_COPS_TAC k =
  let kt = mk_small_numeral k in
  let lam v = mk_abs(`q:real^(3,2)finite_sum`,
                     mk_comb(`lift`, mk_comb(mk_comb(`($):real^3->num->real`,
                                                     mk_comb(v, `q:real^(3,2)finite_sum`)), kt))) in
  let mcv = `mc:real^(3,2)finite_sum->real^3` and kv = `K:real^(3,2)finite_sum->real^3`
  and mcv' = `mc':real^(3,2)finite_sum->real^3` in
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; lam mcv; lam kv; lam mcv';
                 `p:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[VECTOR_ADD_COMPONENT; LIFT_ADD]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; lam mcv; lam kv; lam mcv';
                 `p:real^(3,2)finite_sum`] NS_PF_MU_COP2_ADD_LOC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[VECTOR_ADD_COMPONENT; LIFT_ADD]; STRIP_TAC];;

(* Linearization of one first-order term with explicit old and difference   *)
(* arguments (as lifted real expressions).                                   *)
let NS_PF_MU_ARG_TAC fold fdiff fnew =
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; fold; fdiff; fnew;
                 `p:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [NS_PF_MU_SM_TAC; NS_PF_MU_SM_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_ADD_COMPONENT; GSYM LIFT_ADD; DROP_ADD] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC];;

let NS_PF_MU_ROWZ_ADD = prove
 (`!h n s (mc:real^(3,2)finite_sum->real^3) mc' (K:real^(3,2)finite_sum->real^3)
    (W:num->num->real^(3,2)finite_sum->real^1) W' (B0:real^(3,2)finite_sum->real^3)
    (Sg:real^(3,2)finite_sum->real^2) (PV:real^(3,2)finite_sum->real^1) PV' DP p.
     open s /\ p IN s /\ (!q. q IN s ==> &0 < (fstcart q)$1) /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (\q. lift(mc q$i)) /\ smooth_map_on s (\q. lift(K q$i)) /\
                              smooth_map_on s (\q. lift(B0 q$i))) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> smooth_map_on s (W i j)) /\
     smooth_map_on s PV /\ smooth_map_on s DP /\
     (!q. q IN s ==> mc' q = mc q + K q) /\
     (!i j q. q IN s ==> W' i j q = W i j q) /\
     (!q. q IN s ==> PV' q = PV q + DP q)
     ==> ns_pf_mu_rowz h n mc' W' B0 Sg PV' p - ns_pf_mu_rowz h n mc W B0 Sg PV p =
         drop(ns_cop_t h n (\q. lift(K q$3)) p) +
         drop(ns_cop_r h n (\q. lift(B0 q$1 * K q$3 + K q$1 * B0 q$3 + K q$1 * mc q$3 + mc q$1 * K q$3 +
                                     K q$1 * K q$3)) p) +
         inv((fstcart p)$1) *
         (B0 p$1 * K p$3 + K p$1 * B0 p$3 + K p$1 * mc p$3 + mc p$1 * K p$3 + K p$1 * K p$3) +
         drop(ns_cop_z h n (\q. lift(&2 * B0 q$3 * K q$3 + &2 * mc q$3 * K q$3 + K q$3 pow 2 +
                                     drop(DP q))) p) -
         ns_beps h n *
         (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(K q$3))) p) +
          inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(K q$3)) p) +
          drop(ns_cop_z h n (ns_cop_z h n (\q. lift(K q$3))) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_PF_MU_ATOMS_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (\q. lift(drop((PV:real^(3,2)finite_sum->real^1) q))) /\
                smooth_map_on s (\q. lift(drop((DP:real^(3,2)finite_sum->real^1) q)))` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]; ALL_TAC] THEN
  NS_PF_MU_ROW_COPS_TAC 3 THEN
  NS_PF_MU_ARG_TAC
   `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$3 +
                                 mc q$1 * B0 q$3 + mc q$1 * mc q$3 +
                                 drop((W:num->num->real^(3,2)finite_sum->real^1) 1 3 q))`
   `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (K:real^(3,2)finite_sum->real^3) q$3 +
                                 K q$1 * B0 q$3 + K q$1 * (mc:real^(3,2)finite_sum->real^3) q$3 +
                                 mc q$1 * K q$3 + K q$1 * K q$3)`
   `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc':real^(3,2)finite_sum->real^3) q$3 +
                                 mc' q$1 * B0 q$3 + mc' q$1 * mc' q$3 +
                                 drop((W':num->num->real^(3,2)finite_sum->real^1) 1 3 q))` THEN
  NS_PF_MU_ARG_TAC
   `\q:real^(3,2)finite_sum. lift(&2 * (B0:real^(3,2)finite_sum->real^3) q$3 * (mc:real^(3,2)finite_sum->real^3) q$3 +
                                 mc q$3 pow 2 + drop((W:num->num->real^(3,2)finite_sum->real^1) 3 3 q) +
                                 drop((PV:real^(3,2)finite_sum->real^1) q))`
   `\q:real^(3,2)finite_sum. lift(&2 * (B0:real^(3,2)finite_sum->real^3) q$3 * (K:real^(3,2)finite_sum->real^3) q$3 +
                                 &2 * (mc:real^(3,2)finite_sum->real^3) q$3 * K q$3 + K q$3 pow 2 +
                                 drop((DP:real^(3,2)finite_sum->real^1) q))`
   `\q:real^(3,2)finite_sum. lift(&2 * (B0:real^(3,2)finite_sum->real^3) q$3 * (mc':real^(3,2)finite_sum->real^3) q$3 +
                                 mc' q$3 pow 2 + drop((W':num->num->real^(3,2)finite_sum->real^1) 3 3 q) +
                                 drop((PV':real^(3,2)finite_sum->real^1) q))` THEN
  SUBGOAL_THEN `(mc':real^(3,2)finite_sum->real^3) p = mc p + K p /\
                (W':num->num->real^(3,2)finite_sum->real^1) 1 3 p = W 1 3 p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_mu_rowz; DROP_ADD; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_MU_ROWR_ADD = prove
 (`!h n s (mc:real^(3,2)finite_sum->real^3) mc' (K:real^(3,2)finite_sum->real^3)
    (W:num->num->real^(3,2)finite_sum->real^1) W' (B0:real^(3,2)finite_sum->real^3) p.
     open s /\ p IN s /\ (!q. q IN s ==> &0 < (fstcart q)$1) /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (\q. lift(mc q$i)) /\ smooth_map_on s (\q. lift(K q$i)) /\
                              smooth_map_on s (\q. lift(B0 q$i))) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> smooth_map_on s (W i j)) /\
     (!q. q IN s ==> mc' q = mc q + K q) /\
     (!i j q. q IN s ==> W' i j q = W i j q)
     ==> ns_pf_mu_rowr h n mc' W' B0 p - ns_pf_mu_rowr h n mc W B0 p =
         --(drop(ns_cop_t h n (\q. lift(K q$1)) p) +
            drop(ns_cop_r h n (\q. lift(&2 * B0 q$1 * K q$1 + &2 * mc q$1 * K q$1 + K q$1 pow 2)) p) +
            inv((fstcart p)$1) *
            ((&2 * B0 p$1 * K p$1 + &2 * mc p$1 * K p$1 + K p$1 pow 2) -
             (&2 * B0 p$2 * K p$2 + &2 * mc p$2 * K p$2 + K p$2 pow 2)) +
            drop(ns_cop_z h n (\q. lift(B0 q$3 * K q$1 + B0 q$1 * K q$3 + K q$3 * mc q$1 + mc q$3 * K q$1 +
                                        K q$3 * K q$1)) p) -
            ns_beps h n *
            (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(K q$1))) p) +
             inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(K q$1)) p) +
             drop(ns_cop_z h n (ns_cop_z h n (\q. lift(K q$1))) p) - K p$1 / (fstcart p)$1 pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_PF_MU_ATOMS_TAC THEN
  NS_PF_MU_ROW_COPS_TAC 1 THEN
  NS_PF_MU_ARG_TAC
   `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$1 +
                                 mc q$1 * B0 q$1 + mc q$1 * mc q$1 +
                                 drop((W:num->num->real^(3,2)finite_sum->real^1) 1 1 q))`
   `\q:real^(3,2)finite_sum. lift(&2 * (B0:real^(3,2)finite_sum->real^3) q$1 * (K:real^(3,2)finite_sum->real^3) q$1 +
                                 &2 * (mc:real^(3,2)finite_sum->real^3) q$1 * K q$1 + K q$1 pow 2)`
   `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc':real^(3,2)finite_sum->real^3) q$1 +
                                 mc' q$1 * B0 q$1 + mc' q$1 * mc' q$1 +
                                 drop((W':num->num->real^(3,2)finite_sum->real^1) 1 1 q))` THEN
  NS_PF_MU_ARG_TAC
   `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (mc:real^(3,2)finite_sum->real^3) q$1 +
                                 B0 q$1 * mc q$3 + mc q$3 * mc q$1 +
                                 drop((W:num->num->real^(3,2)finite_sum->real^1) 3 1 q))`
   `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (K:real^(3,2)finite_sum->real^3) q$1 +
                                 B0 q$1 * K q$3 + K q$3 * (mc:real^(3,2)finite_sum->real^3) q$1 +
                                 mc q$3 * K q$1 + K q$3 * K q$1)`
   `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (mc':real^(3,2)finite_sum->real^3) q$1 +
                                 B0 q$1 * mc' q$3 + mc' q$3 * mc' q$1 +
                                 drop((W':num->num->real^(3,2)finite_sum->real^1) 3 1 q))` THEN
  SUBGOAL_THEN `(mc':real^(3,2)finite_sum->real^3) p = mc p + K p /\
                (W':num->num->real^(3,2)finite_sum->real^1) 1 1 p = W 1 1 p /\
                (W':num->num->real^(3,2)finite_sum->real^1) 2 2 p = W 2 2 p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_mu_rowr; DROP_ADD; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_MEAN_UPDATE_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the mean-class calculus in lifted scalar form, and the       *)
(* multipliers (weight-1 bounds on the shell, as in NS_PF_CLASSES_MCLS_MULT). *)
(* ========================================================================= *)

let ns_pf_mu_mult = new_definition
 `ns_pf_mu_mult (c:ns69ctx) n0 gamma (m:num->real^(3,2)finite_sum->real^1) <=>
    (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (m n) /\ ns_zper (m n)) /\
    ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
              (\n. ns_shelld c) (\n p. &1) gamma m`;;

let NS_PF_MU_MCLS_LMUL = prove
 (`!(c:ns69ctx) n0 a b (x:num->real^(3,2)finite_sum->real) y.
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q)) /\ ns_mcls c n0 b (\n q. lift(y n q))
     ==> ns_mcls c n0 (a + b) (\n q. lift(x n q * y n q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `b:real`;
                 `\n q. lift((x:num->real^(3,2)finite_sum->real) n q)`;
                 `\n q. lift((y:num->real^(3,2)finite_sum->real) n q)`] NS_PF_CLASSES_MCLS_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL]);;

let NS_PF_MU_MCLS_BMUL = prove
 (`!(c:ns69ctx) n0 a gm (m:num->real^(3,2)finite_sum->real) y.
     ns69_fixed c /\ 1 <= n0 /\ ns_pf_mu_mult c n0 gm (\n q. lift(m n q)) /\
     ns_mcls c n0 a (\n q. lift(y n q))
     ==> ns_mcls c n0 (a + gm) (\n q. lift(m n q * y n q))`,
  REWRITE_TAC[ns_pf_mu_mult] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `gm:real`;
                 `\n q. lift((m:num->real^(3,2)finite_sum->real) n q)`;
                 `\n q. lift((y:num->real^(3,2)finite_sum->real) n q)`] NS_PF_CLASSES_MCLS_MULT) THEN
  ASM_SIMP_TAC[LIFT_DROP; GSYM LIFT_CMUL]);;

let NS_PF_MU_MCLS_LADD = prove
 (`!(c:ns69ctx) n0 a (x:num->real^(3,2)finite_sum->real) y.
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q)) /\ ns_mcls c n0 a (\n q. lift(y n q))
     ==> ns_mcls c n0 a (\n q. lift(x n q + y n q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[]);;

let NS_PF_MU_MCLS_LSUB = prove
 (`!(c:ns69ctx) n0 a (x:num->real^(3,2)finite_sum->real) y.
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q)) /\ ns_mcls c n0 a (\n q. lift(y n q))
     ==> ns_mcls c n0 a (\n q. lift(x n q - y n q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_SUB THEN ASM_REWRITE_TAC[]);;

let NS_PF_MU_MCLS_LNEG = prove
 (`!(c:ns69ctx) n0 a (x:num->real^(3,2)finite_sum->real).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q))
     ==> ns_mcls c n0 a (\n q. lift(--(x n q)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_NEG] THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_NEG THEN ASM_REWRITE_TAC[]);;

let NS_PF_MU_MCLS_LCMUL = prove
 (`!(c:ns69ctx) n0 a k (x:num->real^(3,2)finite_sum->real).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q))
     ==> ns_mcls c n0 a (\n q. lift(k * x n q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `&0`; `\n:num. k:real`; `abs k`;
                 `\n q. lift((x:num->real^(3,2)finite_sum->real) n q)`] NS_PF_CLASSES_MCLS_CMUL) THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID; REAL_LE_REFL; REAL_ADD_RID]);;

let NS_PF_MU_MCLS_EPS = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a f
     ==> ns_mcls c n0 (a + &1) (\n p. ns_beps (ns69_h c) n % f n p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `&1`; `ns_beps (ns69_h c)`; `&1`;
                 `f:num->real^(3,2)finite_sum->real^N`] NS_PF_CLASSES_MCLS_CMUL) THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> abs x <= x`) THEN
  REWRITE_TAC[ns_beps] THEN MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]);;

let NS_PF_MU_MCLS_LEPS = prove
 (`!(c:ns69ctx) n0 a (x:num->real^(3,2)finite_sum->real).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q))
     ==> ns_mcls c n0 (a + &1) (\n q. lift(ns_beps (ns69_h c) n * x n q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC NS_PF_MU_MCLS_EPS THEN ASM_REWRITE_TAC[]);;

let NS_PF_MU_MCLS_LDROP = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^1).
     ns_mcls c n0 a f ==> ns_mcls c n0 a (\n q. lift(drop(f n q)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

(* The chart time operator keeps the class (fast part c N and slow part).   *)
let NS_PF_MU_MCLS_COPT = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 a f
     ==> ns_mcls c n0 a (\n. ns_cop_t (ns69_h c) n (f n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `f:num->real^(3,2)finite_sum->real^N`]
         NS_PF_CLASSES_MCLS_OPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\n. ns_cop_t (ns69_h c) n ((f:num->real^(3,2)finite_sum->real^N) n)) =
                (\n p. --(ns_beps (ns69_h c) n) % partial_derivative 3 (f n) p +
                       ns_cfac (ns69_h c) n % ns_tdir ns_vt (f n) p)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_cop_t]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `a + &1` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]);;

(* The real-valued chart operators applied to lifted families.              *)
let NS_PF_MU_MCLS_LCOPS = prove
 (`!(c:ns69ctx) n0 a (x:num->real^(3,2)finite_sum->real).
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q))
     ==> ns_mcls c n0 (a - ns_kap) (\n q. lift(drop(ns_cop_r (ns69_h c) n (\q. lift(x n q)) q))) /\
         ns_mcls c n0 (a + &1) (\n q. lift(drop(ns_cop_z (ns69_h c) n (\q. lift(x n q)) q))) /\
         ns_mcls c n0 a (\n q. lift(drop(ns_cop_t (ns69_h c) n (\q. lift(x n q)) q)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `\n q. lift((x:num->real^(3,2)finite_sum->real) n q)`]
           NS_PF_CLASSES_MCLS_OPS) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `\n q. lift((x:num->real^(3,2)finite_sum->real) n q)`]
           NS_PF_CLASSES_MCLS_OPS) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `\n q. lift((x:num->real^(3,2)finite_sum->real) n q)`]
           NS_PF_MU_MCLS_COPT) THEN ASM_SIMP_TAC[]]);;


let NS_PF_MU_MCLS_LCOPR = prove
 (`!(c:ns69ctx) n0 a (x:num->real^(3,2)finite_sum->real).
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q))
     ==> ns_mcls c n0 (a - ns_kap) (\n q. lift(drop(ns_cop_r (ns69_h c) n (\q. lift(x n q)) q)))`,
  SIMP_TAC[NS_PF_MU_MCLS_LCOPS]);;

let NS_PF_MU_MCLS_LCOPZ = prove
 (`!(c:ns69ctx) n0 a (x:num->real^(3,2)finite_sum->real).
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q))
     ==> ns_mcls c n0 (a + &1) (\n q. lift(drop(ns_cop_z (ns69_h c) n (\q. lift(x n q)) q)))`,
  SIMP_TAC[NS_PF_MU_MCLS_LCOPS]);;

let NS_PF_MU_MCLS_LCOPT = prove
 (`!(c:ns69ctx) n0 a (x:num->real^(3,2)finite_sum->real).
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 a (\n q. lift(x n q))
     ==> ns_mcls c n0 a (\n q. lift(drop(ns_cop_t (ns69_h c) n (\q. lift(x n q)) q)))`,
  SIMP_TAC[NS_PF_MU_MCLS_LCOPS]);;

print_string "NS_PF_MEAN_UPDATE_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the remainders of the three row differences (the fast-time  *)
(* terms cop_t K2, cop_t K3 split off) and their classes, as pure class      *)
(* calculus over abstract families mc (old mean correction), K (increment),  *)
(* B0 (base chart velocity) and DP (mean pressure change).                   *)
(* ========================================================================= *)

let ns_pf_mu_rth = new_definition
 `ns_pf_mu_rth h n (mc:real^(3,2)finite_sum->real^3) (K:real^(3,2)finite_sum->real^3)
               (B0:real^(3,2)finite_sum->real^3) (p:real^(3,2)finite_sum) =
    drop(ns_cop_r h n (\q. lift(B0 q$1 * K q$2 + K q$1 * B0 q$2 + K q$1 * mc q$2 + mc q$1 * K q$2 +
                                K q$1 * K q$2)) p) +
    &2 / (fstcart p)$1 *
    (B0 p$1 * K p$2 + K p$1 * B0 p$2 + K p$1 * mc p$2 + mc p$1 * K p$2 + K p$1 * K p$2) +
    drop(ns_cop_z h n (\q. lift(B0 q$3 * K q$2 + B0 q$2 * K q$3 + K q$3 * mc q$2 + mc q$3 * K q$2 +
                                K q$3 * K q$2)) p) -
    ns_beps h n *
    (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(K q$2))) p) +
     inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(K q$2)) p) +
     drop(ns_cop_z h n (ns_cop_z h n (\q. lift(K q$2))) p) - K p$2 / (fstcart p)$1 pow 2)`;;

let ns_pf_mu_rz = new_definition
 `ns_pf_mu_rz h n (mc:real^(3,2)finite_sum->real^3) (K:real^(3,2)finite_sum->real^3)
              (B0:real^(3,2)finite_sum->real^3) (DP:real^(3,2)finite_sum->real^1) (p:real^(3,2)finite_sum) =
    drop(ns_cop_r h n (\q. lift(B0 q$1 * K q$3 + K q$1 * B0 q$3 + K q$1 * mc q$3 + mc q$1 * K q$3 +
                                K q$1 * K q$3)) p) +
    inv((fstcart p)$1) *
    (B0 p$1 * K p$3 + K p$1 * B0 p$3 + K p$1 * mc p$3 + mc p$1 * K p$3 + K p$1 * K p$3) +
    drop(ns_cop_z h n (\q. lift(&2 * B0 q$3 * K q$3 + &2 * mc q$3 * K q$3 + K q$3 pow 2 +
                                drop(DP q))) p) -
    ns_beps h n *
    (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(K q$3))) p) +
     inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(K q$3)) p) +
     drop(ns_cop_z h n (ns_cop_z h n (\q. lift(K q$3))) p))`;;

let ns_pf_mu_rr = new_definition
 `ns_pf_mu_rr h n (mc:real^(3,2)finite_sum->real^3) (K:real^(3,2)finite_sum->real^3)
              (B0:real^(3,2)finite_sum->real^3) (p:real^(3,2)finite_sum) =
    --(drop(ns_cop_t h n (\q. lift(K q$1)) p) +
       drop(ns_cop_r h n (\q. lift(&2 * B0 q$1 * K q$1 + &2 * mc q$1 * K q$1 + K q$1 pow 2)) p) +
       inv((fstcart p)$1) *
       ((&2 * B0 p$1 * K p$1 + &2 * mc p$1 * K p$1 + K p$1 pow 2) -
        (&2 * B0 p$2 * K p$2 + &2 * mc p$2 * K p$2 + K p$2 pow 2)) +
       drop(ns_cop_z h n (\q. lift(B0 q$3 * K q$1 + B0 q$1 * K q$3 + K q$3 * mc q$1 + mc q$3 * K q$1 +
                                   K q$3 * K q$1)) p) -
       ns_beps h n *
       (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(K q$1))) p) +
        inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(K q$1)) p) +
        drop(ns_cop_z h n (ns_cop_z h n (\q. lift(K q$1))) p) - K p$1 / (fstcart p)$1 pow 2))`;;

let NS_PF_MU_ROWTH_REST = prove
 (`!h n s (mc:real^(3,2)finite_sum->real^3) mc' (K:real^(3,2)finite_sum->real^3)
    (W:num->num->real^(3,2)finite_sum->real^1) W' (B0:real^(3,2)finite_sum->real^3)
    (Sg:real^(3,2)finite_sum->real^2) p.
     open s /\ p IN s /\ (!q. q IN s ==> &0 < (fstcart q)$1) /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (\q. lift(mc q$i)) /\ smooth_map_on s (\q. lift(K q$i)) /\
                              smooth_map_on s (\q. lift(B0 q$i))) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> smooth_map_on s (W i j)) /\
     (!q. q IN s ==> mc' q = mc q + K q) /\
     (!i j q. q IN s ==> W' i j q = W i j q)
     ==> ns_pf_mu_rowth h n mc' W' B0 Sg p - ns_pf_mu_rowth h n mc W B0 Sg p =
         drop(ns_cop_t h n (\q. lift(K q$2)) p) + ns_pf_mu_rth h n mc K B0 p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_MU_ROWTH_ADD) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_pf_mu_rth] THEN REAL_ARITH_TAC);;

let NS_PF_MU_ROWZ_REST = prove
 (`!h n s (mc:real^(3,2)finite_sum->real^3) mc' (K:real^(3,2)finite_sum->real^3)
    (W:num->num->real^(3,2)finite_sum->real^1) W' (B0:real^(3,2)finite_sum->real^3)
    (Sg:real^(3,2)finite_sum->real^2) (PV:real^(3,2)finite_sum->real^1) PV' DP p.
     open s /\ p IN s /\ (!q. q IN s ==> &0 < (fstcart q)$1) /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (\q. lift(mc q$i)) /\ smooth_map_on s (\q. lift(K q$i)) /\
                              smooth_map_on s (\q. lift(B0 q$i))) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> smooth_map_on s (W i j)) /\
     smooth_map_on s PV /\ smooth_map_on s DP /\
     (!q. q IN s ==> mc' q = mc q + K q) /\
     (!i j q. q IN s ==> W' i j q = W i j q) /\
     (!q. q IN s ==> PV' q = PV q + DP q)
     ==> ns_pf_mu_rowz h n mc' W' B0 Sg PV' p - ns_pf_mu_rowz h n mc W B0 Sg PV p =
         drop(ns_cop_t h n (\q. lift(K q$3)) p) + ns_pf_mu_rz h n mc K B0 DP p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_MU_ROWZ_ADD) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_pf_mu_rz] THEN REAL_ARITH_TAC);;

let NS_PF_MU_ROWR_REST = prove
 (`!h n s (mc:real^(3,2)finite_sum->real^3) mc' (K:real^(3,2)finite_sum->real^3)
    (W:num->num->real^(3,2)finite_sum->real^1) W' (B0:real^(3,2)finite_sum->real^3) p.
     open s /\ p IN s /\ (!q. q IN s ==> &0 < (fstcart q)$1) /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (\q. lift(mc q$i)) /\ smooth_map_on s (\q. lift(K q$i)) /\
                              smooth_map_on s (\q. lift(B0 q$i))) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> smooth_map_on s (W i j)) /\
     (!q. q IN s ==> mc' q = mc q + K q) /\
     (!i j q. q IN s ==> W' i j q = W i j q)
     ==> ns_pf_mu_rowr h n mc' W' B0 p - ns_pf_mu_rowr h n mc W B0 p = ns_pf_mu_rr h n mc K B0 p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_MU_ROWR_ADD) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_pf_mu_rr]);;

print_string "NS_PF_MEAN_UPDATE_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: classes of the row remainders (pure class calculus).        *)
(* Natural classes: mc_1 in 19/10, mc_2, mc_3 in 9/10 (paper (9.9));         *)
(* K_1 in alpha + 1, K_2, K_3 in alpha; B0_1 a class-1 multiplier (b = O(eps)),*)
(* B0_2, B0_3 and 1/R class-0 multipliers.                                   *)
(* ========================================================================= *)

let ns_pf_mu_hyps = new_definition
 `ns_pf_mu_hyps (c:ns69ctx) n0 alpha (mc:num->real^(3,2)finite_sum->real^3)
                (K:num->real^(3,2)finite_sum->real^3) (B0:num->real^(3,2)finite_sum->real^3) <=>
    ns69_fixed c /\ 4 <= n0 /\ &9 / &10 <= alpha /\
    ns_mcls c n0 (&19 / &10) (\n q. lift(mc n q$1)) /\
    ns_mcls c n0 (&9 / &10) (\n q. lift(mc n q$2)) /\
    ns_mcls c n0 (&9 / &10) (\n q. lift(mc n q$3)) /\
    ns_mcls c n0 (alpha + &1) (\n q. lift(K n q$1)) /\
    ns_mcls c n0 alpha (\n q. lift(K n q$2)) /\
    ns_mcls c n0 alpha (\n q. lift(K n q$3)) /\
    ns_pf_mu_mult c n0 (&1) (\n q. lift(B0 n q$1)) /\
    ns_pf_mu_mult c n0 (&0) (\n q. lift(B0 n q$2)) /\
    ns_pf_mu_mult c n0 (&0) (\n q. lift(B0 n q$3)) /\
    ns_pf_mu_mult c n0 (&0) (\n q. lift(inv((fstcart q)$1)))`;;

(* Lower a class: the goal ns_mcls c n0 b f becomes ns_mcls c n0 t f.       *)
let NS_PF_MU_AL_TAC tm =
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC tm THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_ARITH_TAC; ALL_TAC; REWRITE_TAC[ns_kap] THEN ASM_REAL_ARITH_TAC];;

let NS_PF_MU_CLOSE_TAC =
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY ASM_ARITH_TAC;;

let NS_PF_MU_BM_TAC = MATCH_MP_TAC NS_PF_MU_MCLS_BMUL THEN NS_PF_MU_CLOSE_TAC;;
let NS_PF_MU_LM_TAC = MATCH_MP_TAC NS_PF_MU_MCLS_LMUL THEN NS_PF_MU_CLOSE_TAC;;

(* Swap the two factors of a lifted product inside a class goal.            *)
let NS_PF_MU_SWAP_TAC =
  GEN_REWRITE_TAC (RAND_CONV o ABS_CONV o ABS_CONV o RAND_CONV) [REAL_MUL_SYM];;

(* Sum of atoms already in the target class.                                *)
let NS_PF_MU_SUM_TAC =
  REPEAT((MATCH_MP_TAC NS_PF_MU_MCLS_LADD ORELSE MATCH_MP_TAC NS_PF_MU_MCLS_LSUB) THEN
         NS_PF_MU_CLOSE_TAC);;

let NS_PF_MU_RTH_CLASS = prove
 (`!(c:ns69ctx) n0 alpha (mc:num->real^(3,2)finite_sum->real^3) (K:num->real^(3,2)finite_sum->real^3)
    (B0:num->real^(3,2)finite_sum->real^3).
     ns_pf_mu_hyps c n0 alpha mc K B0
     ==> ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
           (\n p. lift(ns_pf_mu_rth (ns69_h c) n (mc n) (K n) (B0 n) p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_hyps] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (* the radial flux difference dR2, class alpha + 1 *)
  SUBGOAL_THEN `ns_mcls c n0 (alpha + &1)
                  (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                              (K:num->real^(3,2)finite_sum->real^3) n q$2 +
                              K n q$1 * B0 n q$2 + K n q$1 * (mc:num->real^(3,2)finite_sum->real^3) n q$2 +
                              mc n q$1 * K n q$2 + K n q$1 * K n q$2))` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_mcls c n0 (alpha + &1) (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (K:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (B0:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (mc:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((mc:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (K:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       K n q$2))` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_MU_BM_TAC;
        NS_PF_MU_SWAP_TAC THEN NS_PF_MU_AL_TAC `(alpha + &1) + &0` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `(alpha + &1) + &9 / &10` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `&19 / &10 + alpha` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `(alpha + &1) + alpha` THEN NS_PF_MU_LM_TAC];
      NS_PF_MU_SUM_TAC];
    ALL_TAC] THEN
  (* the axial flux difference dZ2, class alpha *)
  SUBGOAL_THEN `ns_mcls c n0 alpha
                  (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                              (K:num->real^(3,2)finite_sum->real^3) n q$2 +
                              B0 n q$2 * K n q$3 + K n q$3 * (mc:num->real^(3,2)finite_sum->real^3) n q$2 +
                              mc n q$3 * K n q$2 + K n q$3 * K n q$2))` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_mcls c n0 alpha (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 alpha (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$2 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 alpha (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (mc:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 alpha (\n q. lift((mc:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 alpha (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 K n q$2))` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_MU_AL_TAC `alpha + &0` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `alpha + &0` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `alpha + &9 / &10` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `&9 / &10 + alpha` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `alpha + alpha` THEN NS_PF_MU_LM_TAC];
      NS_PF_MU_SUM_TAC];
    ALL_TAC] THEN
  (* the viscous terms *)
  SUBGOAL_THEN `ns_mcls c n0 (alpha - &2 * ns_kap)
                  (\n q. lift(drop(ns_cop_r (ns69_h c) n
                                   (ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$2))) q) +
                              inv((fstcart q)$1) *
                              drop(ns_cop_r (ns69_h c) n (\q. lift(K n q$2)) q) +
                              drop(ns_cop_z (ns69_h c) n (ns_cop_z (ns69_h c) n (\q. lift(K n q$2))) q) -
                              K n q$2 / (fstcart q)$1 pow 2))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
                   `\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$2)`] NS_PF_CLASSES_MCLS_OPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha - ns_kap`;
                   `\n. ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$2))`]
           NS_PF_CLASSES_MCLS_OPS) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha + &1`;
                   `\n. ns_cop_z (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$2))`]
           NS_PF_CLASSES_MCLS_OPS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ns_mcls c n0 (alpha - &2 * ns_kap)
        (\n q. lift(drop(ns_cop_r (ns69_h c) n
                     (ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$2))) q))) /\
      ns_mcls c n0 (alpha - &2 * ns_kap)
        (\n q. lift(inv((fstcart q)$1) *
                    drop(ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$2)) q))) /\
      ns_mcls c n0 (alpha - &2 * ns_kap)
        (\n q. lift(drop(ns_cop_z (ns69_h c) n
                     (ns_cop_z (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$2))) q))) /\
      ns_mcls c n0 (alpha - &2 * ns_kap)
        (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$2 / (fstcart q)$1 pow 2))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_MU_AL_TAC `(alpha - ns_kap) - ns_kap` THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
        FIRST_ASSUM ACCEPT_TAC;
        NS_PF_MU_AL_TAC `(alpha - ns_kap) + &0` THEN NS_PF_MU_BM_TAC THEN
        REWRITE_TAC[LIFT_DROP; ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC;
        NS_PF_MU_AL_TAC `(alpha + &1) + &1` THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[real_div; REAL_POW_2; REAL_INV_MUL] THEN
        ONCE_REWRITE_TAC[REAL_ARITH `(k:real) * a * b = a * b * k`] THEN
        NS_PF_MU_AL_TAC `(alpha + &0) + &0` THEN NS_PF_MU_BM_TAC THEN NS_PF_MU_BM_TAC];
      NS_PF_MU_SUM_TAC];
    ALL_TAC] THEN
  (* assemble *)
  REWRITE_TAC[ns_pf_mu_rth] THEN
  SUBGOAL_THEN
   `ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
      (\n p. lift(drop(ns_cop_r (ns69_h c) n
                       (\q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                                 (K:num->real^(3,2)finite_sum->real^3) n q$2 +
                                 K n q$1 * B0 n q$2 + K n q$1 * (mc:num->real^(3,2)finite_sum->real^3) n q$2 +
                                 mc n q$1 * K n q$2 + K n q$1 * K n q$2)) p))) /\
    ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
      (\n p. lift(&2 / (fstcart p)$1 *
                  ((B0:num->real^(3,2)finite_sum->real^3) n p$1 * (K:num->real^(3,2)finite_sum->real^3) n p$2 +
                   K n p$1 * B0 n p$2 + K n p$1 * (mc:num->real^(3,2)finite_sum->real^3) n p$2 +
                   mc n p$1 * K n p$2 + K n p$1 * K n p$2))) /\
    ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
      (\n p. lift(drop(ns_cop_z (ns69_h c) n
                       (\q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                 (K:num->real^(3,2)finite_sum->real^3) n q$2 +
                                 B0 n q$2 * K n q$3 + K n q$3 * (mc:num->real^(3,2)finite_sum->real^3) n q$2 +
                                 mc n q$3 * K n q$2 + K n q$3 * K n q$2)) p))) /\
    ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
      (\n p. lift(ns_beps (ns69_h c) n *
                  (drop(ns_cop_r (ns69_h c) n
                        (ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$2))) p) +
                   inv((fstcart p)$1) * drop(ns_cop_r (ns69_h c) n (\q. lift(K n q$2)) p) +
                   drop(ns_cop_z (ns69_h c) n (ns_cop_z (ns69_h c) n (\q. lift(K n q$2))) p) -
                   K n p$2 / (fstcart p)$1 pow 2)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [NS_PF_MU_AL_TAC `(alpha + &1) - ns_kap` THEN
      MATCH_MP_TAC NS_PF_MU_MCLS_LCOPR THEN NS_PF_MU_CLOSE_TAC;
      REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
      NS_PF_MU_AL_TAC `(alpha + &1) + &0` THEN MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN
      NS_PF_MU_CLOSE_TAC THEN NS_PF_MU_BM_TAC THEN REWRITE_TAC[GSYM real_div] THEN
      FIRST_ASSUM ACCEPT_TAC;
      NS_PF_MU_AL_TAC `alpha + &1` THEN
      MATCH_MP_TAC NS_PF_MU_MCLS_LCOPZ THEN NS_PF_MU_CLOSE_TAC;
      NS_PF_MU_AL_TAC `(alpha - &2 * ns_kap) + &1` THEN MATCH_MP_TAC NS_PF_MU_MCLS_LEPS THEN
      NS_PF_MU_CLOSE_TAC];
    NS_PF_MU_SUM_TAC]);;


let NS_PF_MU_RZ_CLASS = prove
 (`!(c:ns69ctx) n0 alpha (mc:num->real^(3,2)finite_sum->real^3) (K:num->real^(3,2)finite_sum->real^3)
    (B0:num->real^(3,2)finite_sum->real^3) (DP:num->real^(3,2)finite_sum->real^1).
     ns_pf_mu_hyps c n0 alpha mc K B0 /\ ns_mcls c n0 alpha DP
     ==> ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
           (\n p. lift(ns_pf_mu_rz (ns69_h c) n (mc n) (K n) (B0 n) (DP n) p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_hyps] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_mcls c n0 (alpha + &1)
                  (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                              (K:num->real^(3,2)finite_sum->real^3) n q$3 +
                              K n q$1 * B0 n q$3 + K n q$1 * (mc:num->real^(3,2)finite_sum->real^3) n q$3 +
                              mc n q$1 * K n q$3 + K n q$1 * K n q$3))` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_mcls c n0 (alpha + &1) (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (K:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (B0:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (mc:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((mc:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (K:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       K n q$3))` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_MU_AL_TAC `alpha + &1` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_SWAP_TAC THEN NS_PF_MU_AL_TAC `(alpha + &1) + &0` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `(alpha + &1) + &9 / &10` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `&19 / &10 + alpha` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `(alpha + &1) + alpha` THEN NS_PF_MU_LM_TAC];
      NS_PF_MU_SUM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_mcls c n0 alpha
                  (\n q. lift(&2 * (B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                              (K:num->real^(3,2)finite_sum->real^3) n q$3 +
                              &2 * (mc:num->real^(3,2)finite_sum->real^3) n q$3 * K n q$3 + K n q$3 pow 2 +
                              drop((DP:num->real^(3,2)finite_sum->real^1) n q)))` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_mcls c n0 alpha (\n q. lift(&2 * (B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 alpha (\n q. lift(&2 * (mc:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 alpha (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3 pow 2)) /\
                  ns_mcls c n0 alpha (\n q. lift(drop((DP:num->real^(3,2)finite_sum->real^1) n q)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN NS_PF_MU_CLOSE_TAC THEN
        NS_PF_MU_AL_TAC `alpha + &0` THEN NS_PF_MU_BM_TAC;
        MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN NS_PF_MU_CLOSE_TAC THEN
        NS_PF_MU_AL_TAC `&9 / &10 + alpha` THEN NS_PF_MU_LM_TAC;
        REWRITE_TAC[REAL_POW_2] THEN NS_PF_MU_AL_TAC `alpha + alpha` THEN NS_PF_MU_LM_TAC;
        MATCH_MP_TAC NS_PF_MU_MCLS_LDROP THEN FIRST_ASSUM ACCEPT_TAC];
      NS_PF_MU_SUM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_mcls c n0 (alpha - &2 * ns_kap)
                  (\n q. lift(drop(ns_cop_r (ns69_h c) n
                                   (ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3))) q) +
                              inv((fstcart q)$1) *
                              drop(ns_cop_r (ns69_h c) n (\q. lift(K n q$3)) q) +
                              drop(ns_cop_z (ns69_h c) n (ns_cop_z (ns69_h c) n (\q. lift(K n q$3))) q)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
                   `\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3)`] NS_PF_CLASSES_MCLS_OPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha - ns_kap`;
                   `\n. ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3))`]
           NS_PF_CLASSES_MCLS_OPS) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha + &1`;
                   `\n. ns_cop_z (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3))`]
           NS_PF_CLASSES_MCLS_OPS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ns_mcls c n0 (alpha - &2 * ns_kap)
        (\n q. lift(drop(ns_cop_r (ns69_h c) n
                     (ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3))) q))) /\
      ns_mcls c n0 (alpha - &2 * ns_kap)
        (\n q. lift(inv((fstcart q)$1) *
                    drop(ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3)) q))) /\
      ns_mcls c n0 (alpha - &2 * ns_kap)
        (\n q. lift(drop(ns_cop_z (ns69_h c) n
                     (ns_cop_z (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3))) q)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_MU_AL_TAC `(alpha - ns_kap) - ns_kap` THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
        FIRST_ASSUM ACCEPT_TAC;
        NS_PF_MU_AL_TAC `(alpha - ns_kap) + &0` THEN NS_PF_MU_BM_TAC THEN
        REWRITE_TAC[LIFT_DROP; ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC;
        NS_PF_MU_AL_TAC `(alpha + &1) + &1` THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
        FIRST_ASSUM ACCEPT_TAC];
      NS_PF_MU_SUM_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_mu_rz] THEN
  SUBGOAL_THEN
   `ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
      (\n p. lift(drop(ns_cop_r (ns69_h c) n
                       (\q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                                 (K:num->real^(3,2)finite_sum->real^3) n q$3 +
                                 K n q$1 * B0 n q$3 + K n q$1 * (mc:num->real^(3,2)finite_sum->real^3) n q$3 +
                                 mc n q$1 * K n q$3 + K n q$1 * K n q$3)) p))) /\
    ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
      (\n p. lift(inv((fstcart p)$1) *
                  ((B0:num->real^(3,2)finite_sum->real^3) n p$1 * (K:num->real^(3,2)finite_sum->real^3) n p$3 +
                   K n p$1 * B0 n p$3 + K n p$1 * (mc:num->real^(3,2)finite_sum->real^3) n p$3 +
                   mc n p$1 * K n p$3 + K n p$1 * K n p$3))) /\
    ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
      (\n p. lift(drop(ns_cop_z (ns69_h c) n
                       (\q. lift(&2 * (B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                 (K:num->real^(3,2)finite_sum->real^3) n q$3 +
                                 &2 * (mc:num->real^(3,2)finite_sum->real^3) n q$3 * K n q$3 + K n q$3 pow 2 +
                                 drop((DP:num->real^(3,2)finite_sum->real^1) n q))) p))) /\
    ns_mcls c n0 (alpha + &1 - &2 * ns_kap)
      (\n p. lift(ns_beps (ns69_h c) n *
                  (drop(ns_cop_r (ns69_h c) n
                        (ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3))) p) +
                   inv((fstcart p)$1) * drop(ns_cop_r (ns69_h c) n (\q. lift(K n q$3)) p) +
                   drop(ns_cop_z (ns69_h c) n (ns_cop_z (ns69_h c) n (\q. lift(K n q$3))) p))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [NS_PF_MU_AL_TAC `(alpha + &1) - ns_kap` THEN
      MATCH_MP_TAC NS_PF_MU_MCLS_LCOPR THEN NS_PF_MU_CLOSE_TAC;
      NS_PF_MU_AL_TAC `(alpha + &1) + &0` THEN NS_PF_MU_BM_TAC;
      NS_PF_MU_AL_TAC `alpha + &1` THEN
      MATCH_MP_TAC NS_PF_MU_MCLS_LCOPZ THEN NS_PF_MU_CLOSE_TAC;
      NS_PF_MU_AL_TAC `(alpha - &2 * ns_kap) + &1` THEN MATCH_MP_TAC NS_PF_MU_MCLS_LEPS THEN
      NS_PF_MU_CLOSE_TAC];
    NS_PF_MU_SUM_TAC]);;


let NS_PF_MU_RR_CLASS = prove
 (`!(c:ns69ctx) n0 alpha (mc:num->real^(3,2)finite_sum->real^3) (K:num->real^(3,2)finite_sum->real^3)
    (B0:num->real^(3,2)finite_sum->real^3).
     ns_pf_mu_hyps c n0 alpha mc K B0
     ==> ns_mcls c n0 alpha (\n p. lift(ns_pf_mu_rr (ns69_h c) n (mc n) (K n) (B0 n) p)) /\
         ns_mcls c n0 (alpha + &9 / &10 - &2 * ns_kap)
           (\n p. lift(ns_pf_mu_rr (ns69_h c) n (mc n) (K n) (B0 n) p -
                       &2 * B0 n p$2 / (fstcart p)$1 * K n p$2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_hyps] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (* the radial flux difference dR1, class alpha + 2 *)
  SUBGOAL_THEN `ns_mcls c n0 (alpha + &2)
                  (\n q. lift(&2 * (B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                              (K:num->real^(3,2)finite_sum->real^3) n q$1 +
                              &2 * (mc:num->real^(3,2)finite_sum->real^3) n q$1 * K n q$1 + K n q$1 pow 2))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_mcls c n0 (alpha + &2) (\n q. lift(&2 * (B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (K:num->real^(3,2)finite_sum->real^3) n q$1)) /\
                  ns_mcls c n0 (alpha + &2) (\n q. lift(&2 * (mc:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (K:num->real^(3,2)finite_sum->real^3) n q$1)) /\
                  ns_mcls c n0 (alpha + &2) (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1 pow 2))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN NS_PF_MU_CLOSE_TAC THEN
        NS_PF_MU_AL_TAC `(alpha + &1) + &1` THEN NS_PF_MU_BM_TAC;
        MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN NS_PF_MU_CLOSE_TAC THEN
        NS_PF_MU_AL_TAC `&19 / &10 + (alpha + &1)` THEN NS_PF_MU_LM_TAC;
        REWRITE_TAC[REAL_POW_2] THEN NS_PF_MU_AL_TAC `(alpha + &1) + (alpha + &1)` THEN NS_PF_MU_LM_TAC];
      NS_PF_MU_SUM_TAC];
    ALL_TAC] THEN
  (* the azimuthal parts of the 1/R term *)
  SUBGOAL_THEN `ns_mcls c n0 alpha
                  (\n p. lift(inv((fstcart p)$1) * (&2 * (B0:num->real^(3,2)finite_sum->real^3) n p$2 *
                                                    (K:num->real^(3,2)finite_sum->real^3) n p$2))) /\
                ns_mcls c n0 (alpha + &9 / &10)
                  (\n p. lift(inv((fstcart p)$1) *
                              (&2 * (mc:num->real^(3,2)finite_sum->real^3) n p$2 *
                               (K:num->real^(3,2)finite_sum->real^3) n p$2 + K n p$2 pow 2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [NS_PF_MU_AL_TAC `(alpha + &0) + &0` THEN NS_PF_MU_BM_TAC THEN
      MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN NS_PF_MU_CLOSE_TAC THEN NS_PF_MU_BM_TAC;
      NS_PF_MU_AL_TAC `(alpha + &9 / &10) + &0` THEN NS_PF_MU_BM_TAC THEN
      MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN NS_PF_MU_CLOSE_TAC THENL
       [MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN NS_PF_MU_CLOSE_TAC THEN
        NS_PF_MU_AL_TAC `&9 / &10 + alpha` THEN NS_PF_MU_LM_TAC;
        REWRITE_TAC[REAL_POW_2] THEN NS_PF_MU_AL_TAC `alpha + alpha` THEN NS_PF_MU_LM_TAC]];
    ALL_TAC] THEN
  (* the axial flux difference dZ1, class alpha + 1 *)
  SUBGOAL_THEN `ns_mcls c n0 (alpha + &1)
                  (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                              (K:num->real^(3,2)finite_sum->real^3) n q$1 +
                              B0 n q$1 * K n q$3 + K n q$3 * (mc:num->real^(3,2)finite_sum->real^3) n q$1 +
                              mc n q$3 * K n q$1 + K n q$3 * K n q$1))` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_mcls c n0 (alpha + &1) (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                       (K:num->real^(3,2)finite_sum->real^3) n q$1)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                                                       (K:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                       (mc:num->real^(3,2)finite_sum->real^3) n q$1)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((mc:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                       (K:num->real^(3,2)finite_sum->real^3) n q$1)) /\
                  ns_mcls c n0 (alpha + &1) (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                       K n q$1))` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_MU_AL_TAC `(alpha + &1) + &0` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `alpha + &1` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `alpha + &19 / &10` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `&9 / &10 + (alpha + &1)` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `alpha + (alpha + &1)` THEN NS_PF_MU_LM_TAC];
      NS_PF_MU_SUM_TAC];
    ALL_TAC] THEN
  (* the viscous terms of K1 *)
  SUBGOAL_THEN `ns_mcls c n0 ((alpha + &1) - &2 * ns_kap)
                  (\n q. lift(drop(ns_cop_r (ns69_h c) n
                                   (ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1))) q) +
                              inv((fstcart q)$1) *
                              drop(ns_cop_r (ns69_h c) n (\q. lift(K n q$1)) q) +
                              drop(ns_cop_z (ns69_h c) n (ns_cop_z (ns69_h c) n (\q. lift(K n q$1))) q) -
                              K n q$1 / (fstcart q)$1 pow 2))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha + &1`;
                   `\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1)`] NS_PF_CLASSES_MCLS_OPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `(alpha + &1) - ns_kap`;
                   `\n. ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1))`]
           NS_PF_CLASSES_MCLS_OPS) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `(alpha + &1) + &1`;
                   `\n. ns_cop_z (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1))`]
           NS_PF_CLASSES_MCLS_OPS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ns_mcls c n0 ((alpha + &1) - &2 * ns_kap)
        (\n q. lift(drop(ns_cop_r (ns69_h c) n
                     (ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1))) q))) /\
      ns_mcls c n0 ((alpha + &1) - &2 * ns_kap)
        (\n q. lift(inv((fstcart q)$1) *
                    drop(ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1)) q))) /\
      ns_mcls c n0 ((alpha + &1) - &2 * ns_kap)
        (\n q. lift(drop(ns_cop_z (ns69_h c) n
                     (ns_cop_z (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1))) q))) /\
      ns_mcls c n0 ((alpha + &1) - &2 * ns_kap)
        (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1 / (fstcart q)$1 pow 2))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_MU_AL_TAC `((alpha + &1) - ns_kap) - ns_kap` THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
        FIRST_ASSUM ACCEPT_TAC;
        NS_PF_MU_AL_TAC `((alpha + &1) - ns_kap) + &0` THEN NS_PF_MU_BM_TAC THEN
        REWRITE_TAC[LIFT_DROP; ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC;
        NS_PF_MU_AL_TAC `((alpha + &1) + &1) + &1` THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[real_div; REAL_POW_2; REAL_INV_MUL] THEN
        ONCE_REWRITE_TAC[REAL_ARITH `(k:real) * a * b = a * b * k`] THEN
        NS_PF_MU_AL_TAC `((alpha + &1) + &0) + &0` THEN NS_PF_MU_BM_TAC THEN NS_PF_MU_BM_TAC];
      NS_PF_MU_SUM_TAC];
    ALL_TAC] THEN
  (* the seven pieces in their natural classes *)
  SUBGOAL_THEN
   `ns_mcls c n0 (alpha + &1)
      (\n p. lift(drop(ns_cop_t (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1)) p))) /\
    ns_mcls c n0 (alpha + &1)
      (\n p. lift(drop(ns_cop_r (ns69_h c) n
                       (\q. lift(&2 * (B0:num->real^(3,2)finite_sum->real^3) n q$1 *
                                 (K:num->real^(3,2)finite_sum->real^3) n q$1 +
                                 &2 * (mc:num->real^(3,2)finite_sum->real^3) n q$1 * K n q$1 + K n q$1 pow 2)) p))) /\
    ns_mcls c n0 (alpha + &1)
      (\n p. lift(inv((fstcart p)$1) *
                  (&2 * (B0:num->real^(3,2)finite_sum->real^3) n p$1 * (K:num->real^(3,2)finite_sum->real^3) n p$1 +
                   &2 * (mc:num->real^(3,2)finite_sum->real^3) n p$1 * K n p$1 + K n p$1 pow 2))) /\
    ns_mcls c n0 (alpha + &1)
      (\n p. lift(drop(ns_cop_z (ns69_h c) n
                       (\q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                 (K:num->real^(3,2)finite_sum->real^3) n q$1 +
                                 B0 n q$1 * K n q$3 + K n q$3 * (mc:num->real^(3,2)finite_sum->real^3) n q$1 +
                                 mc n q$3 * K n q$1 + K n q$3 * K n q$1)) p))) /\
    ns_mcls c n0 (alpha + &1)
      (\n p. lift(ns_beps (ns69_h c) n *
                  (drop(ns_cop_r (ns69_h c) n
                        (ns_cop_r (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1))) p) +
                   inv((fstcart p)$1) * drop(ns_cop_r (ns69_h c) n (\q. lift(K n q$1)) p) +
                   drop(ns_cop_z (ns69_h c) n (ns_cop_z (ns69_h c) n (\q. lift(K n q$1))) p) -
                   K n p$1 / (fstcart p)$1 pow 2)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LCOPT THEN NS_PF_MU_CLOSE_TAC;
      NS_PF_MU_AL_TAC `(alpha + &2) - ns_kap` THEN MATCH_MP_TAC NS_PF_MU_MCLS_LCOPR THEN NS_PF_MU_CLOSE_TAC;
      NS_PF_MU_AL_TAC `(alpha + &2) + &0` THEN NS_PF_MU_BM_TAC;
      NS_PF_MU_AL_TAC `(alpha + &1) + &1` THEN MATCH_MP_TAC NS_PF_MU_MCLS_LCOPZ THEN NS_PF_MU_CLOSE_TAC;
      NS_PF_MU_AL_TAC `((alpha + &1) - &2 * ns_kap) + &1` THEN MATCH_MP_TAC NS_PF_MU_MCLS_LEPS THEN
      NS_PF_MU_CLOSE_TAC];
    ALL_TAC] THEN
  (* rr is minus the sum of the pieces, with the 1/R term split *)
  SUBGOAL_THEN
   `!n p. ns_pf_mu_rr (ns69_h c) n ((mc:num->real^(3,2)finite_sum->real^3) n)
                      ((K:num->real^(3,2)finite_sum->real^3) n) ((B0:num->real^(3,2)finite_sum->real^3) n) p =
          --(drop(ns_cop_t (ns69_h c) n (\q. lift(K n q$1)) p) +
             drop(ns_cop_r (ns69_h c) n
                  (\q. lift(&2 * B0 n q$1 * K n q$1 + &2 * mc n q$1 * K n q$1 + K n q$1 pow 2)) p) +
             inv((fstcart p)$1) * (&2 * B0 n p$1 * K n p$1 + &2 * mc n p$1 * K n p$1 + K n p$1 pow 2) +
             drop(ns_cop_z (ns69_h c) n
                  (\q. lift(B0 n q$3 * K n q$1 + B0 n q$1 * K n q$3 + K n q$3 * mc n q$1 + mc n q$3 * K n q$1 +
                            K n q$3 * K n q$1)) p) -
             ns_beps (ns69_h c) n *
             (drop(ns_cop_r (ns69_h c) n (ns_cop_r (ns69_h c) n (\q. lift(K n q$1))) p) +
              inv((fstcart p)$1) * drop(ns_cop_r (ns69_h c) n (\q. lift(K n q$1)) p) +
              drop(ns_cop_z (ns69_h c) n (ns_cop_z (ns69_h c) n (\q. lift(K n q$1))) p) -
              K n p$1 / (fstcart p)$1 pow 2)) +
          inv((fstcart p)$1) * (&2 * B0 n p$2 * K n p$2) +
          inv((fstcart p)$1) * (&2 * mc n p$2 * K n p$2 + K n p$2 pow 2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ns_pf_mu_rr] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN NS_PF_MU_CLOSE_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LNEG THEN NS_PF_MU_CLOSE_TAC THEN
      REPEAT((MATCH_MP_TAC NS_PF_MU_MCLS_LADD ORELSE MATCH_MP_TAC NS_PF_MU_MCLS_LSUB) THEN
             REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY ASM_ARITH_TAC) THEN
      NS_PF_MU_AL_TAC `alpha + &1` THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN NS_PF_MU_CLOSE_TAC THEN
    NS_PF_MU_AL_TAC `alpha + &9 / &10` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n p. (--(drop(ns_cop_t (ns69_h c) n (\q. lift((K:num->real^(3,2)finite_sum->real^3) n q$1)) p) +
              drop(ns_cop_r (ns69_h c) n
                   (\q. lift(&2 * (B0:num->real^(3,2)finite_sum->real^3) n q$1 * K n q$1 +
                             &2 * (mc:num->real^(3,2)finite_sum->real^3) n q$1 * K n q$1 + K n q$1 pow 2)) p) +
              inv((fstcart p)$1) * (&2 * B0 n p$1 * K n p$1 + &2 * mc n p$1 * K n p$1 + K n p$1 pow 2) +
              drop(ns_cop_z (ns69_h c) n
                   (\q. lift(B0 n q$3 * K n q$1 + B0 n q$1 * K n q$3 + K n q$3 * mc n q$1 + mc n q$3 * K n q$1 +
                             K n q$3 * K n q$1)) p) -
              ns_beps (ns69_h c) n *
              (drop(ns_cop_r (ns69_h c) n (ns_cop_r (ns69_h c) n (\q. lift(K n q$1))) p) +
               inv((fstcart p)$1) * drop(ns_cop_r (ns69_h c) n (\q. lift(K n q$1)) p) +
               drop(ns_cop_z (ns69_h c) n (ns_cop_z (ns69_h c) n (\q. lift(K n q$1))) p) -
               K n p$1 / (fstcart p)$1 pow 2)) +
           inv((fstcart p)$1) * (&2 * B0 n p$2 * K n p$2) +
           inv((fstcart p)$1) * (&2 * mc n p$2 * K n p$2 + K n p$2 pow 2)) -
          &2 * B0 n p$2 / (fstcart p)$1 * K n p$2 =
          --(drop(ns_cop_t (ns69_h c) n (\q. lift(K n q$1)) p) +
             drop(ns_cop_r (ns69_h c) n
                  (\q. lift(&2 * B0 n q$1 * K n q$1 + &2 * mc n q$1 * K n q$1 + K n q$1 pow 2)) p) +
             inv((fstcart p)$1) * (&2 * B0 n p$1 * K n p$1 + &2 * mc n p$1 * K n p$1 + K n p$1 pow 2) +
             drop(ns_cop_z (ns69_h c) n
                  (\q. lift(B0 n q$3 * K n q$1 + B0 n q$1 * K n q$3 + K n q$3 * mc n q$1 + mc n q$3 * K n q$1 +
                            K n q$3 * K n q$1)) p) -
             ns_beps (ns69_h c) n *
             (drop(ns_cop_r (ns69_h c) n (ns_cop_r (ns69_h c) n (\q. lift(K n q$1))) p) +
              inv((fstcart p)$1) * drop(ns_cop_r (ns69_h c) n (\q. lift(K n q$1)) p) +
              drop(ns_cop_z (ns69_h c) n (ns_cop_z (ns69_h c) n (\q. lift(K n q$1))) p) -
              K n p$1 / (fstcart p)$1 pow 2)) +
          inv((fstcart p)$1) * (&2 * mc n p$2 * K n p$2 + K n p$2 pow 2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN NS_PF_MU_CLOSE_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_MCLS_LNEG THEN NS_PF_MU_CLOSE_TAC THEN
    REPEAT((MATCH_MP_TAC NS_PF_MU_MCLS_LADD ORELSE MATCH_MP_TAC NS_PF_MU_MCLS_LSUB) THEN
           REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY ASM_ARITH_TAC) THEN
    NS_PF_MU_AL_TAC `alpha + &1` THEN FIRST_ASSUM ACCEPT_TAC;
    NS_PF_MU_AL_TAC `alpha + &9 / &10` THEN FIRST_ASSUM ACCEPT_TAC]);;

print_string "NS_PF_MEAN_UPDATE_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the moment class S_alpha for vector-valued families         *)
(* (component assembly) and linear images of iterated partials.             *)
(* ========================================================================= *)

let NS_PF_MU_PD_LINEAR_COMP = prove
 (`!i (L:real^N->real^P) (f:real^M->real^N) x.
     linear L /\ f differentiable (at x)
     ==> partial_derivative i (\y. L(f y)) x = L(partial_derivative i f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. (L:real^N->real^P)((f:real^M->real^N) y)) = L o f` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `f:real^M->real^N`; `L:real^N->real^P`; `x:real^M`] PARTIAL_DERIVATIVE_CHAIN) THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`L:real^N->real^P`; `L:real^N->real^P`; `(f:real^M->real^N) x`] FRECHET_DERIVATIVE_AT) THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

let NS_PF_MU_IP_LINEAR_COMP = prove
 (`!l s (L:real^N->real^P) (f:real^M->real^N).
     open s /\ smooth_map_on s f /\ linear L
     ==> !x. x IN s ==> iterated_partial l (\y. L(f y)) x = L(iterated_partial l f x)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[iterated_partial]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  REWRITE_TAC[iterated_partial] THEN
  SUBGOAL_THEN `partial_derivative h (iterated_partial t (\y. (L:real^N->real^P)((f:real^M->real^N) y))) x =
                partial_derivative h (\y. L(iterated_partial t f y)) x` SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `L:real^N->real^P`;
                                                        `f:real^M->real^N`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_MU_PD_LINEAR_COMP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]);;

(* A scalar moment family times a basis vector stays in the moment class.   *)
let NS_PF_MU_SCLS_BASIS = prove
 (`!h n0 alpha (g:num->real^2->real) k.
     &0 < h /\ h < &1 / &2 /\ 1 <= k /\ k <= dimindex(:N) /\
     ns_scls h n0 alpha (\n y. lift(g n y))
     ==> ns_scls h n0 alpha (\n y. g n y % (basis k:real^N))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls; ns_wbound] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ztdom h)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_OPEN_ZTDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `linear (\x:real^1. drop x % (basis k:real^N))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n:num. (\y. (g:num->real^2->real) n y % (basis k:real^N)) =
                        (\y. drop(lift(g n y)) % (basis k:real^N))`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `y:real^2`] THEN
  ASM_CASES_TAC `n0:num <= m` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  SUBGOAL_THEN `iterated_partial l (\y. drop(lift((g:num->real^2->real) m y)) % (basis k:real^N)) y =
                drop(iterated_partial l (\y. lift(g m y)) y) % basis k` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `ns_ztdom h`; `\x:real^1. drop x % (basis k:real^N)`;
                   `\y. lift((g:num->real^2->real) m y)`] NS_PF_MU_IP_LINEAR_COMP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NORM_MUL; NORM_BASIS; REAL_MUL_RID; GSYM NORM_1] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `y:real^2`]) THEN ASM_REWRITE_TAC[REAL_MUL_RID]);;

let NS_PF_MU_SCLS_VEC3 = prove
 (`!h n0 alpha (g1:num->real^2->real) g2 g3.
     &0 < h /\ h < &1 / &2 /\ 1 <= n0 /\
     ns_scls h n0 alpha (\n y. lift(g1 n y)) /\ ns_scls h n0 alpha (\n y. lift(g2 n y)) /\
     ns_scls h n0 alpha (\n y. lift(g3 n y))
     ==> ns_scls h n0 alpha (\n y. vector[g1 n y; g2 n y; g3 n y]:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\n y. vector[(g1:num->real^2->real) n y; g2 n y; g3 n y]:real^3) =
                (\n y. g1 n y % basis 1 + g2 n y % basis 2 + g3 n y % basis 3)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC NS_PF_CORE_SCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_PF_MU_SCLS_BASIS THEN ASM_REWRITE_TAC[DIMINDEX_3] THEN ARITH_TAC);;

let NS_PF_MU_SCLS_LCMUL = prove
 (`!h n0 alpha k (g:num->real^2->real).
     &0 < h /\ h < &1 / &2 /\ ns_scls h n0 alpha (\n y. lift(g n y))
     ==> ns_scls h n0 alpha (\n y. lift(k * g n y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls; ns_wbound] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ztdom h)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_OPEN_ZTDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LIFT_CMUL] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
  MAP_EVERY EXISTS_TAC [`abs k * C`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN
  ASM_CASES_TAC `n0:num <= n` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `ns_ztdom h`; `k:real`; `\y. lift((g:num->real^2->real) n y)`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[NORM_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:real^2`]) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC]);;

let NS_PF_MU_SCLS_LSUB = prove
 (`!h n0 alpha (g:num->real^2->real) g'.
     &0 < h /\ h < &1 / &2 /\ 1 <= n0 /\
     ns_scls h n0 alpha (\n y. lift(g n y)) /\ ns_scls h n0 alpha (\n y. lift(g' n y))
     ==> ns_scls h n0 alpha (\n y. lift(g n y - g' n y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\n y. lift((g:num->real^2->real) n y - g' n y)) =
                (\n y. lift(g n y) + lift(--(&1) * g' n y))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_ADD] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CORE_SCLS_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_MU_SCLS_LCMUL THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_MEAN_UPDATE_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the base multipliers.  The rows of the base chart velocity   *)
(* b = bchart_1 (class 1: b = O(eps), (5.42)), V = bchart_2, G = bchart_3   *)
(* and 1/R (class 0) are multipliers in the sense of NS_PF_CLASSES_MCLS_MULT, *)
(* from the all-band jets of ns_pf_sb_basejets.ml on a phase region          *)
(* containing the shell.                                                     *)
(* ========================================================================= *)

let NS_PF_BM_FSTCART_BASIS = prove
 (`!i. (1 <= i /\ i <= 3 ==> fstcart(basis i:real^(3,2)finite_sum) = basis i) /\
       (4 <= i /\ i <= 5 ==> fstcart(basis i:real^(3,2)finite_sum) = vec 0)`,
  GEN_TAC THEN CONJ_TAC THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; fstcart; LAMBDA_BETA; ARITH; VEC_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC);;

(* Iterated partials of a field of the meridional point only.               *)
let NS_PF_BM_ITER_FST = prove
 (`!l (G:real^3->real^N) U.
     open U /\ smooth_map_on U G /\ ALL (\i. 1 <= i /\ i <= 5) l
     ==> !p:real^(3,2)finite_sum. fstcart p IN U
             ==> iterated_partial l (\p. G(fstcart p)) p =
                 (if ALL (\i. i <= 3) l then iterated_partial l G (fstcart p) else vec 0)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[iterated_partial; ALL; ETA_AX]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[iterated_partial] THEN
  SUBGOAL_THEN `open {q:real^(3,2)finite_sum | fstcart q IN U}` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANFIX_OPEN_FST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative h (iterated_partial t (\p:real^(3,2)finite_sum. (G:real^3->real^N)(fstcart p))) p =
    partial_derivative h (\p. if ALL (\i. i <= 3) t then iterated_partial t G (fstcart p) else vec 0) p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN U}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`G:real^3->real^N`; `U:real^3->bool`]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ALL (\i. i <= 3) (t:num list)` THEN
  ASM_REWRITE_TAC[PARTIAL_DERIVATIVE_CONST] THEN
  SUBGOAL_THEN `iterated_partial t (G:real^3->real^N) differentiable (at (fstcart (p:real^(3,2)finite_sum)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `U:real^3->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT2(SPEC `h:num` (MATCH_MP NS_PF_WC_PD_FSTCART th))]) THEN
  ASM_CASES_TAC `h <= 3` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[NS_PF_BM_FSTCART_BASIS; GSYM partial_derivative; iterated_partial];
    SUBGOAL_THEN `fstcart(basis h:real^(3,2)finite_sum) = vec 0` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2(SPEC `h:num` NS_PF_BM_FSTCART_BASIS)) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_0 (MATCH_MP LINEAR_FRECHET_DERIVATIVE th)])]);;

(* The shell lies in a phase region (meridional coordinates bounded, q* in  *)
(* (1/8, 8), R bounded away from 0).                                         *)
let NS_PF_BM_CSHELL_WREG = prove
 (`!(c:ns69ctx) p.
     ns69_fixed c /\ p IN ns_cshell c
     ==> fstcart p IN ns_pf_phase_wreg (ns69_h c) (min (&1) (ns69_Xa c / &2) / &2) (&8 * ns69_Xb c + &1)
                                       (&3) (&5) (&1 / &8) (&8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `p IN ns_cshell c` THEN
  REWRITE_TAC[ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM; ns_Xc] THEN
  ABBREV_TAC `x = fstcart (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `q = ns_qs (ns69_h c) x` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns69_Xa c / &2 < (x:real^3)$1 pow 2 /\ (x:real^3)$1 pow 2 < &8 * ns69_Xb c` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_Xa c < (x:real^3)$1 pow 2 / (&2 * q)` THEN
    UNDISCH_TAC `(x:real^3)$1 pow 2 / (&2 * q) < ns69_Xb c` THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ; REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `ns69_Xa c * &2 * q` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < a /\ a * (&1 / &4) <= a * q ==> a / &2 <= a * &2 * q`) THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `ns69_Xb c * &2 * q` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < a /\ a * q < a * &4 ==> a * &2 * q < &8 * a`) THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_q (ns69_h c) ((x:real^3)$2) (x$3) = q` SUBST1_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[ns_qs]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:real^3)$2 pow 2 < &4` ASSUME_TAC THENL
   [SUBGOAL_THEN `q rpow (&2 * ns69_h c - &1) * q rpow (&1 - &2 * ns69_h c) = &1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REWRITE_TAC[REAL_ARITH `(a - &1) + (&1 - a) = &0`; RPOW_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `q rpow (&1 - &2 * ns69_h c) <= &4` ASSUME_TAC THENL
     [ASM_CASES_TAC `&1 <= q` THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `q rpow &1` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < q rpow (&1 - &2 * ns69_h c)` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(x:real^3)$2 pow 2 < q rpow (&1 - &2 * ns69_h c)` MP_TAC THENL
     [SUBGOAL_THEN `(x:real^3)$2 pow 2 = ((x:real^3)$2 pow 2 * q rpow (&2 * ns69_h c - &1)) *
                                        q rpow (&1 - &2 * ns69_h c)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC; REAL_MUL_RID]; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((x:real^3)$2) < &3` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(x:real^3)$2`; `&3`] REAL_LT_SQUARE_ABS) THEN REWRITE_TAC[REAL_ABS_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `min (&1) (ns69_Xa c / &2) / &2 < (x:real^3)$1 /\ (x:real^3)$1 < &8 * ns69_Xb c + &1`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `&1 <= (x:real^3)$1` THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(x:real^3)$1 pow 2` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      SUBGOAL_THEN `(x:real^3)$1 pow 2 <= (x:real^3)$1` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_phase_wreg; ns_pf_phase_gam; ns_pf_phase_vbox; IN_ELIM_THM;
              PASTECART_IN_PCROSS; IN_INTERVAL; IN_INTERVAL_1; DIMINDEX_3; FORALL_3; VECTOR_3; LIFT_DROP] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;


(* Multipliers from uniform bounds on a region containing the shell.        *)
let NS_PF_BM_MULT_FROM_BOUNDS = prove
 (`!(c:ns69ctx) n0 gamma (m:num->real^3->real^1) W.
     ns69_fixed c /\ open W /\ (!p. p IN ns_cshell c ==> fstcart p IN W) /\
     (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. m n (fstcart p)) /\ smooth_map_on W (m n)) /\
     (!l. ALL (\i. 1 <= i /\ i <= 3) l
          ==> ?A. &0 <= A /\
                  !n x. n0 <= n /\ x IN W
                        ==> norm(iterated_partial l (m n) x) <= A * ns_beps (ns69_h c) n rpow gamma)
     ==> ns_pf_mu_mult c n0 gamma (\n p. m n (fstcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_mu_mult; ns_wbound] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_PF_CLASSES_ZPER_FST THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n x. n0 <= n /\ x IN ns_cshell c
          ==> iterated_partial l (\p. (m:num->real^3->real^1) n (fstcart p)) x =
              (if ALL (\i. i <= 3) l then iterated_partial l (m n) (fstcart x) else vec 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `(m:num->real^3->real^1) n`; `W:real^3->bool`] NS_PF_BM_ITER_FST) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ALL (\i. i <= 3) (l:num list)` THENL
   [SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= 3) (l:num list)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `\i. (1 <= i /\ i <= 5) /\ i <= 3` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; ASM_REWRITE_TAC[GSYM AND_ALL]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (is_forall o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`A:real`; `0`] THEN MAP_EVERY X_GEN_TAC [`n:num`; `x:real^(3,2)finite_sum`] THEN
    ASM_CASES_TAC `n0:num <= n` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[real_pow; REAL_MUL_RID];
    MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN MAP_EVERY X_GEN_TAC [`n:num`; `x:real^(3,2)finite_sum`] THEN
    ASM_CASES_TAC `n0:num <= n` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NORM_0; REAL_MUL_LZERO; REAL_LE_REFL]]);;

(* The phase region containing the shell, and its basic facts.             *)
let NS_PF_BM_W_FACTS = prove
 (`!(c:ns69ctx).
     ns69_fixed c
     ==> let W = ns_pf_phase_wreg (ns69_h c) (min (&1) (ns69_Xa c / &2) / &2) (&8 * ns69_Xb c + &1)
                                  (&3) (&5) (&1 / &8) (&8) in
         open W /\ (!p. p IN ns_cshell c ==> fstcart p IN W) /\
         &0 < min (&1) (ns69_Xa c / &2) / &2 /\
         min (&1) (ns69_Xa c / &2) / &2 < &8 * ns69_Xb c + &1 /\
         (!x. x IN W ==> &0 < x$1 /\ min (&1) (ns69_Xa c / &2) / &2 < x$1 /\ x$1 < &8 * ns69_Xb c + &1)`,
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[NS_PF_SB_WREG_OPEN; NS_PF_BM_CSHELL_WREG] THEN
  SUBGOAL_THEN `&0 < min (&1) (ns69_Xa c / &2) / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&1 / &2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `m <= &1 ==> m / &2 <= &1 / &2`) THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`; `&3`; `&5`;
                  `&1 / &8`; `&8`; `x:real^3`] NS_PF_SB_WREG_POS) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_PF_BM_ROW1 = prove
 (`!(c:ns69ctx) n0. ns69_fixed c
     ==> ns_pf_mu_mult c n0 (&1) (\n q. lift(ns_bchart c n (fstcart q)$1))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_BM_W_FACTS) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `W = ns_pf_phase_wreg (ns69_h c) (min (&1) (ns69_Xa c / &2) / &2) (&8 * ns69_Xb c + &1)
                                   (&3) (&5) (&1 / &8) (&8)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `&1`; `\n (x:real^3). lift(ns_bchart c n x$1)`; `W:real^3->bool`]
         NS_PF_BM_MULT_FROM_BOUNDS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
      ASM_SIMP_TAC[NS_PF_RANKUPD_BCHART_SMOOTH; NS_PF_CLASSES_OPEN_LDOM];
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`;
                    `&3`; `&5`; `&1 / &8`; `&8`; `0`] NS_PF_SB_BCHART_BAND_JETS) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`;
                `&3`; `&5`; `&1 / &8`; `&8`; `LENGTH(l:num list)`] NS_PF_SB_BB_ALL_JETS_EPS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^3`] THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[ns_jet_bound; DIMINDEX_3; ns_bb] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]);;


let NS_PF_BM_W_TAC =
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_BM_W_FACTS) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `W = ns_pf_phase_wreg (ns69_h c) (min (&1) (ns69_Xa c / &2) / &2) (&8 * ns69_Xb c + &1)
                                   (&3) (&5) (&1 / &8) (&8)` THEN STRIP_TAC;;

let NS_PF_BM_BCHART_W_TAC =
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`;
                `&3`; `&5`; `&1 / &8`; `&8`; `0`] NS_PF_SB_BCHART_BAND_JETS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ETA_AX];;

let NS_PF_BM_ROW3 = prove
 (`!(c:ns69ctx) n0. ns69_fixed c
     ==> ns_pf_mu_mult c n0 (&0) (\n q. lift(ns_bchart c n (fstcart q)$3))`,
  NS_PF_BM_W_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `&0`; `\n (x:real^3). lift(ns_bchart c n x$3)`; `W:real^3->bool`]
         NS_PF_BM_MULT_FROM_BOUNDS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
      ASM_SIMP_TAC[NS_PF_RANKUPD_BCHART_SMOOTH; NS_PF_CLASSES_OPEN_LDOM];
      NS_PF_BM_BCHART_W_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`;
                `&3`; `&5`; `&1 / &8`; `&8`; `LENGTH(l:num list)`] NS_PF_SB_FG_ALL_JETS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^3`] THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o SPEC `n:num`) THEN
  REWRITE_TAC[ns_jet_bound; DIMINDEX_3; o_DEF; ns_bG] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]);;

let NS_PF_BM_ROW2 = prove
 (`!(c:ns69ctx) n0. ns69_fixed c
     ==> ns_pf_mu_mult c n0 (&0) (\n q. lift(ns_bchart c n (fstcart q)$2))`,
  NS_PF_BM_W_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `&0`; `\n (x:real^3). lift(ns_bchart c n x$2)`; `W:real^3->bool`]
         NS_PF_BM_MULT_FROM_BOUNDS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
      ASM_SIMP_TAC[NS_PF_RANKUPD_BCHART_SMOOTH; NS_PF_CLASSES_OPEN_LDOM];
      NS_PF_BM_BCHART_W_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`;
                `&3`; `&5`; `&1 / &8`; `&8`; `LENGTH(l:num list)`] NS_PF_SB_FG_ALL_JETS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`&1`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`; `LENGTH(l:num list)`]
         NS_PF_SB_X1_RPOW_JETS) THEN
  ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&2 pow LENGTH(l:num list) * J * A` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^3`] THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_0; real_pow; REAL_MUL_RID] THEN
  SUBGOAL_THEN `smooth_map_on W (\x:real^3. lift(ns_bchart c n x$2))` ASSUME_TAC THENL
   [NS_PF_BM_BCHART_W_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W (lift o ns_bF c n)` ASSUME_TAC THENL
   [SUBGOAL_THEN `lift o ns_bF c n = (\x:real^3. lift(drop(lift(ns_bchart c n x$2)) / drop(lift(x$1))))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_bF; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_DIV THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; LIFT_DROP; ETA_AX] THEN
    ASM_MESON_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `iterated_partial l (\x:real^3. lift(ns_bchart c n x$2)) x =
                iterated_partial l (\x. drop(lift(x$1)) % (lift o ns_bF c n) x) x` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANFIX_ITERATED_LOCAL THEN EXISTS_TAC `W:real^3->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; ns_bF; LIFT_DROP; GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `&0 < (y:real^3)$1` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`LENGTH(l:num list)`; `W:real^3->bool`; `\x:real^3. lift(x$1)`;
                 `lift o ns_bF c n`; `J:real`; `A:real`] NS_JET_BOUND_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
    MATCH_MP_TAC NS_PF_SB_JET_BOUND_SUBSET THEN
    EXISTS_TAC `{x:real^3 | min (&1) (ns69_Xa c / &2) / &2 < x$1 /\ x$1 < &8 * ns69_Xb c + &1}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; DIMINDEX_3] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]);;

let NS_PF_BM_INVR = prove
 (`!(c:ns69ctx) n0. ns69_fixed c
     ==> ns_pf_mu_mult c n0 (&0) (\n q. lift(inv((fstcart q)$1)))`,
  NS_PF_BM_W_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `&0`; `\n:num (x:real^3). lift(inv(x$1))`; `W:real^3->bool`]
         NS_PF_BM_MULT_FROM_BOUNDS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_ldom (ns69_h c)`; `\p:real^(3,2)finite_sum. lift((fstcart p)$1)`]
             SMOOTH_MAP_ON_LIFT_INV) THEN
      ASM_SIMP_TAC[LIFT_DROP; NS_PF_SB_SMOOTH_FST_COMP; NS_PF_CLASSES_OPEN_LDOM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[ns_ldom; ns_cdom; IN_ELIM_THM; REAL_LT_IMP_NZ];
      MP_TAC(ISPECL [`W:real^3->bool`; `\x:real^3. lift(x$1)`] SMOOTH_MAP_ON_LIFT_INV) THEN
      ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`--(&1)`; `min (&1) (ns69_Xa c / &2) / &2`; `&8 * ns69_Xb c + &1`; `LENGTH(l:num list)`]
         NS_PF_SB_X1_RPOW_JETS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `J:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^3`] THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_0; REAL_MUL_RID] THEN
  SUBGOAL_THEN `iterated_partial l (\x:real^3. lift(inv(x$1))) x =
                iterated_partial l (\x. lift(x$1 rpow --(&1))) x` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANFIX_ITERATED_LOCAL THEN EXISTS_TAC `W:real^3->bool` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_jet_bound (LENGTH(l:num list))
                 {x:real^3 | min (&1) (ns69_Xa c / &2) / &2 < x$1 /\ x$1 < &8 * ns69_Xb c + &1}
                 (\x. lift(x$1 rpow --(&1))) J` THEN
  REWRITE_TAC[ns_jet_bound; DIMINDEX_3] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LE_REFL; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

print_string "NS_PF_MEAN_UPDATE_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: the state-level facts of a mean update: the increment K of   *)
(* the mean correction (NS_PF_STATE_MEANC_CHANGE), the unchanged covariance  *)
(* (NS_PF_STATE_COV_INVARIANT), the classes of K, and band functions.       *)
(* ========================================================================= *)

let ns_pf_mu_kv = new_definition
 `ns_pf_mu_kv (c:ns69ctx) (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
              n (p:real^(3,2)finite_sum) =
    vector[--drop(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p);
           drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv p);
           drop(ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) +
           drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) / (fstcart p)$1]:real^3`;;

let NS_PF_MU_KV_LIFT = prove
 (`!(c:ns69ctx) dPsi dv n.
     (\q. lift(ns_pf_mu_kv c dPsi dv n q$1)) =
       (\q. --(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) q)) /\
     (\q. lift(ns_pf_mu_kv c dPsi dv n q$2)) = ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv /\
     (\q. lift(ns_pf_mu_kv c dPsi dv n q$3)) =
       (\q. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) q +
            inv((fstcart q)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi q)`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_mu_kv; VECTOR_3] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_NEG; DROP_CMUL; LIFT_DROP] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_MU_REGULAR_MIX = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (dPsi:real^(3,2)finite_sum->real^1) dv pm'.
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm'
     ==> ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm`,
  REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]);;

let NS_PF_MU_MEANC_STEP = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (dPsi:real^(3,2)finite_sum->real^1) dv pm' n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p =
         ns_st_meanc c g us Hs wpot Psi vth n p + ns_pf_mu_kv c dPsi dv n p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                `dv:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
         NS_PF_STATE_MEANC_CHANGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_MU_REGULAR_MIX THEN
    EXISTS_TAC `pm':real^(3,2)finite_sum->real^1` THEN ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_pf_mu_kv]]);;

let NS_PF_MU_COV_STEP = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (dPsi:real^(3,2)finite_sum->real^1) dv pm' n p i j.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n i j p =
         ns_st_cov c g us Hs wpot Psi vth n i j p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_COV_INVARIANT THEN
  EXISTS_TAC `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex` THEN
  EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN ASM_MESON_TAC[NS_PF_MU_REGULAR_MIX]);;


(* The mean pressure view of a regular state is smooth on the chart domain. *)
let NS_PF_MU_PV_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n a.
     ns69_fixed c /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\ ns69g_n0 g <= n
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_view (ns69_h c) n a pm)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_VIEW_SMOOTH THEN
  EXISTS_TAC `g:ns69geo` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]);;

let NS_PF_MU_PW = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (dPsi:real^(3,2)finite_sum->real^1) dv pm' n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
            ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_st_cov c g us Hs wpot Psi vth n i j)) /\
     (!i. 1 <= i /\ i <= 3
          ==> smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_st_meanc c g us Hs wpot Psi vth n q$i)) /\
              smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_pf_mu_kv c dPsi dv n q$i)) /\
              smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_bchart c n (fstcart q)$i))) /\
     smooth_map_on (ns_ldom (ns69_h c)) (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q)) /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$2 -
         ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 =
         drop(ns_cop_t (ns69_h c) n (\q. lift(ns_pf_mu_kv c dPsi dv n q$2)) p) +
         ns_pf_mu_rth (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n) (ns_pf_mu_kv c dPsi dv n)
                      (\q. ns_bchart c n (fstcart q)) p /\
         ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$3 -
         ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 =
         drop(ns_cop_t (ns69_h c) n (\q. lift(ns_pf_mu_kv c dPsi dv n q$3)) p) +
         ns_pf_mu_rz (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n) (ns_pf_mu_kv c dPsi dv n)
                     (\q. ns_bchart c n (fstcart q))
                     (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q)) p /\
         drop(ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p) -
         drop(ns_st_gr c g us Hs wpot wpr Psi vth n p) =
         ns_pf_mu_rr (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n) (ns_pf_mu_kv c dPsi dv n)
                     (\q. ns_bchart c n (fstcart q)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c)) /\ (!q. q IN ns_ldom (ns69_h c) ==> &0 < (fstcart q)$1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN SIMP_TAC[ns_ldom; ns_cdom; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MU_MRES_ROWS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `\q. (Psi:real^(3,2)finite_sum->real^1) q + dPsi q`; `\q. (vth:real^(3,2)finite_sum->real^1) q + dv q`;
                `pm':real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MU_MRES_ROWS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
  SUBGOAL_THEN
   `(!q. q IN ns_ldom (ns69_h c)
         ==> ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n q =
             ns_st_meanc c g us Hs wpot Psi vth n q + ns_pf_mu_kv c dPsi dv n q) /\
    (!i j q. q IN ns_ldom (ns69_h c)
             ==> ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n i j q =
                 ns_st_cov c g us Hs wpot Psi vth n i j q)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MEANC_STEP; MATCH_MP_TAC NS_PF_MU_COV_STEP] THEN
    EXISTS_TAC `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex` THEN
    EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN EXISTS_TAC `pm':real^(3,2)finite_sum->real^1` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_ROWTH_REST THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_MU_ROWZ_REST THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                    `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                    `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                    `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                    `pm:real^(3,2)finite_sum->real^1`; `n:num`; `&2 * ns_aexp (ns69_h c)`]
             NS_PF_MU_PV_SMOOTH) THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[ns_view] THEN VECTOR_ARITH_TAC];
    MATCH_MP_TAC NS_PF_MU_ROWR_REST THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[]]);;

print_string "NS_PF_MEAN_UPDATE_F8A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: the residual conclusions (1), (2), (3), (5) of               *)
(* NS_PF_MEAN_UPDATE_CLASSES for a mean update of a regular state.           *)
(* ========================================================================= *)

let ns_pf_mu_given = new_definition
 `ns_pf_mu_given (c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    (pm':real^(3,2)finite_sum->real^1) <=>
    ns69_setup c g us /\ &9 / &10 <= alpha /\
    ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> ?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)) /\
    ns_mcls c (ns69g_n0 g) (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
    ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
    ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
    (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
    ns_mcls c (ns69g_n0 g) (alpha + &1)
      (\n p. --(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p)) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha dv /\
    ns_mcls c (ns69g_n0 g) alpha
      (\n p. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
             inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) /\
    ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) alpha (\p. pm' p - pm p)`;;

(* The basic consequences of the hypotheses.                                *)
let NS_PF_MU_GIVEN_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha Hs wpot wpr Psi vth pm (dPsi:real^(3,2)finite_sum->real^1) dv pm'.
     ns_pf_mu_given c g us alpha Hs wpot wpr Psi vth pm dPsi dv pm'
     ==> ns69_fixed c /\ 4 <= ns69g_n0 g /\ 1 <= ns69g_n0 g /\
         ns_pf_mu_hyps c (ns69g_n0 g) alpha (ns_st_meanc c g us Hs wpot Psi vth) (ns_pf_mu_kv c dPsi dv)
                       (\n q. ns_bchart c n (fstcart q)) /\
         (!n i j. ns69g_n0 g <= n /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                  ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_st_cov c g us Hs wpot Psi vth n i j)) /\
         (!n i. ns69g_n0 g <= n /\ 1 <= i /\ i <= 3
                ==> smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_st_meanc c g us Hs wpot Psi vth n q$i)) /\
                    smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_pf_mu_kv c dPsi dv n q$i)) /\
                    smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_bchart c n (fstcart q)$i))) /\
         (!n. ns69g_n0 g <= n
              ==> smooth_map_on (ns_ldom (ns69_h c))
                    (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_given] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN
    REWRITE_TAC[ns69_setup; ns_geo_base; ns_slot_system] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_mu_hyps c (ns69g_n0 g) alpha (ns_st_meanc c g us Hs wpot Psi vth) (ns_pf_mu_kv c dPsi dv)
                              (\n q. ns_bchart c n (fstcart q))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_mu_hyps] THEN ASM_REWRITE_TAC[NS_PF_MU_KV_LIFT; ETA_AX] THEN
    ASM_SIMP_TAC[NS_PF_BM_ROW1; NS_PF_BM_ROW2; NS_PF_BM_ROW3; NS_PF_BM_INVR] THEN
    UNDISCH_TAC `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha (dv:real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_Mcls; ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`] o
                  check (fun th -> can (find_term (fun t -> t = `ns_st_cov`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` (MP_TAC o CONJUNCT1 o REWRITE_RULE[ns_mcls])) THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `ns_pf_mu_hyps c (ns69g_n0 g) alpha (ns_st_meanc c g us Hs wpot Psi vth)
                   (ns_pf_mu_kv c dPsi dv) (\n q. ns_bchart c n (fstcart q))` THEN
    REWRITE_TAC[ns_pf_mu_hyps; ns_mcls; ns_pf_mu_mult] THEN STRIP_TAC THEN
    UNDISCH_TAC `i <= 3` THEN UNDISCH_TAC `1 <= i` THEN
    SPEC_TAC(`i:num`,`i:num`) THEN REWRITE_TAC[IMP_IMP; GSYM IMP_CONJ] THEN
    REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 3 <=> i = 1 \/ i = 2 \/ i = 3`] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) alpha
                   (\p. (pm':real^(3,2)finite_sum->real^1) p - pm p)` THEN
    REWRITE_TAC[ns_Mcls; ns_mcls] THEN ASM_SIMP_TAC[]]);;


let NS_PF_MU_RESIDUALS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha Hs wpot wpr Psi vth pm (dPsi:real^(3,2)finite_sum->real^1) dv pm'.
     ns_pf_mu_given c g us alpha Hs wpot wpr Psi vth pm dPsi dv pm'
     ==> ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
          (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$2 -
                      ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2) -
                 ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv) p) /\
        ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
          (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$3 -
                      ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3) -
                 ns_cop_t (ns69_h c) n
                   (\q. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) q +
                        inv((fstcart q)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi q) p) /\
        ns_mcls c (ns69g_n0 g) alpha
          (\n p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                 ns_st_gr c g us Hs wpot wpr Psi vth n p) /\
        ns_mcls c (ns69g_n0 g) (alpha + &9 / &10 - &2 * ns_kap)
          (\n p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                 ns_st_gr c g us Hs wpot wpr Psi vth n p -
                 (&2 * (ns_bchart c n (fstcart p))$2 / (fstcart p)$1) %
                 ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_PF_MU_GIVEN_FACTS th) THEN
                       STRIP_ASSUME_TAC(REWRITE_RULE[ns_pf_mu_given] th)) THEN
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$2 -
              ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 =
              drop(ns_cop_t (ns69_h c) n (\q. lift(ns_pf_mu_kv c dPsi dv n q$2)) p) +
              ns_pf_mu_rth (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n) (ns_pf_mu_kv c dPsi dv n)
                           (\q. ns_bchart c n (fstcart q)) p /\
              ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$3 -
              ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 =
              drop(ns_cop_t (ns69_h c) n (\q. lift(ns_pf_mu_kv c dPsi dv n q$3)) p) +
              ns_pf_mu_rz (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n) (ns_pf_mu_kv c dPsi dv n)
                          (\q. ns_bchart c n (fstcart q))
                          (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q)) p /\
              drop(ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p) -
              drop(ns_st_gr c g us Hs wpot wpr Psi vth n p) =
              ns_pf_mu_rr (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n) (ns_pf_mu_kv c dPsi dv n)
                          (\q. ns_bchart c n (fstcart q)) p`
  (LABEL_TAC "pw") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_MU_PW THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL(MATCH_MP NS_PF_MU_RTH_CLASS (ASSUME
   `ns_pf_mu_hyps c (ns69g_n0 g) alpha (ns_st_meanc c g us Hs wpot Psi vth) (ns_pf_mu_kv c dPsi dv)
                  (\n q. ns_bchart c n (fstcart q))`))) THEN
  SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) alpha
                  (\n. ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c))
                               (\q. (pm':real^(3,2)finite_sum->real^1) q - pm q))` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) alpha
                   (\p. (pm':real^(3,2)finite_sum->real^1) p - pm p)` THEN
    REWRITE_TAC[ns_Mcls];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP NS_PF_MU_RZ_CLASS (CONJ (ASSUME
   `ns_pf_mu_hyps c (ns69g_n0 g) alpha (ns_st_meanc c g us Hs wpot Psi vth) (ns_pf_mu_kv c dPsi dv)
                  (\n q. ns_bchart c n (fstcart q))`) (ASSUME
   `ns_mcls c (ns69g_n0 g) alpha
      (\n. ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. (pm':real^(3,2)finite_sum->real^1) q - pm q))`))) THEN
  MP_TAC(MATCH_MP NS_PF_MU_RR_CLASS (ASSUME
   `ns_pf_mu_hyps c (ns69g_n0 g) alpha (ns_st_meanc c g us Hs wpot Psi vth) (ns_pf_mu_kv c dPsi dv)
                  (\n q. ns_bchart c n (fstcart q))`)) THEN
  REWRITE_TAC[] THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THENL
   [EXISTS_TAC `\n p. lift(ns_pf_mu_rth (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n)
                               (ns_pf_mu_kv c dPsi dv n) (\q. ns_bchart c n (fstcart q)) p)`;
    EXISTS_TAC `\n p. lift(ns_pf_mu_rz (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n)
                              (ns_pf_mu_kv c dPsi dv n) (\q. ns_bchart c n (fstcart q))
                              (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c))
                                       (\q. (pm':real^(3,2)finite_sum->real^1) q - pm q)) p)`;
    EXISTS_TAC `\n p. lift(ns_pf_mu_rr (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n)
                              (ns_pf_mu_kv c dPsi dv n) (\q. ns_bchart c n (fstcart q)) p)`;
    EXISTS_TAC `\n p. lift(ns_pf_mu_rr (ns69_h c) n (ns_st_meanc c g us Hs wpot Psi vth n)
                              (ns_pf_mu_kv c dPsi dv n) (\q. ns_bchart c n (fstcart q)) p -
                           &2 * (\n q. ns_bchart c n (fstcart q)) n p$2 / (fstcart p)$1 *
                           ns_pf_mu_kv c dPsi dv n p$2)`] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  (USE_THEN "pw" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REWRITE_TAC[NS_PF_MU_KV_LIFT] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> can (find_term (fun t -> t = `ns_pf_mu_rth`)) (concl th))) THEN
    REWRITE_TAC[LIFT_ADD; LIFT_DROP] THEN VECTOR_ARITH_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> can (find_term (fun t -> t = `ns_pf_mu_rz`)) (concl th))) THEN
    REWRITE_TAC[LIFT_ADD; LIFT_DROP] THEN VECTOR_ARITH_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> can (find_term (fun t -> t = `ns_pf_mu_rr`)) (concl th))) THEN
    REWRITE_TAC[LIFT_SUB; LIFT_DROP];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> can (find_term (fun t -> t = `ns_pf_mu_rr`)) (concl th))) THEN
    REWRITE_TAC[ns_pf_mu_kv; VECTOR_3; LIFT_SUB; LIFT_DROP] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_SUB; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC]);;

print_string "NS_PF_MEAN_UPDATE_F9A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f10: the defect conclusion (4).  Classes of the moment          *)
(* integrands (old ones in some class, differences in alpha), band          *)
(* functions, linearity of the radial moments (NS_PF_RANKUPD_RMOM_SUB).      *)
(* ========================================================================= *)

let NS_PF_MU_DZ2_CLASS = prove
 (`!(c:ns69ctx) n0 alpha (mc:num->real^(3,2)finite_sum->real^3) (K:num->real^(3,2)finite_sum->real^3)
    (B0:num->real^(3,2)finite_sum->real^3).
     ns_pf_mu_hyps c n0 alpha mc K B0
     ==> ns_mcls c n0 alpha
           (\n q. lift(B0 n q$3 * K n q$2 + B0 n q$2 * K n q$3 + K n q$3 * mc n q$2 +
                       mc n q$3 * K n q$2 + K n q$3 * K n q$2)) /\
         ns_mcls c n0 alpha
           (\n q. lift(&2 * B0 n q$3 * K n q$3 + &2 * mc n q$3 * K n q$3 + K n q$3 pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_hyps] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ns_mcls c n0 alpha (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 alpha (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$2 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 alpha (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (mc:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 alpha (\n q. lift((mc:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 alpha (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 K n q$2))` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_MU_AL_TAC `alpha + &0` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `alpha + &0` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `alpha + &9 / &10` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `&9 / &10 + alpha` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `alpha + alpha` THEN NS_PF_MU_LM_TAC];
      NS_PF_MU_SUM_TAC];
    SUBGOAL_THEN `ns_mcls c n0 alpha (\n q. lift(&2 * (B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 alpha (\n q. lift(&2 * (mc:num->real^(3,2)finite_sum->real^3) n q$3 *
                                                 (K:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 alpha (\n q. lift((K:num->real^(3,2)finite_sum->real^3) n q$3 pow 2))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN NS_PF_MU_CLOSE_TAC THEN
        NS_PF_MU_AL_TAC `alpha + &0` THEN NS_PF_MU_BM_TAC;
        MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN NS_PF_MU_CLOSE_TAC THEN
        NS_PF_MU_AL_TAC `&9 / &10 + alpha` THEN NS_PF_MU_LM_TAC;
        REWRITE_TAC[REAL_POW_2] THEN NS_PF_MU_AL_TAC `alpha + alpha` THEN NS_PF_MU_LM_TAC];
      NS_PF_MU_SUM_TAC]]);;

(* The old moment integrands are in some class.                             *)
let NS_PF_MU_JOLD_CLASS = prove
 (`!(c:ns69ctx) n0 alpha (mc:num->real^(3,2)finite_sum->real^3) (K:num->real^(3,2)finite_sum->real^3)
    (B0:num->real^(3,2)finite_sum->real^3) (W32:num->real^(3,2)finite_sum->real^1) W33 a b.
     ns_pf_mu_hyps c n0 alpha mc K B0 /\ ns_mcls c n0 a W32 /\ ns_mcls c n0 b W33
     ==> ns_mcls c n0 (min (&9 / &10) a)
           (\n q. lift(B0 n q$3 * mc n q$2 + B0 n q$2 * mc n q$3 + mc n q$3 * mc n q$2 + drop(W32 n q))) /\
         ns_mcls c n0 (min (&9 / &10) b)
           (\n q. lift(&2 * B0 n q$3 * mc n q$3 + mc n q$3 pow 2 + drop(W33 n q)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_mu_hyps] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ns_mcls c n0 (min (&9 / &10) a)
                    (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                (mc:num->real^(3,2)finite_sum->real^3) n q$2)) /\
                  ns_mcls c n0 (min (&9 / &10) a)
                    (\n q. lift((B0:num->real^(3,2)finite_sum->real^3) n q$2 *
                                (mc:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 (min (&9 / &10) a)
                    (\n q. lift((mc:num->real^(3,2)finite_sum->real^3) n q$3 * mc n q$2)) /\
                  ns_mcls c n0 (min (&9 / &10) a)
                    (\n q. lift(drop((W32:num->real^(3,2)finite_sum->real^1) n q)))` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [NS_PF_MU_AL_TAC `&9 / &10 + &0` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `&9 / &10 + &0` THEN NS_PF_MU_BM_TAC;
        NS_PF_MU_AL_TAC `&9 / &10 + &9 / &10` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `a:real` THEN MATCH_MP_TAC NS_PF_MU_MCLS_LDROP THEN FIRST_ASSUM ACCEPT_TAC];
      NS_PF_MU_SUM_TAC];
    SUBGOAL_THEN `ns_mcls c n0 (min (&9 / &10) b)
                    (\n q. lift(&2 * (B0:num->real^(3,2)finite_sum->real^3) n q$3 *
                                (mc:num->real^(3,2)finite_sum->real^3) n q$3)) /\
                  ns_mcls c n0 (min (&9 / &10) b)
                    (\n q. lift((mc:num->real^(3,2)finite_sum->real^3) n q$3 pow 2)) /\
                  ns_mcls c n0 (min (&9 / &10) b)
                    (\n q. lift(drop((W33:num->real^(3,2)finite_sum->real^1) n q)))` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN NS_PF_MU_CLOSE_TAC THEN
        NS_PF_MU_AL_TAC `&9 / &10 + &0` THEN NS_PF_MU_BM_TAC;
        REWRITE_TAC[REAL_POW_2] THEN NS_PF_MU_AL_TAC `&9 / &10 + &9 / &10` THEN NS_PF_MU_LM_TAC;
        NS_PF_MU_AL_TAC `b:real` THEN MATCH_MP_TAC NS_PF_MU_MCLS_LDROP THEN FIRST_ASSUM ACCEPT_TAC];
      NS_PF_MU_SUM_TAC]]);;


let NS_PF_MU_BF_OF_MCLS = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^1).
     ns_mcls c n0 a f ==> !n. n0 <= n ==> ns_pfru_bf c (\p. f n p)`,
  REWRITE_TAC[ETA_AX] THEN MESON_TAC[NS_PF_RANKUPD_MCLS_BF]);;

(* Fold a difference of two moments of band functions into one moment:    *)
(* the goal  rmom e f y - rmom e g y = r  becomes  rmom e (f - g) y = r,     *)
(* given ns69_fixed c, the two band functions and y IN ztdom as assumptions. *)
let NS_PF_MU_RMOM_FOLD_TAC (c:term) =
  W(fun (asl,w) ->
     let l = lhs w in
     let l1,l2 = dest_binop `(-):real->real->real` l in
     let f = el 1 (snd(strip_comb l1)) and g = el 1 (snd(strip_comb l2))
     and y = el 2 (snd(strip_comb l1)) in
     let bf = mk_const("ns_pfru_bf",[]) in
     let th = MATCH_MP NS_PF_RANKUPD_RMOM_SUB
                (CONJ (ASSUME (mk_comb(mk_const("ns69_fixed",[]), c)))
                 (CONJ (ASSUME (list_mk_comb(bf,[c; f])))
                  (CONJ (ASSUME (list_mk_comb(bf,[c; g])))
                        (ASSUME (mk_comb(mk_comb(`(IN):real^2->(real^2->bool)->bool`, y),
                                         `ns_ztdom (ns69_h c)`)))))) in
     REWRITE_TAC[GSYM th]);;

let NS_PF_MU_DEFECTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha Hs wpot wpr Psi vth pm (dPsi:real^(3,2)finite_sum->real^1) dv pm'.
     ns_pf_mu_given c g us alpha Hs wpot wpr Psi vth pm dPsi dv pm'
     ==> ns_scls (ns69_h c) (ns69g_n0 g) alpha
           (\n y. ns_st_defects c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n y -
                  ns_st_defects c g us Hs wpot wpr Psi vth n y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP NS_PF_MU_GIVEN_FACTS th) THEN
                       STRIP_ASSUME_TAC(MATCH_MP NS_PF_MU_RESIDUALS th) THEN
                       STRIP_ASSUME_TAC(REWRITE_RULE[ns_pf_mu_given] th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `n0 = ns69g_n0 g` THEN
  (* classes of the integrands *)
  MP_TAC(MATCH_MP NS_PF_MU_DZ2_CLASS (ASSUME
   `ns_pf_mu_hyps c n0 alpha (ns_st_meanc c g us Hs wpot Psi vth) (ns_pf_mu_kv c dPsi dv)
                  (\n q. ns_bchart c n (fstcart q))`)) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `2`] (ASSUME
   `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
          ==> ?a. ns_mcls c n0 a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)`)) THEN
  MP_TAC(SPECL [`3`; `3`] (ASSUME
   `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
          ==> ?a. ns_mcls c n0 a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)`)) THEN
  REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_TAC `b33:real`) THEN DISCH_THEN(X_CHOOSE_TAC `a32:real`) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `ns_st_meanc c g us Hs wpot Psi vth`;
                `ns_pf_mu_kv c dPsi dv`; `\n (q:real^(3,2)finite_sum). ns_bchart c n (fstcart q)`;
                `\n. ns_st_cov c g us Hs wpot Psi vth n 3 2`; `\n. ns_st_cov c g us Hs wpot Psi vth n 3 3`;
                `a32:real`; `b33:real`] NS_PF_MU_JOLD_CLASS) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
  (* the new radial row is in a class *)
  SUBGOAL_THEN `ns_mcls c n0 (min mu alpha) (ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) =
                  (\n p. ns_st_gr c g us Hs wpot wpr Psi vth n p +
                         (ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                          ns_st_gr c g us Hs wpot wpr Psi vth n p))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_PF_MU_AL_TAC `mu:real` THEN REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC;
      NS_PF_MU_AL_TAC `alpha:real` THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* the new moment integrands, on ldom *)
  SUBGOAL_THEN
   `!n p. n0 <= n /\ p IN ns_ldom (ns69_h c)
          ==> lift(ns_bchart c n (fstcart p)$3 *
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2 +
                   ns_bchart c n (fstcart p)$2 *
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 +
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 *
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2 +
                   drop(ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n 3 2 p)) =
              lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                   ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                   ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                   drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p)) +
              lift(ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                   ns_bchart c n (fstcart p)$2 * ns_pf_mu_kv c dPsi dv n p$3 +
                   ns_pf_mu_kv c dPsi dv n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                   ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                   ns_pf_mu_kv c dPsi dv n p$3 * ns_pf_mu_kv c dPsi dv n p$2) /\
              lift(&2 * ns_bchart c n (fstcart p)$3 *
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 +
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 pow 2 +
                   drop(ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n 3 3 p)) =
              lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                   ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                   drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p)) +
              lift(&2 * ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                   &2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                   ns_pf_mu_kv c dPsi dv n p$3 pow 2)`
  (LABEL_TAC "jn") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                  `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`; `n:num`;
                  `p:real^(3,2)finite_sum`] NS_PF_MU_MEANC_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                  `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`; `n:num`;
                  `p:real^(3,2)finite_sum`] NS_PF_MU_COV_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[VECTOR_ADD_COMPONENT; GSYM LIFT_ADD] THEN CONJ_TAC THEN AP_TERM_TAC THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* the classes of the new moment integrands *)
  SUBGOAL_THEN
   `ns_mcls c n0 (min (min (&9 / &10) a32) alpha)
      (\n p. lift(ns_bchart c n (fstcart p)$3 *
                  ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2 +
                  ns_bchart c n (fstcart p)$2 *
                  ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 +
                  ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 *
                  ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2 +
                  drop(ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n 3 2 p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n q. lift(ns_bchart c n (fstcart q)$3 * ns_st_meanc c g us Hs wpot Psi vth n q$2 +
                           ns_bchart c n (fstcart q)$2 * ns_st_meanc c g us Hs wpot Psi vth n q$3 +
                           ns_st_meanc c g us Hs wpot Psi vth n q$3 * ns_st_meanc c g us Hs wpot Psi vth n q$2 +
                           drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 q)) +
                      lift(ns_bchart c n (fstcart q)$3 * ns_pf_mu_kv c dPsi dv n q$2 +
                           ns_bchart c n (fstcart q)$2 * ns_pf_mu_kv c dPsi dv n q$3 +
                           ns_pf_mu_kv c dPsi dv n q$3 * ns_st_meanc c g us Hs wpot Psi vth n q$2 +
                           ns_st_meanc c g us Hs wpot Psi vth n q$3 * ns_pf_mu_kv c dPsi dv n q$2 +
                           ns_pf_mu_kv c dPsi dv n q$3 * ns_pf_mu_kv c dPsi dv n q$2)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_ARITH_TAC;
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_ARITH_TAC;
        NS_PF_MU_AL_TAC `min (&9 / &10) a32` THEN FIRST_ASSUM ACCEPT_TAC;
        NS_PF_MU_AL_TAC `alpha:real` THEN FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "jn" (fun th -> SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_mcls c n0 (min (min (&9 / &10) b33) alpha)
      (\n p. lift(&2 * ns_bchart c n (fstcart p)$3 *
                  ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 +
                  ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 pow 2 +
                  drop(ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n 3 3 p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n q. lift(&2 * ns_bchart c n (fstcart q)$3 * ns_st_meanc c g us Hs wpot Psi vth n q$3 +
                           ns_st_meanc c g us Hs wpot Psi vth n q$3 pow 2 +
                           drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 q)) +
                      lift(&2 * ns_bchart c n (fstcart q)$3 * ns_pf_mu_kv c dPsi dv n q$3 +
                           &2 * ns_st_meanc c g us Hs wpot Psi vth n q$3 * ns_pf_mu_kv c dPsi dv n q$3 +
                           ns_pf_mu_kv c dPsi dv n q$3 pow 2)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_ARITH_TAC;
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_ARITH_TAC;
        NS_PF_MU_AL_TAC `min (&9 / &10) b33` THEN FIRST_ASSUM ACCEPT_TAC;
        NS_PF_MU_AL_TAC `alpha:real` THEN FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "jn" (fun th -> SIMP_TAC[th])];
    ALL_TAC] THEN
  (* band functions for the linearity of the moments *)
  SUBGOAL_THEN
   `!n. n0 <= n
        ==> ns_pfru_bf c (ns_st_gr c g us Hs wpot wpr Psi vth n) /\
            ns_pfru_bf c (ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n) /\
            ns_pfru_bf c ((\n p. lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                                   ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                                   ns_st_meanc c g us Hs wpot Psi vth n p$3 *
                                   ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                                   drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))) n) /\
            ns_pfru_bf c ((\n p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                                   ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                                   drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))) n) /\
            ns_pfru_bf c ((\n p. lift(ns_bchart c n (fstcart p)$3 *
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2 +
                   ns_bchart c n (fstcart p)$2 *
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 +
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 *
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2 +
                   drop(ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n 3 2 p))) n) /\
            ns_pfru_bf c ((\n p. lift(&2 * ns_bchart c n (fstcart p)$3 *
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 +
                   ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 pow 2 +
                   drop(ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n 3 3 p))) n)`
  (LABEL_TAC "bf" o CONV_RULE(DEPTH_CONV BETA_CONV)) THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_MCLS_BF THEN EXISTS_TAC `n0:num` THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `mu:real`; EXISTS_TAC `min mu alpha`; EXISTS_TAC `min (&9 / &10) a32`;
      EXISTS_TAC `min (&9 / &10) b33`; EXISTS_TAC `min (min (&9 / &10) a32) alpha`;
      EXISTS_TAC `min (min (&9 / &10) b33) alpha`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the defect difference as moments of the differences *)
  SUBGOAL_THEN
   `!n y. n0 <= n /\ y IN ns_ztdom (ns69_h c)
          ==> ns_st_defects c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n y -
              ns_st_defects c g us Hs wpot wpr Psi vth n y =
              vector[ns_rmom 0 (\p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                                    ns_st_gr c g us Hs wpot wpr Psi vth n p) y;
                     ns_rmom 2 (\p. lift(ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                                         ns_bchart c n (fstcart p)$2 * ns_pf_mu_kv c dPsi dv n p$3 +
                                         ns_pf_mu_kv c dPsi dv n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                                         ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                                         ns_pf_mu_kv c dPsi dv n p$3 * ns_pf_mu_kv c dPsi dv n p$2)) y;
                     ns_rmom 1 (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                                         &2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                                         ns_pf_mu_kv c dPsi dv n p$3 pow 2)) y -
                     &1 / &2 *
                     ns_rmom 2 (\p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                                    ns_st_gr c g us Hs wpot wpr Psi vth n p) y]:real^3`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "bf" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN STRIP_TAC THEN
    MP_TAC(MATCH_MP NS_PF_RANKUPD_RMOM_SUB
      (CONJ (ASSUME `ns69_fixed c`)
       (CONJ (ASSUME `ns_pfru_bf c (ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n)`)
        (CONJ (ASSUME `ns_pfru_bf c (ns_st_gr c g us Hs wpot wpr Psi vth n)`)
              (ASSUME `y IN ns_ztdom (ns69_h c)`))))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_SUB_COMPONENT] THEN
    SUBGOAL_THEN
     `!e. ns_rmom e
            (\p. lift(ns_bchart c n (fstcart p)$3 *
                      ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2 +
                      ns_bchart c n (fstcart p)$2 *
                      ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 +
                      ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 *
                      ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$2 +
                      drop(ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n 3 2 p))) y -
          ns_rmom e
            (\p. lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                      ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                      ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                      drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))) y =
          ns_rmom e
            (\p. lift(ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                      ns_bchart c n (fstcart p)$2 * ns_pf_mu_kv c dPsi dv n p$3 +
                      ns_pf_mu_kv c dPsi dv n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                      ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                      ns_pf_mu_kv c dPsi dv n p$3 * ns_pf_mu_kv c dPsi dv n p$2)) y /\
          ns_rmom e
            (\p. lift(&2 * ns_bchart c n (fstcart p)$3 *
                      ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 +
                      ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p$3 pow 2 +
                      drop(ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n 3 3 p))) y -
          ns_rmom e
            (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                      ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                      drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))) y =
          ns_rmom e
            (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                      &2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                      ns_pf_mu_kv c dPsi dv n p$3 pow 2)) y`
    (fun th -> MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `1` th)) THENL
     [GEN_TAC THEN CONJ_TAC THEN NS_PF_MU_RMOM_FOLD_TAC `c:ns69ctx` THEN
      MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      (USE_THEN "jn" (MP_TAC o SPECL [`n:num`; `q:real^(3,2)finite_sum`]) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN(CONJUNCTS_THEN (fun th -> REWRITE_TAC[th])) THEN VECTOR_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SCLS_LOCAL THEN
  EXISTS_TAC
   `\n y. vector[ns_rmom 0 (\p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                                ns_st_gr c g us Hs wpot wpr Psi vth n p) y;
                 ns_rmom 2 (\p. lift(ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                                     ns_bchart c n (fstcart p)$2 * ns_pf_mu_kv c dPsi dv n p$3 +
                                     ns_pf_mu_kv c dPsi dv n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                                     ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                                     ns_pf_mu_kv c dPsi dv n p$3 * ns_pf_mu_kv c dPsi dv n p$2)) y;
                 ns_rmom 1 (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                                     &2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                                     ns_pf_mu_kv c dPsi dv n p$3 pow 2)) y -
                 &1 / &2 *
                 ns_rmom 2 (\p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                                ns_st_gr c g us Hs wpot wpr Psi vth n p) y]:real^3` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_PF_MU_SCLS_VEC3 THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `0`;
                   `\n p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                          ns_st_gr c g us Hs wpot wpr Psi vth n p`] NS_PF_RADIAL_SCLS_RMOM) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `2`;
                   `\n p. lift(ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                               ns_bchart c n (fstcart p)$2 * ns_pf_mu_kv c dPsi dv n p$3 +
                               ns_pf_mu_kv c dPsi dv n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                               ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$2 +
                               ns_pf_mu_kv c dPsi dv n p$3 * ns_pf_mu_kv c dPsi dv n p$2)`]
           NS_PF_RADIAL_SCLS_RMOM) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_MU_SCLS_LSUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `1`;
                     `\n p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                                 &2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_pf_mu_kv c dPsi dv n p$3 +
                                 ns_pf_mu_kv c dPsi dv n p$3 pow 2)`] NS_PF_RADIAL_SCLS_RMOM) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_MU_SCLS_LCMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `2`;
                     `\n p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                            ns_st_gr c g us Hs wpot wpr Psi vth n p`] NS_PF_RADIAL_SCLS_RMOM) THEN
      ASM_REWRITE_TAC[]]]);;


print_string "NS_PF_MEAN_UPDATE_F10A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f11: the mean-update class calculus NS_PF_MEAN_UPDATE_CLASSES.   *)
(* ========================================================================= *)

let NS_PF_MEAN_UPDATE_CLASSES = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    (pm':real^(3,2)finite_sum->real^1).
    ns69_setup c g us /\ &9 / &10 <= alpha /\
    ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> ?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)) /\
    ns_mcls c (ns69g_n0 g) (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
    ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
    ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
    (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
    ns_mcls c (ns69g_n0 g) (alpha + &1)
      (\n p. --(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p)) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) alpha dv /\
    ns_mcls c (ns69g_n0 g) alpha
      (\n p. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p +
             inv((fstcart p)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) /\
    ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) alpha (\p. pm' p - pm p)
    ==> ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
          (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$2 -
                      ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2) -
                 ns_cop_t (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv) p) /\
        ns_mcls c (ns69g_n0 g) (alpha + &1 - &2 * ns_kap)
          (\n p. lift(ns_st_mres c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm' n p$3 -
                      ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3) -
                 ns_cop_t (ns69_h c) n
                   (\q. ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) q +
                        inv((fstcart q)$1) % ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi q) p) /\
        ns_mcls c (ns69g_n0 g) alpha
          (\n p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                 ns_st_gr c g us Hs wpot wpr Psi vth n p) /\
        ns_scls (ns69_h c) (ns69g_n0 g) alpha
          (\n y. ns_st_defects c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n y -
                 ns_st_defects c g us Hs wpot wpr Psi vth n y) /\
        ns_mcls c (ns69g_n0 g) (alpha + &9 / &10 - &2 * ns_kap)
          (\n p. ns_st_gr c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) n p -
                 ns_st_gr c g us Hs wpot wpr Psi vth n p -
                 (&2 * (ns_bchart c n (fstcart p))$2 / (fstcart p)$1) %
                 ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_pf_mu_given c g us alpha Hs wpot wpr Psi vth pm dPsi dv pm'` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_mu_given]; ALL_TAC] THEN
  MP_TAC(MATCH_MP NS_PF_MU_RESIDUALS (ASSUME
    `ns_pf_mu_given c g us alpha Hs wpot wpr Psi vth pm dPsi dv pm'`)) THEN
  MP_TAC(MATCH_MP NS_PF_MU_DEFECTS (ASSUME
    `ns_pf_mu_given c g us alpha Hs wpot wpr Psi vth pm dPsi dv pm'`)) THEN
  SIMP_TAC[]);;

print_string "NS_PF_MEAN_UPDATE_LOADED\n";;

