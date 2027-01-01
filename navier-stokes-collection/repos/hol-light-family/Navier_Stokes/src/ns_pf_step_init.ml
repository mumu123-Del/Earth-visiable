(* ========================================================================= *)
(* Unit ns_pf_step_init: the initial state of the correction cycle,          *)
(* Proposition 9.5 at stage 0, as NS_PF_STEP_INIT, on top of the core        *)
(* ns_pf_cycle_core.ml.                                                      *)
(*                                                                           *)
(* Route (paper Prop 9.5): the PRE-STATE (base plus the curls of the primary *)
(* potentials, Psi = vth = 0, mean pressure reconstructed by (8.12)) is a    *)
(* generalized state ns_pf_core_gstate with exponents 1 - 3 kap (waves),     *)
(* 1 - kap (tangential mean residuals and defects) and 6/5 (their auxiliary  *)
(* averages); the temporal update (8.20) (the exponent-generic Step 3) and   *)
(* the five-equation correction (8.25) (the exponent-generic Step 4) give a  *)
(* state at every ledger stage below the new exponents, in particular at    *)
(* stage 0 (B_0 = 7/10, C_0 = 6/5).                                          *)
(* The harmonic set at stage 0 is {1, -1, 2, -2}: the self-interaction of    *)
(* the primary waves (F2) lives at the harmonics 2, -2, where the potentials *)
(* are zero (Lean: ActualInitialization.lean, initialResidualBlock_band).    *)
(*                                                                           *)
(* The remainder clause (R) of the pre-state comes from the update           *)
(* NS_PF_S1_R_NEW applied to the base alone (harmonics {1, -1}, zero waves  *)
(* and means), whose own (R) holds by axisymmetry, with one Proposition 9.1 *)
(* pair at m = 1 (the primary pulse of NS_PF_PRIM_PULSE, zero source).      *)
(* The stage-0 data, the pre-state context ns_pf_si_ctx0 and the proved     *)
(* primary-wave facts are in ns_pf_si_pre.ml.                               *)
(*                                                                           *)
(* Fragments: f0 header, generalized states; f1 the primary pulse pair;     *)
(* f2 the full context; f3 the mean pressure and the pulse pressures; f5    *)
(* regularity, mean velocity rows, g_r, the mean pressure, the defects;     *)
(* f7 the (9.11) cancellation of the mean residual; f8 the (R) update from  *)
(* the base; f6 (R) and the pre-state; f9 the stage-0 state and the theorem. *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_pf_meanfix.ml";;
needs "src/ns_pf_radial.ml";;
needs "src/ns_pf_rankupd_views.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_wavecurl_f0.ml";;
needs "src/ns_pf_covclass.ml";;
needs "src/ns_pf_meanc_rows.ml";;
needs "src/ns_pf_step_tools.ml";;
needs "src/ns_pf_polar.ml";;
needs "src/ns_pf_stagebounds_wave.ml";;
needs "src/ns_pf_cov_l77.ml";;
needs "src/ns_pf_pulse_l74.ml";;
(* The units whose statements are used here.                              *)
needs "src/ns_pf_phase.ml";;
needs "src/ns_pf_cov_l77.ml";;
needs "src/ns_pf_ucone.ml";;
needs "src/ns_pf_cov.ml";;
needs "src/ns_pf_cov_explicit.ml";;
needs "src/ns_pf_pulse.ml";;
needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_state_covid.ml";;
needs "src/ns_pf_state_res.ml";;
needs "src/ns_pf_wavecurl.ml";;
needs "src/ns_pf_wave_int.ml";;
needs "src/ns_pf_rankupd.ml";;
needs "src/ns_pf_step_tools.ml";;
needs "src/ns_pf_step_meanup.ml";;
needs "src/ns_pf_mean_update.ml";;
needs "src/ns_pf_step3.ml";;
needs "src/ns_pf_step4.ml";;
needs "src/ns_pf_s1_resupd.ml";;
needs "src/ns_pf_bstress.ml";;
needs "src/ns_pf_bstress_cov.ml";;
needs "src/ns_pf_prim_pulse.ml";;
(* The pre-state export and the (R) update.                                 *)
needs "src/ns_pf_si_pre.ml";;
needs "src/ns_pf_s1_rnew.ml";;
(* The equivariance toolkit of the mean update.                            *)
needs "src/ns_pf_step_meanup.ml";;
(* The Step 1 unit: the classes of the new residual amplitudes fN.        *)
needs "src/ns_pf_step1.ml";;


prioritize_real();;


type_invention_error := true;;


(* ------------------------------------------------------------------------- *)
(* Generalized states are monotone in their four exponents.                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SI_GSTATE_MONO = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 bw cE cEa cD bw' cE' cEa' cD' Hs wpot wpr Psi vth pm.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     bw' <= bw /\ cE' <= cE /\ cEa' <= cEa /\ cD' <= cD /\
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> ns_pf_core_gstate c g us w0 bw' cE' cEa' cD' Hs wpot wpr Psi vth pm`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST
   [EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `bw:real` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `cE:real` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `cEa:real` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC NS_PF_CORE_SCLS_ALPHA THEN EXISTS_TAC `cD:real` THEN ASM_REWRITE_TAC[]]);;


(* A generalized state with the exponents of stage j is a state of stage j. *)
let NS_PF_SI_GSTATE_CSTATE = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j cEa Hs wpot wpr Psi vth pm.
     ns_pf_core_gstate c g us w0 (ns_Bexp j) (ns_Cexp j) cEa (ns_Cexp j) Hs wpot wpr Psi vth pm
     ==> ns_cstate c g us w0 j Hs wpot wpr Psi vth pm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_core_gstate; ns_cstate] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC[]);;


(* The exponents of the initialization reach those of stage 0.              *)
let NS_PF_SI_LEDGER = prove
 (`ns_Bexp 0 <= min (min (&1 - &3 * ns_kap) (&1 - ns_kap)) (min (&1 - ns_kap) (&1 - ns_kap)) /\
   ns_Cexp 0 <= min (min (&6 / &5) ((&1 - ns_kap) + &1 - &2 * ns_kap))
                    (min (&1 - ns_kap) (&1 - ns_kap) + &1 - &2 * ns_kap) /\
   ns_Cexp 0 <= min (&1 - ns_kap) (&1 - ns_kap) + &9 / &10 - &2 * ns_kap /\
   &9 / &10 <= &1 - ns_kap /\ &9 / &10 <= min (&1 - ns_kap) (&1 - ns_kap)`,
  REWRITE_TAC[ns_Bexp; ns_Cexp; ns_sig; ns_kap] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;


print_string "NS_PF_SI_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: the interface to the statements of other units used here:    *)
(*   NS_PF_PRIM_PULSE (statement B, ns_pf_prim_pulse.ml): the uncut primary  *)
(*     amplitude t, with w0 = psi t, satisfies the hypotheses of Proposition *)
(*     9.1 at m = 1 with zero source;                                        *)
(*   NS_PF_STEP3_GENERIC (ns_pf_step3.ml), the temporal update, and          *)
(*     NS_PF_STEP4_GENERIC (ns_pf_step4.ml), the five-row correction, at any *)
(*     exponents;                                                            *)
(*   NS_PF_BSTRESS_CLASSES and NS_PF_BSTRESS_COV_LEAD (statements B1, B2,    *)
(*     ns_pf_bstress.ml and ns_pf_bstress_cov.ml): the base stress classes   *)
(*     and the primary covariance cancellation.                              *)
(* ========================================================================= *)

(* The conclusion of NS_PF_PRIM_PULSE for one pair (t, pr).                 *)
let ns_pf_si_ppok = new_definition
 `ns_pf_si_ppok (c:ns69ctx) (g:ns69geo) us
      (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
      (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
      (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) <=>
    (!lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
             &0 <= ns_vcoord c g lab (sndcart p) /\
             ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
             ==> ns_pulse_eq c g us lab (&1) (t lab) (pr lab) (\i q. Cx(&0)) p) /\
    (!i. 1 <= i /\ i <= 3 ==> ns_wcls c g (ns_lenv c g us) (&1 / &2) (\lab. t lab i)) /\
    ns_wcls c g (ns_lenv c g us) (&1 / &2 + &1 / &2) pr /\
    (!lab. (!i. ns_zper (t lab i)) /\ ns_zper (pr lab)) /\
    (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
             ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
               closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
             ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
    (!lab p. lab IN ns_labels c g /\ ~(p IN ns_Edom c g lab)
             ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
    (!lab. lab IN ns_labels c g
           ==> (!i. ns_cdesc c lab (t lab i)) /\ ns_cdesc c lab (pr lab)) /\
    (!lab i p. lab IN ns_labels c g
               ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
                   t lab i p = w0 lab (&1) i p)`;;

print_string "NS_PF_SI_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the full context of the initialization: the pre-state        *)
(* context ns_pf_si_ctx0 (ns_pf_si_pre.ml) plus the eventual bodies of the   *)
(* statements of other units used here (P9.1, F2, the angular mean of waves, *)
(* the primary pulse, the generic Steps 3 and 4, the base-stress lead B2),   *)
(* all eventually in the first band.                                         *)
(* ========================================================================= *)

let ns_pf_si_p91 = ns_pf_si_mk_body "ns_pf_si_p91" NS_PROP_9_1;;
let ns_pf_si_f2 = ns_pf_si_mk_body "ns_pf_si_f2" NS_PF_WAVE_WWINT;;
let ns_pf_si_f4 = ns_pf_si_mk_body "ns_pf_si_f4" NS_PF_CORE_AMEAN_WAVE;;
let ns_pf_si_pp = ns_pf_si_mk_body "ns_pf_si_pp" NS_PF_PRIM_PULSE;;
let ns_pf_si_s3 = ns_pf_si_mk_body "ns_pf_si_s3" NS_PF_STEP3_GENERIC;;
let ns_pf_si_s4 = ns_pf_si_mk_body "ns_pf_si_s4" NS_PF_STEP4_GENERIC;;
let ns_pf_si_b2 = ns_pf_si_mk_body "ns_pf_si_b2" NS_PF_BSTRESS_COV_LEAD;;

(* The context at a geometry.                                               *)
let ns_pf_si_ctx = new_definition
 `ns_pf_si_ctx (c:ns69ctx) (g:ns69geo) us <=>
    ns_pf_si_ctx0 c g us /\
    ns_pf_si_p91 c g us /\ ns_pf_si_f2 c g us /\ ns_pf_si_f4 c g us /\
    ns_pf_si_pp c g us /\ ns_pf_si_s3 c g us /\ ns_pf_si_s4 c g us /\ ns_pf_si_b2 c g us`;;

let NS_PF_SI_CTX_CTX0 = prove
 (`!(c:ns69ctx) (g:ns69geo) us. ns_pf_si_ctx c g us ==> ns_pf_si_ctx0 c g us`,
  SIMP_TAC[ns_pf_si_ctx]);;

(* The exported pre-state facts under the full context (suffix _C).         *)
let ns_pf_si_lift th =
  let tm = subst [`ns_pf_si_ctx`, `ns_pf_si_ctx0`] (concl th) in
  prove(tm,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h -> MATCH_MP_TAC(SPEC_ALL th) THEN MP_TAC h) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_SI_CTX_CTX0]);;

let NS_PF_SI_CTX_FACTS_C = ns_pf_si_lift NS_PF_SI_CTX_FACTS;;
let NS_PF_SI_WPOT_CLS_C = ns_pf_si_lift NS_PF_SI_WPOT_CLS;;
let NS_PF_SI_W0_NORMAL_C = ns_pf_si_lift NS_PF_SI_W0_NORMAL;;
let NS_PF_SI_VAMP_EQ_C = ns_pf_si_lift NS_PF_SI_VAMP_EQ;;
let NS_PF_SI_VAMP_FAM_C = ns_pf_si_lift NS_PF_SI_VAMP_FAM;;
let NS_PF_SI_WCLS_ADD_L_C = ns_pf_si_lift NS_PF_SI_WCLS_ADD_L;;
let NS_PF_SI_WCLS_ALPHA_L_C = ns_pf_si_lift NS_PF_SI_WCLS_ALPHA_L;;
let NS_PF_SI_PRE_WPOT_C = ns_pf_si_lift NS_PF_SI_PRE_WPOT;;
let NS_PF_SI_PRE_VAMP_C = ns_pf_si_lift NS_PF_SI_PRE_VAMP;;
let NS_PF_SI_PRE_REGULAR0_C = ns_pf_si_lift NS_PF_SI_PRE_REGULAR0;;
let NS_PF_SI_PRE_VAMP_CUT_C = ns_pf_si_lift NS_PF_SI_PRE_VAMP_CUT;;
let NS_PF_SI_PRE_COV_C = ns_pf_si_lift NS_PF_SI_PRE_COV;;

let NS_PF_SI_CTX_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
     ==> ns_eventually_g g (\g'. ns_pf_si_ctx c g' us)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_SI_CTX0_EVENTUALLY) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns_pf_si_p91 c g' us)` MP_TAC THENL
   [NS_PF_SI_BODY_EV_TAC NS_PROP_9_1 ns_pf_si_p91; ALL_TAC] THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns_pf_si_f2 c g' us)` MP_TAC THENL
   [NS_PF_SI_BODY_EV_TAC NS_PF_WAVE_WWINT ns_pf_si_f2; ALL_TAC] THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns_pf_si_f4 c g' us)` MP_TAC THENL
   [NS_PF_SI_BODY_EV_TAC NS_PF_CORE_AMEAN_WAVE ns_pf_si_f4; ALL_TAC] THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns_pf_si_pp c g' us)` MP_TAC THENL
   [NS_PF_SI_BODY_EV_TAC NS_PF_PRIM_PULSE ns_pf_si_pp; ALL_TAC] THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns_pf_si_s3 c g' us)` MP_TAC THENL
   [NS_PF_SI_BODY_EV_TAC NS_PF_STEP3_GENERIC ns_pf_si_s3; ALL_TAC] THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns_pf_si_s4 c g' us)` MP_TAC THENL
   [NS_PF_SI_BODY_EV_TAC NS_PF_STEP4_GENERIC ns_pf_si_s4; ALL_TAC] THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns_pf_si_b2 c g' us)` MP_TAC THENL
   [NS_PF_SI_BODY_EV_TAC NS_PF_BSTRESS_COV_LEAD ns_pf_si_b2; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `N1:num`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `N2:num`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `N3:num`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `N4:num`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `N5:num`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `N6:num`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `N7:num`) (X_CHOOSE_TAC `N8:num`)))))))) THEN
  EXISTS_TAC `MAX N1 (MAX N2 (MAX N3 (MAX N4 (MAX N5 (MAX N6 (MAX N7 N8))))))` THEN
  REWRITE_TAC[NS_PF_CYCLE_MAX_LE] THEN X_GEN_TAC `n1:num` THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `n1:num` o check (is_forall o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_si_ctx]);;

print_string "NS_PF_SI_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the wave clauses of the pre-state.  The pre-state is         *)
(*   Hs0 = {1, -1, 2, -2}, wpot0 = ns_pf_si_wpot w0, wpr0 = ns_pf_si_wpr0 pr *)
(*   (pr from NS_PF_PRIM_PULSE), Psi = vth = 0, pm0 = the                    *)
(*   reconstruction (8.12) of its g_r.                                       *)
(* ========================================================================= *)

(* The mean pressure of the pre-state: reconstruction, support, class.      *)
let ns_pf_si_pmok0 = new_definition
 `ns_pf_si_pmok0 (c:ns69ctx) (g:ns69geo) us
      (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
      (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
      (pm:real^(3,2)finite_sum->real^1) <=>
    (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
           ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm p =
               ns_pmean c g n (ns_st_gr c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                        (ns_pf_si_wpr0 c g pr)
                                        (\p:real^(3,2)finite_sum. vec 0:real^1)
                                        (\p:real^(3,2)finite_sum. vec 0:real^1) n) p) /\
    (!p. ~(p IN ns_creg c g) ==> pm p = vec 0) /\
    ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&1 - ns_kap) pm`;;


(* The primary cut pressures are W_1 cut (Proposition 9.1).                 *)
let NS_PF_SI_P91_CPR = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr (k:int).
     ns_pf_si_ctx c g us /\ ns_pf_si_ppok c g us w0 t pr /\ (k = &1 \/ k = --(&1))
     ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. ns_pf_si_wpr0 c g pr lab k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ASSUME `ns_pf_si_ctx c g us`) THEN REWRITE_TAC[ns_pf_si_ctx; ns_pf_si_ctx0] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_si_p91 c g us` THEN REWRITE_TAC[ns_pf_si_p91] THEN
  DISCH_THEN(MP_TAC o SPECL [`&1 / &2`; `&1:int`; `{&1, --(&1:int)}`;
     `\lab:num#(int#int#int)#bool (i:num) (p:real^(3,2)finite_sum). Cx(&0)`;
     `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
     `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`]) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ns_pf_si_ppok c g us w0 t pr` THEN REWRITE_TAC[ns_pf_si_ppok] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `k:int` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1`] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ns_pf_si_wpr0] THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
  CONV_TAC INT_REDUCE_CONV);;


let NS_PF_SI_PRE_WPR = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr.
     ns_pf_si_ctx c g us /\ ns_pf_si_ppok c g us w0 t pr
     ==> !m. m IN ns_pf_si_hs
             ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. ns_pf_si_wpr0 c g pr lab m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `m = &1 \/ m = --(&1:int)` THENL
   [MATCH_MP_TAC NS_PF_SI_P91_CPR THEN
    MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                          `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\lab. ns_pf_si_wpr0 c g pr lab m) = (\lab p. vec 0:complex)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_pf_si_wpr0] THEN ASM_MESON_TAC[COMPLEX_VEC_0];
      REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO]]]);;


print_string "NS_PF_SI_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: the mean clauses of the pre-state.  The chart operators are  *)
(* local; the pre-state is regular; its mean velocity correction vanishes   *)
(* (NS_PF_MEANC_ROWS with zero mean fields); its covariances are in M_1     *)
(* (COVCLASS bilinear form and COV_IDENTITY); its g_r is the covariance     *)
(* divergence of Prop 8.1 (radial row), in M_(1 - kap); the mean pressure   *)
(* is reconstructed by (8.12) (PM_RECON, P8.3); its defects are in          *)
(* S_(1 - kap).                                                              *)
(* ========================================================================= *)

let NS_PF_SI_VIEW_ZERO = prove
 (`!h n a. ns_view h n a (\p:real^(3,2)finite_sum. vec 0:real^N) = (\p. vec 0)`,
  REWRITE_TAC[FUN_EQ_THM; ns_view; VECTOR_MUL_RZERO]);;


let NS_PF_SI_COP_ZERO = prove
 (`!h n (p:real^(3,2)finite_sum).
     ns_cop_z h n (\p:real^(3,2)finite_sum. vec 0:real^N) p = vec 0 /\
     ns_cop_r h n (\p:real^(3,2)finite_sum. vec 0:real^N) p = vec 0 /\
     ns_cop_t h n (\p:real^(3,2)finite_sum. vec 0:real^N) p = vec 0`,
  REWRITE_TAC[ns_cop_z; ns_cop_r; ns_cop_t; ns_tdir; PARTIAL_DERIVATIVE_CONST;
              VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;


(* Chart operators are local.                                               *)
let NS_PF_SI_COP_LOCAL = prove
 (`!h n (f:real^(3,2)finite_sum->real^N) g s p.
     open s /\ p IN s /\ (!q. q IN s ==> f q = g q)
     ==> ns_cop_t h n f p = ns_cop_t h n g p /\ ns_cop_r h n f p = ns_cop_r h n g p /\
         ns_cop_z h n f p = ns_cop_z h n g p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^(3,2)finite_sum->real^N) p = partial_derivative i g p`
    (fun th -> REWRITE_TAC[ns_cop_t; ns_cop_r; ns_cop_z; ns_tdir; th]) THEN
  GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;


let NS_PF_SI_COP_ZERO_ON = prove
 (`!h n (f:real^(3,2)finite_sum->real^N) s.
     open s /\ (!q. q IN s ==> f q = vec 0)
     ==> !q. q IN s ==> ns_cop_t h n f q = vec 0 /\ ns_cop_r h n f q = vec 0 /\
                        ns_cop_z h n f q = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `f:real^(3,2)finite_sum->real^N`;
                 `\q:real^(3,2)finite_sum. vec 0:real^N`; `s:real^(3,2)finite_sum->bool`;
                 `q:real^(3,2)finite_sum`] NS_PF_SI_COP_LOCAL) THEN
  ASM_SIMP_TAC[NS_PF_SI_COP_ZERO]);;


let NS_PF_SI_COP2_ZERO_ON = prove
 (`!h n (f:real^(3,2)finite_sum->real^N) s.
     open s /\ (!q. q IN s ==> f q = vec 0)
     ==> !q. q IN s ==> ns_cop_t h n f q = vec 0 /\ ns_cop_r h n f q = vec 0 /\
                        ns_cop_z h n f q = vec 0 /\
                        ns_cop_r h n (ns_cop_r h n f) q = vec 0 /\
                        ns_cop_z h n (ns_cop_z h n f) q = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `f:real^(3,2)finite_sum->real^N`; `s:real^(3,2)finite_sum->bool`]
         NS_PF_SI_COP_ZERO_ON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `n:num`; `ns_cop_r h n (f:real^(3,2)finite_sum->real^N)`;
                   `s:real^(3,2)finite_sum->bool`] NS_PF_SI_COP_ZERO_ON);
    MP_TAC(ISPECL [`h:real`; `n:num`; `ns_cop_z h n (f:real^(3,2)finite_sum->real^N)`;
                   `s:real^(3,2)finite_sum->bool`] NS_PF_SI_COP_ZERO_ON)] THEN
  ASM_SIMP_TAC[]);;


(* The pre-state is regular (zero mean fields).                             *)
let NS_PF_SI_PRE_REGULAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr
     ==> ns_st_regular c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                       (\p. vec 0) (\p. vec 0) (\p. vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  REWRITE_TAC[ns_st_regular; NS_PF_SI_HS_FACTS; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_REWRITE_TAC[REAL_POS] THEN
    MP_TAC(SPEC_ALL NS_PF_SI_PRE_WPOT_C) THEN ASM_SIMP_TAC[NS_PF_SI_HS_FACTS];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_REWRITE_TAC[REAL_POS] THEN
    MP_TAC(SPEC_ALL NS_PF_SI_PRE_WPR) THEN ASM_SIMP_TAC[NS_PF_SI_HS_FACTS];
    GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[SMOOTH_MAP_ON_CONST]]);;


let NS_PF_SI_PRE_MEANC = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0
     ==> !n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
               ==> ns_st_meanc c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                               (\p:real^(3,2)finite_sum. vec 0:real^1)
                               (\p:real^(3,2)finite_sum. vec 0:real^1) n p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_si_hs`; `ns_pf_si_wpot c g us w0`;
                 `\lab:num#(int#int#int)#bool (m:int) (p:real^(3,2)finite_sum). Cx(&0)`;
                 `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
                 `\p:real^(3,2)finite_sum. vec 0:real^1`; `n:num`; `p:real^(3,2)finite_sum`]
         NS_PF_MEANC_ROWS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SI_PRE_REGULAR0_C THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_SI_VIEW_ZERO; NS_PF_SI_COP_ZERO; DROP_VEC; REAL_NEG_0; real_div;
              REAL_MUL_LZERO; REAL_ADD_LID] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT]);;


(* g_r of the pre-state by Proposition 8.1 (radial row): only the wave      *)
(* covariances remain, since the mean velocity correction vanishes.         *)
let NS_PF_SI_PRE_GR_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr n p.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr /\ ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_gr c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                  (\p. vec 0) (\p. vec 0) n p =
         lift(--(drop(ns_cop_r (ns69_h c) n
                        (ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                   (\p. vec 0) (\p. vec 0) n 1 1) p) +
                 inv((fstcart p)$1) *
                 (drop(ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (\p. vec 0) (\p. vec 0) n 1 1 p) -
                  drop(ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (\p. vec 0) (\p. vec 0) n 2 2 p)) +
                 drop(ns_cop_z (ns69_h c) n
                        (ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                   (\p. vec 0) (\p. vec 0) n 3 1) p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_MEANC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_si_hs`; `ns_pf_si_wpot c g us w0`;
                `ns_pf_si_wpr0 c g pr`;
                `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
                `\p:real^(3,2)finite_sum. vec 0:real^1`; `n:num`; `p:real^(3,2)finite_sum`]
         NS_PF_STATE_PROP_8_1_RADIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SI_PRE_REGULAR THEN EXISTS_TAC `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  ABBREV_TAC `mc = ns_st_meanc c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                     (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n` THEN
  ABBREV_TAC `W = ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                    (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n` THEN
  SUBGOAL_THEN `!q k. q IN ns_ldom (ns69_h c) ==> ((mc:real^(3,2)finite_sum->real^3) q)$k = &0`
  (LABEL_TAC "z") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "mc" THEN ASM_SIMP_TAC[VEC_COMPONENT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `\q. lift(((mc:real^(3,2)finite_sum->real^3) q)$1)`;
                 `ns_ldom (ns69_h c)`] NS_PF_SI_COP2_ZERO_ON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LIFT_NUM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_cop_r (ns69_h c) n
      (\q. lift(ns_bchart c n (fstcart q)$1 * (mc:real^(3,2)finite_sum->real^3) q$1 +
                mc q$1 * ns_bchart c n (fstcart q)$1 + mc q$1 * mc q$1 +
                drop ((W:num->num->real^(3,2)finite_sum->real^1) 1 1 q))) p =
    ns_cop_r (ns69_h c) n (W 1 1) p /\
    ns_cop_z (ns69_h c) n
      (\q. lift(ns_bchart c n (fstcart q)$3 * mc q$1 + ns_bchart c n (fstcart q)$1 * mc q$3 +
                mc q$3 * mc q$1 + drop (W 3 1 q))) p =
    ns_cop_z (ns69_h c) n (W 3 1) p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    W(fun (_,gl) -> let l,r = dest_eq gl in
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; rand(rator l); rand(rator r); `ns_ldom (ns69_h c)`;
                     `p:real^(3,2)finite_sum`] NS_PF_SI_COP_LOCAL)) THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; LIFT_DROP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "z" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID; REAL_SUB_RZERO;
              real_div] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;


let NS_PF_SI_PRE_GR = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr
     ==> ns_mcls c (ns69g_n0 g) (&1 - ns_kap)
           (ns_st_gr c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                     (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `W = \n. ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                       (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n` THEN
  SUBGOAL_THEN `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                      ==> ns_mcls c (ns69g_n0 g) (&1)
                            (\n q. lift(drop((W:num->num->num->real^(3,2)finite_sum->real^1) n i j q)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_MU_MCLS_LDROP THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_SI_PRE_COV_C THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THEN
  EXISTS_TAC `\n q. lift(--(drop(ns_cop_r (ns69_h c) n (\q. lift(drop((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 1 q))) q) +
                         inv((fstcart q)$1) * (drop(W n 1 1 q) - drop(W n 2 2 q)) +
                         drop(ns_cop_z (ns69_h c) n (\q. lift(drop(W n 3 1 q))) q)))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_MCLS_LNEG THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LCOPR THEN ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1 + &0` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_MU_MCLS_BMUL THEN ASM_SIMP_TAC[NS_PF_BM_INVR] THEN
          MATCH_MP_TAC NS_PF_MU_MCLS_LSUB THEN ASM_SIMP_TAC[ARITH];
          REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
        MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1 + &1` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_MU_MCLS_LCOPZ THEN ASM_SIMP_TAC[ARITH];
          REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC]]];
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC NS_PF_SI_PRE_GR_EQ THEN EXISTS_TAC `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex` THEN ASM_REWRITE_TAC[]]);;


let NS_PF_SI_PRE_PM = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr
     ==> ?pm. ns_pf_si_pmok0 c g us w0 pr pm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_GR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                 `ns_pfru_ggr c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                              (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)`;
                 `ns_st_gr c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                           (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)`]
         NS_PF_RANKUPD_PM_RECON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RANKUPD_MCLS_BF THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `&1 - ns_kap`] THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_GR_VIEW THEN
      EXISTS_TAC `\p:real^(3,2)finite_sum. vec 0:real^1` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_SI_PRE_REGULAR THEN EXISTS_TAC `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pm:real^(3,2)finite_sum->real^1` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN ASM_REWRITE_TAC[ns_pf_si_pmok0] THEN
  REWRITE_TAC[ns_Mcls] THEN MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THEN
  EXISTS_TAC `\n. ns_pmean c g n (ns_st_gr c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                  (ns_pf_si_wpr0 c g pr)
                                  (\p:real^(3,2)finite_sum. vec 0:real^1)
                                  (\p:real^(3,2)finite_sum. vec 0:real^1) n)` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `&1 - ns_kap`;
                 `ns_st_gr c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                           (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)`]
         (CONJUNCT1 NS_PROP_8_3)) THEN
  ASM_SIMP_TAC[]);;


let NS_PF_SI_PRE_DEF = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr
     ==> ns_scls (ns69_h c) (ns69g_n0 g) (&1 - ns_kap)
           (ns_st_defects c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                          (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_GR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `gr = ns_st_gr c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                    (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)` THEN
  ABBREV_TAC `W = \n. ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                       (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n` THEN
  SUBGOAL_THEN `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                      ==> ns_mcls c (ns69g_n0 g) (&1 - ns_kap)
                            (\n. (W:num->num->num->real^(3,2)finite_sum->real^1) n i j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_PF_SI_PRE_COV_C THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SCLS_LOCAL THEN
  EXISTS_TAC `\n y. vector[ns_rmom 0 ((gr:num->real^(3,2)finite_sum->real^1) n) y;
                           ns_rmom 2 ((W:num->num->num->real^(3,2)finite_sum->real^1) n 3 2) y;
                           ns_rmom 1 (W n 3 3) y - &1 / &2 * ns_rmom 2 (gr n) y]:real^3` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_SCLS_VEC3 THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_SCLS_RMOM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_SCLS_RMOM THEN ASM_SIMP_TAC[ARITH; ETA_AX];
      MATCH_MP_TAC NS_PF_MU_SCLS_LSUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_RADIAL_SCLS_RMOM THEN ASM_SIMP_TAC[ARITH; ETA_AX];
        MATCH_MP_TAC NS_PF_MU_SCLS_LCMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_PF_RADIAL_SCLS_RMOM THEN ASM_REWRITE_TAC[]]];
    MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!q. q IN ns_ldom (ns69_h c)
          ==> ns_st_meanc c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n q = vec 0`
    (LABEL_TAC "z") THENL
     [MP_TAC(SPEC_ALL NS_PF_SI_PRE_MEANC) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CONS_11] THEN CONJ_TAC THENL
     [
      MATCH_MP_TAC NS_PF_RADIAL_RMOM_LDOM_EQ THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "W" THEN USE_THEN "z" (fun th -> SIMP_TAC[th; VEC_COMPONENT]) THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; LIFT_DROP; ETA_AX];
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC NS_PF_RADIAL_RMOM_LDOM_EQ THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "W" THEN USE_THEN "z" (fun th -> SIMP_TAC[th; VEC_COMPONENT]) THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_LID; LIFT_DROP; ETA_AX]]]);;


print_string "NS_PF_SI_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the tangential mean residual rows of the pre-state.  By     *)
(* Proposition 8.1 (with meanc0 = 0) the rows are covariance divergences   *)
(* minus the base stress divergence; their classes are M_(1 - kap).  The   *)
(* auxiliary average commutes with the radial chart operator, so the       *)
(* averaged rows are chart derivatives of <W_(r,tan)>_Y - Sigma, which the *)
(* primary covariance cancellation (statement B2) and the base stress lead *)
(* (statement B1) put in M_(3/2 - 2 kap): (9.11), exponent 6/5 suffices.   *)
(* ========================================================================= *)

(* The pre-state with its mean pressure is regular.                         *)
let NS_PF_SI_PRE_REGULAR_PM = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr pm.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr /\
     ns_pf_si_pmok0 c g us w0 pr pm
     ==> ns_st_regular c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                       (\p. vec 0) (\p. vec 0) pm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_REGULAR) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_CORE_MCLS_CREG THEN
  MAP_EVERY EXISTS_TAC [`&2 * ns_aexp (ns69_h c)`; `&1 - ns_kap`] THEN
  UNDISCH_TAC `ns_pf_si_pmok0 c g us w0 pr pm` THEN ASM_SIMP_TAC[ns_pf_si_pmok0]);;

(* The tangential mean residual rows of the pre-state by Proposition 8.1.  *)
let NS_PF_SI_PRE_MRES_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr pm n p.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr /\
     ns_pf_si_pmok0 c g us w0 pr pm /\ ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> let W = ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                           (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n
         and Sg = \q:real^(3,2)finite_sum. ns_bstress c n (fstcart q) and R = (fstcart p)$1 in
         ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                    (\p. vec 0) (\p. vec 0) pm n p$2 =
         drop(ns_cop_r (ns69_h c) n (W 1 2) p) + &2 / R * drop(W 1 2 p) +
         drop(ns_cop_z (ns69_h c) n (W 3 2) p) -
         (drop(ns_cop_r (ns69_h c) n (\q. lift(Sg q$1)) p) + &2 / R * Sg p$1) /\
         ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                    (\p. vec 0) (\p. vec 0) pm n p$3 =
         drop(ns_cop_r (ns69_h c) n (W 1 3) p) + inv R * drop(W 1 3 p) +
         drop(ns_cop_z (ns69_h c) n
                (\q. lift(drop(W 3 3 q) + drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))) p) -
         (drop(ns_cop_r (ns69_h c) n (\q. lift(Sg q$2)) p) + inv R * Sg p$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_MEANC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_si_hs`; `ns_pf_si_wpot c g us w0`;
                `ns_pf_si_wpr0 c g pr`;
                `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
         NS_PF_STATE_PROP_8_1_LDOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SI_PRE_REGULAR_PM THEN
    EXISTS_TAC `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  ABBREV_TAC `mc = ns_st_meanc c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                     (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n` THEN
  ABBREV_TAC `W = ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                    (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n` THEN
  SUBGOAL_THEN `!q k. q IN ns_ldom (ns69_h c) ==> ((mc:real^(3,2)finite_sum->real^3) q)$k = &0`
  (LABEL_TAC "z") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "mc" THEN ASM_SIMP_TAC[VEC_COMPONENT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `\q. lift(((mc:real^(3,2)finite_sum->real^3) q)$2)`;
                 `ns_ldom (ns69_h c)`] NS_PF_SI_COP2_ZERO_ON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LIFT_NUM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `\q. lift(((mc:real^(3,2)finite_sum->real^3) q)$3)`;
                 `ns_ldom (ns69_h c)`] NS_PF_SI_COP2_ZERO_ON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LIFT_NUM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_cop_r (ns69_h c) n
      (\q. lift(ns_bchart c n (fstcart q)$1 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                mc q$1 * ns_bchart c n (fstcart q)$2 + mc q$1 * mc q$2 +
                drop ((W:num->num->real^(3,2)finite_sum->real^1) 1 2 q))) p =
    ns_cop_r (ns69_h c) n (W 1 2) p /\
    ns_cop_z (ns69_h c) n
      (\q. lift(ns_bchart c n (fstcart q)$3 * mc q$2 + ns_bchart c n (fstcart q)$2 * mc q$3 +
                mc q$3 * mc q$2 + drop (W 3 2 q))) p =
    ns_cop_z (ns69_h c) n (W 3 2) p /\
    ns_cop_r (ns69_h c) n
      (\q. lift(ns_bchart c n (fstcart q)$1 * mc q$3 + mc q$1 * ns_bchart c n (fstcart q)$3 +
                mc q$1 * mc q$3 + drop (W 1 3 q))) p =
    ns_cop_r (ns69_h c) n (W 1 3) p /\
    ns_cop_z (ns69_h c) n
      (\q. lift(&2 * ns_bchart c n (fstcart q)$3 * mc q$3 + mc q$3 pow 2 + drop (W 3 3 q) +
                drop (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))) p =
    ns_cop_z (ns69_h c) n
      (\q. lift(drop(W 3 3 q) + drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))) p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    W(fun (_,gl) -> let l,r = dest_eq gl in
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; rand(rator l); rand(rator r); `ns_ldom (ns69_h c)`;
                     `p:real^(3,2)finite_sum`] NS_PF_SI_COP_LOCAL)) THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; LIFT_DROP; REAL_POW_2; ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "z" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID; REAL_SUB_RZERO;
              real_div; REAL_SUB_REFL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The auxiliary average commutes with the radial chart operator.           *)
let NS_PF_SI_YMEAN_COPR = prove
 (`!h n (F0:real^(3,2)finite_sum->real^1) x y.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) F0 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> F0 (ns_tshift a p) = F0 p) /\ x IN ns_cdom h
     ==> ns_ymean (ns_cop_r h n F0) x =
         ns_cop_r h n (\p. ns_ymean F0 (fstcart p)) (pastecart x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `F0:real^(3,2)finite_sum->real^1`; `x:real^3`]
         NS_PF_RADIAL_YMEAN_COPR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ns_ymean (F0:real^(3,2)finite_sum->real^1) differentiable at x` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_cdom h` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM] THEN
    MP_TAC(ISPECL [`h:real`; `F0:real^(3,2)finite_sum->real^1`] NS_PF_RANKUPD_YMEAN_SMOOTH) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `F0:real^(3,2)finite_sum->real^1`;
                 `\p:real^(3,2)finite_sum. ns_ymean (F0:real^(3,2)finite_sum->real^1) (fstcart p)`;
                 `x:real^3`] NS_PF_RADIAL_YMEAN_PD1_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MEANFIX_YMEAN_FST_SMOOTH THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`\p:real^(3,2)finite_sum. ns_ymean (F0:real^(3,2)finite_sum->real^1) (fstcart p)`;
                     `z:real^3`; `vec 0:real^2`] NS_PF_RADIAL_YMEAN_CONST) THEN
      REWRITE_TAC[FSTCART_PASTECART]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!y' i. partial_derivative i (\p:real^(3,2)finite_sum. ns_ymean (F0:real^(3,2)finite_sum->real^1) (fstcart p))
                              (pastecart x y') =
           frechet_derivative (ns_ymean F0) (at x) (fstcart (basis i:real^(3,2)finite_sum))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`ns_ymean (F0:real^(3,2)finite_sum->real^1)`; `pastecart (x:real^3) (y':real^2)`; `i:num`]
                  NS_PF_WC_PD_FSTCART) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; ETA_AX] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`partial_derivative 1 (\p:real^(3,2)finite_sum. ns_ymean (F0:real^(3,2)finite_sum->real^1) (fstcart p))`;
                 `x:real^3`; `y:real^2`] NS_PF_RADIAL_YMEAN_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_cop_r; ns_tdir] THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[NS_PF_BM_FSTCART_BASIS; ARITH] THEN
  MP_TAC(ISPECL [`ns_ymean (F0:real^(3,2)finite_sum->real^1)`; `at (x:real^3)`] LINEAR_FRECHET_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP LINEAR_0 th]) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

(* Linearity of the auxiliary average on five smooth scalar rows.           *)
let NS_PF_SI_YMEAN_LIN5 = prove
 (`!h (A:real^(3,2)finite_sum->real^1) B C D E x.
     smooth_map_on (ns_ldom h) A /\ smooth_map_on (ns_ldom h) B /\ smooth_map_on (ns_ldom h) C /\
     smooth_map_on (ns_ldom h) D /\ smooth_map_on (ns_ldom h) E /\ x IN ns_cdom h
     ==> ns_ymean (\q. lift((drop(A q) + drop(B q) + drop(C q)) - (drop(D q) + drop(E q)))) x =
         lift((drop(ns_ymean A x) + drop(ns_ymean B x) + drop(ns_ymean C x)) -
              (drop(ns_ymean D x) + drop(ns_ymean E x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y. (A:real^(3,2)finite_sum->real^1) (pastecart x y)) integrable_on interval[vec 0,vec 1] /\
    (\y. (B:real^(3,2)finite_sum->real^1) (pastecart x y)) integrable_on interval[vec 0,vec 1] /\
    (\y. (C:real^(3,2)finite_sum->real^1) (pastecart x y)) integrable_on interval[vec 0,vec 1] /\
    (\y. (D:real^(3,2)finite_sum->real^1) (pastecart x y)) integrable_on interval[vec 0,vec 1] /\
    (\y. (E:real^(3,2)finite_sum->real^1) (pastecart x y)) integrable_on interval[vec 0,vec 1]`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN
    EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_SUB; LIFT_ADD; LIFT_DROP; ns_ymean] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_SUB; INTEGRABLE_ADD; INTEGRABLE_SUB]);;

let NS_PF_SI_YMEAN_FIBRE_EQ = prove
 (`!(f:real^(3,2)finite_sum->real^N) f' x.
     (!y. f(pastecart x y) = f'(pastecart x y)) ==> ns_ymean f x = ns_ymean f' x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The auxiliary average of a function of the slow point is itself.         *)
let NS_PF_SI_YMEAN_FST = prove
 (`!(f:real^(3,2)finite_sum->real^N) x.
     (!q q'. fstcart q = fstcart q' ==> f q = f q')
     ==> !y. ns_ymean f x = f (pastecart x y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_YMEAN_CONST THEN
  GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART]);;

(* The classes of a family in some class: smoothness and periodicity.        *)
let NS_PF_SI_MCLS_REG = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^N) n.
     ns_mcls c n0 a f /\ n0 <= n
     ==> smooth_map_on (ns_ldom (ns69_h c)) (f n) /\
         (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a ==> f n (ns_tshift a p) = f n p)`,
  REWRITE_TAC[ns_mcls] THEN MESON_TAC[]);;

(* The auxiliary average of a mean residual row (Prop 8.1 shape).           *)
let NS_PF_SI_YMEAN_ROW = prove
 (`!h n a0 (w:real^(3,2)finite_sum->real^1) (zz:real^(3,2)finite_sum->real^1) s x y.
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (ns_ldom h) (\q. lift(inv((fstcart q)$1))) /\
     smooth_map_on (ns_ldom h) w /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> w (ns_tshift a p) = w p) /\
     smooth_map_on (ns_ldom h) zz /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> zz (ns_tshift a p) = zz p) /\
     smooth_map_on (ns_ldom h) s /\
     (!q q'. fstcart q = fstcart q' ==> s q = s q') /\ x IN ns_cdom h
     ==> ns_ymean (\q. lift((drop(ns_cop_r h n w q) + a0 * (inv((fstcart q)$1) * drop(w q)) +
                             drop(ns_cop_z h n zz q)) -
                            (drop(ns_cop_r h n s q) + a0 * (inv((fstcart q)$1) * drop(s q))))) x =
         lift(drop(ns_cop_r h n (\q. lift(drop(ns_ymean w (fstcart q)) - drop(s q))) (pastecart x y)) +
              (a0 * (inv(x$1) * (drop(ns_ymean w x) - drop(s (pastecart x y)))) +
               drop(ns_ymean (ns_cop_z h n zz) x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h) /\ (!q. q IN ns_ldom h ==> &0 < (fstcart q)$1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (x:real^3) (y:real^2) IN ns_ldom h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_ldom h) (ns_cop_r h n (w:real^(3,2)finite_sum->real^1)) /\
    smooth_map_on (ns_ldom h) (ns_cop_z h n (zz:real^(3,2)finite_sum->real^1)) /\
    smooth_map_on (ns_ldom h) (ns_cop_r h n (s:real^(3,2)finite_sum->real^1))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_MU_COP_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(v:real^(3,2)finite_sum->real^1). smooth_map_on (ns_ldom h) v
        ==> smooth_map_on (ns_ldom h) (\q. lift(a0 * (inv((fstcart q)$1) * drop(v q))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_MU_SM_CMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_MU_SM_MUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `\q:real^(3,2)finite_sum. lift(drop(ns_cop_r h n (w:real^(3,2)finite_sum->real^1) q))`;
                 `\q:real^(3,2)finite_sum. lift(a0 * (inv((fstcart q)$1) * drop((w:real^(3,2)finite_sum->real^1) q)))`;
                 `\q:real^(3,2)finite_sum. lift(drop(ns_cop_z h n (zz:real^(3,2)finite_sum->real^1) q))`;
                 `\q:real^(3,2)finite_sum. lift(drop(ns_cop_r h n (s:real^(3,2)finite_sum->real^1) q))`;
                 `\q:real^(3,2)finite_sum. lift(a0 * (inv((fstcart q)$1) * drop((s:real^(3,2)finite_sum->real^1) q)))`;
                 `x:real^3`] NS_PF_SI_YMEAN_LIN5) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  (* the four averaged rows *)
  MP_TAC(ISPECL [`h:real`; `n:num`; `w:real^(3,2)finite_sum->real^1`; `x:real^3`; `y:real^2`]
         NS_PF_SI_YMEAN_COPR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->real^1`; `x:real^3`; `y:real^2`]
         NS_PF_SI_YMEAN_COPR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[NS_PF_RADIAL_FST_TSHIFT];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(\p. ns_ymean (s:real^(3,2)finite_sum->real^1) (fstcart p)) = s` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN
    MP_TAC(ISPECL [`s:real^(3,2)finite_sum->real^1`; `fstcart(q:real^(3,2)finite_sum)`] NS_PF_SI_YMEAN_FST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN
    REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:real^(3,2)finite_sum->real^1. smooth_map_on (ns_ldom h) v
       ==> ns_ymean (\q. lift(a0 * inv((fstcart q)$1) * drop(v q))) x =
           (a0 * inv(x$1)) % ns_ymean v x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\q. lift(a0 * inv((fstcart q)$1) * drop((v:real^(3,2)finite_sum->real^1) q))) =
                  (\q. (\x:real^3. a0 * inv(x$1)) (fstcart q) % v q)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL; LIFT_DROP; REAL_MUL_ASSOC; VECTOR_MUL_ASSOC]; ALL_TAC] THEN
    MP_TAC(ISPECL [`v:real^(3,2)finite_sum->real^1`; `\x:real^3. a0 * inv(x$1)`; `x:real^3`]
                  NS_PF_MEANFIX_YMEAN_CMUL_FST) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN DISJ1_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `ns_ymean (s:real^(3,2)finite_sum->real^1) x = s (pastecart x y)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`s:real^(3,2)finite_sum->real^1`; `x:real^3`] NS_PF_SI_YMEAN_FST) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `ns_ldom h`;
                 `\q:real^(3,2)finite_sum. lift(drop(ns_ymean (w:real^(3,2)finite_sum->real^1) (fstcart q)) -
                                               drop((s:real^(3,2)finite_sum->real^1) q))`;
                 `s:real^(3,2)finite_sum->real^1`;
                 `\p:real^(3,2)finite_sum. ns_ymean (w:real^(3,2)finite_sum->real^1) (fstcart p)`;
                 `pastecart (x:real^3) (y:real^2)`] NS_PF_MU_COPS_ADD_LOC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[LIFT_SUB; LIFT_DROP] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_MEANFIX_YMEAN_FST_SMOOTH THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_DROP] THEN VECTOR_ARITH_TAC];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)])] THEN
  REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC);;

(* A class lemma for the averaged rows: cop_r D + a0 (1/R) D + <cop_z zz>.  *)
let NS_PF_SI_YROW_CLASS = prove
 (`!(c:ns69ctx) n0 a0 (d:num->real^(3,2)finite_sum->real) (zz:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 4 <= n0 /\
     ns_mcls c n0 (&3 / &2 - &2 * ns_kap) (\n q. lift(d n q)) /\
     ns_mcls c n0 (&1 / &5) zz
     ==> ns_mcls c n0 (&6 / &5)
           (\n p. lift(drop(ns_cop_r (ns69_h c) n (\q. lift(d n q)) p) +
                       (a0 * (inv((fstcart p)$1) * d n p) +
                        drop(ns_ymean (ns_cop_z (ns69_h c) n (zz n)) (fstcart p)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `(&3 / &2 - &2 * ns_kap) - ns_kap` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LCOPR THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `(&3 / &2 - &2 * ns_kap) + &0` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_MU_MCLS_BMUL THEN ASM_SIMP_TAC[NS_PF_BM_INVR];
      REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1 / &5 + &1` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LDROP THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `&1 / &5 + &1`;
                     `\n. ns_cop_z (ns69_h c) n ((zz:num->real^(3,2)finite_sum->real^1) n)`]
             NS_PF_RADIAL_MCLS_YMEAN) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `&1 / &5`; `zz:num->real^(3,2)finite_sum->real^1`]
             NS_PF_CLASSES_MCLS_OPS) THEN
      ASM_SIMP_TAC[];
      REAL_ARITH_TAC]]);;

(* Statement B2 for the pre-state data.                                     *)
let NS_PF_SI_PRE_B2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 k.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ (k = 1 \/ k = 2)
     ==> ns_mcls c (ns69g_n0 g) (&3 / &2 - &2 * ns_kap)
           (\n p. lift(drop(ns_ymean (ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                        (\q:real^(3,2)finite_sum. vec 0:real^1)
                                        (\q:real^(3,2)finite_sum. vec 0:real^1) n 1 (k + 1))
                                     (fstcart p)) -
                       ns_beps (ns69_h c) n * ns_T0star c (fstcart p)$k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `ns_pf_si_b2 c g us` MP_TAC THENL [ASM_MESON_TAC[ns_pf_si_ctx]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_si_b2] THEN DISCH_THEN(MP_TAC o SPECL
   [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `k:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\lab (m:int) i q. if m = &1 \/ m = --(&1)
                       then ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                       (ns_lnorm c g us lab q)
                                       (\j. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m j q) i
                       else Cx(&0)) = ns_pf_si_wpot c g us w0`
    (fun th -> REWRITE_TAC[th; GSYM ns_pf_si_hs]) THEN
  REWRITE_TAC[FUN_EQ_THM; ns_pf_si_wpot]);;

(* The classes of the ingredients of the mean residual rows of the pre-state. *)
let NS_PF_SI_PRE_ROWS_INGR = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr pm.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr /\
     ns_pf_si_pmok0 c g us w0 pr pm
     ==> (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                ==> ns_mcls c (ns69g_n0 g) (&1)
                      (\n q. lift(drop(ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                         (\p:real^(3,2)finite_sum. vec 0:real^1)
                                         (\p:real^(3,2)finite_sum. vec 0:real^1) n i j q)))) /\
         (!k. k = 1 \/ k = 2 ==> ns_mcls c (ns69g_n0 g) (&1) (\n q. lift(ns_bstress c n (fstcart q)$k))) /\
         ns_mcls c (ns69g_n0 g) (&1 - ns_kap)
           (\n q. lift(drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_MU_MCLS_LDROP THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_SI_PRE_COV_C THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `k:num`] NS_PF_BSTRESS_CLASSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; SIMP_TAC[]];
    MATCH_MP_TAC NS_PF_MU_MCLS_LDROP THEN REWRITE_TAC[ETA_AX; GSYM ns_Mcls] THEN
    UNDISCH_TAC `ns_pf_si_pmok0 c g us w0 pr pm` THEN SIMP_TAC[ns_pf_si_pmok0]]);;

let NS_PF_SI_PRE_MRES_CLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr pm.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr /\
     ns_pf_si_pmok0 c g us w0 pr pm
     ==> ns_mcls c (ns69g_n0 g) (&1 - ns_kap)
           (\n p. lift(ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                                  (\p. vec 0) (\p. vec 0) pm n p$2)) /\
         ns_mcls c (ns69g_n0 g) (&1 - ns_kap)
           (\n p. lift(ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                                  (\p. vec 0) (\p. vec 0) pm n p$3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_ROWS_INGR) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `W = \n. ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                       (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n` THEN
  SUBGOAL_THEN `!n. ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                       (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n =
                    (W:num->num->num->real^(3,2)finite_sum->real^1) n`
    (LABEL_TAC "Weq") THENL [EXPAND_TAC "W" THEN REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "Weq" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "W") (CONJUNCTS_THEN2 (LABEL_TAC "S") (LABEL_TAC "P"))) THEN
  SUBGOAL_THEN `!x. ns_mcls c (ns69g_n0 g) (&1) (\n q. lift(x n q))
                    ==> ns_mcls c (ns69g_n0 g) (&1 - ns_kap) (\n q. lift(inv((fstcart q)$1) * x n q))`
  (LABEL_TAC "R") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1 + &0` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_BMUL THEN ASM_SIMP_TAC[NS_PF_BM_INVR];
      REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. ns_mcls c (ns69g_n0 g) (&1) (\n q. lift(x n q))
                    ==> ns_mcls c (ns69g_n0 g) (&1 - ns_kap)
                          (\n q. lift(drop(ns_cop_z (ns69_h c) n (\q. lift(x n q)) q)))`
  (LABEL_TAC "Z") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1 + &1` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LCOPZ THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THENL
   [EXISTS_TAC
     `\n q. lift((drop(ns_cop_r (ns69_h c) n (\q. lift(drop((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 2 q))) q) +
                 &2 * (inv((fstcart q)$1) * drop(W n 1 2 q)) +
                 drop(ns_cop_z (ns69_h c) n (\q. lift(drop(W n 3 2 q))) q)) -
                (drop(ns_cop_r (ns69_h c) n (\q. lift(ns_bstress c n (fstcart q)$1)) q) +
                 &2 * (inv((fstcart q)$1) * ns_bstress c n (fstcart q)$1)))`;
    EXISTS_TAC
     `\n q. lift((drop(ns_cop_r (ns69_h c) n (\q. lift(drop((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 3 q))) q) +
                 inv((fstcart q)$1) * drop(W n 1 3 q) +
                 drop(ns_cop_z (ns69_h c) n
                        (\q. lift(drop(W n 3 3 q) +
                                  drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))) q)) -
                (drop(ns_cop_r (ns69_h c) n (\q. lift(ns_bstress c n (fstcart q)$2)) q) +
                 inv((fstcart q)$1) * ns_bstress c n (fstcart q)$2))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_MCLS_LSUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC NS_PF_MU_MCLS_LCMUL THEN ASM_REWRITE_TAC[]) THEN
    FIRST [MATCH_MP_TAC NS_PF_MU_MCLS_LCOPR THEN ASM_SIMP_TAC[ARITH] THEN NO_TAC;
           USE_THEN "R" MATCH_MP_TAC THEN ASM_SIMP_TAC[ARITH] THEN NO_TAC;
           USE_THEN "Z" MATCH_MP_TAC THEN ASM_SIMP_TAC[ARITH] THEN NO_TAC];
    ALL_TAC;
    MATCH_MP_TAC NS_PF_MU_MCLS_LSUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
    FIRST [MATCH_MP_TAC NS_PF_MU_MCLS_LCOPR THEN ASM_SIMP_TAC[ARITH] THEN NO_TAC;
           USE_THEN "R" MATCH_MP_TAC THEN ASM_SIMP_TAC[ARITH] THEN NO_TAC;
           ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `(&1 - ns_kap) + &1` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LCOPZ THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1` THEN
      ASM_SIMP_TAC[ARITH] THEN REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
      REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_MRES_EQ) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  USE_THEN "Weq" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* The averaged tangential rows of the pre-state (from the Prop 8.1 rows).  *)
let NS_PF_SI_PRE_YM_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr pm n p.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr /\
     ns_pf_si_pmok0 c g us w0 pr pm /\ ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> let W = ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                           (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n
         and mr = ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                             (\p. vec 0) (\p. vec 0) pm n
         and Z3 = \q:real^(3,2)finite_sum.
                    lift(drop(ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                        (\p:real^(3,2)finite_sum. vec 0:real^1)
                                        (\p:real^(3,2)finite_sum. vec 0:real^1) n 3 3 q) +
                         drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q)) in
         ns_ymean (\q. lift(mr q$2)) (fstcart p) =
         lift(drop(ns_cop_r (ns69_h c) n
                     (\q:real^(3,2)finite_sum. lift(drop(ns_ymean (W 1 2) (fstcart q)) -
                                                    ns_bstress c n (fstcart q)$1)) p) +
              (&2 * (inv((fstcart p)$1) * (drop(ns_ymean (W 1 2) (fstcart p)) - ns_bstress c n (fstcart p)$1)) +
               drop(ns_ymean (ns_cop_z (ns69_h c) n (W 3 2)) (fstcart p)))) /\
         ns_ymean (\q. lift(mr q$3)) (fstcart p) =
         lift(drop(ns_cop_r (ns69_h c) n
                     (\q:real^(3,2)finite_sum. lift(drop(ns_ymean (W 1 3) (fstcart q)) -
                                                    ns_bstress c n (fstcart q)$2)) p) +
              (&1 * (inv((fstcart p)$1) * (drop(ns_ymean (W 1 3) (fstcart p)) - ns_bstress c n (fstcart p)$2)) +
               drop(ns_ymean (ns_cop_z (ns69_h c) n Z3) (fstcart p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_ROWS_INGR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "W") (CONJUNCTS_THEN2 (LABEL_TAC "S") (LABEL_TAC "P"))) THEN
  ABBREV_TAC `W = ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                    (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n` THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
          ==> smooth_map_on (ns_ldom (ns69_h c)) ((W:num->num->real^(3,2)finite_sum->real^1) i j) /\
              (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a ==> W i j (ns_tshift a p) = W i j p)`
  (LABEL_TAC "Wr") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "W" THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&1`;
                   `\n (q:real^(3,2)finite_sum). lift(drop(ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                   (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n i j q))`;
                   `n:num`] NS_PF_SI_MCLS_REG) THEN
    ASM_SIMP_TAC[LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (\q:real^(3,2)finite_sum. lift(inv((fstcart q)$1)))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`] NS_PF_BM_INVR) THEN
    ASM_REWRITE_TAC[ns_pf_mu_mult] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k = 1 \/ k = 2
                    ==> smooth_map_on (ns_ldom (ns69_h c)) (\q:real^(3,2)finite_sum. lift(ns_bstress c n (fstcart q)$k))`
  (LABEL_TAC "Sr") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&1`;
                   `\n (q:real^(3,2)finite_sum). lift(ns_bstress c n (fstcart q)$k)`; `n:num`]
           NS_PF_SI_MCLS_REG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN SIMP_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`] NS_PF_SI_PRE_MRES_EQ) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  DISCH_THEN(LABEL_TAC "EQ") THEN
  SUBGOAL_THEN
   `!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a
          ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1) (ns_tshift a p) =
              ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&1 - ns_kap`;
                   `\n (q:real^(3,2)finite_sum). lift(drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))`;
                   `n:num`] NS_PF_SI_MCLS_REG) THEN
    ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_ldom (ns69_h c))
      (\q:real^(3,2)finite_sum. lift(drop((W:num->num->real^(3,2)finite_sum->real^1) 3 3 q) +
                                     drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))) /\
    (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a
           ==> (\q:real^(3,2)finite_sum. lift(drop((W:num->num->real^(3,2)finite_sum->real^1) 3 3 q) +
                                     drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))) (ns_tshift a p) =
               (\q:real^(3,2)finite_sum. lift(drop(W 3 3 q) +
                                     drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))) p)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&1 - ns_kap`;
                   `\n (q:real^(3,2)finite_sum).
                      lift(drop(ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                  (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n 3 3 q) +
                           drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))`; `n:num`]
           NS_PF_SI_MCLS_REG) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1` THEN
      ASM_SIMP_TAC[ARITH] THEN REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`; `n:num`; `&2`; `(W:num->num->real^(3,2)finite_sum->real^1) 1 2`;
                   `(W:num->num->real^(3,2)finite_sum->real^1) 3 2`;
                   `\q:real^(3,2)finite_sum. lift(ns_bstress c n (fstcart q)$1)`;
                   `fstcart(p:real^(3,2)finite_sum)`; `sndcart(p:real^(3,2)finite_sum)`] NS_PF_SI_YMEAN_ROW) THEN
    REWRITE_TAC[PASTECART_FST_SND] THEN BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH] THEN USE_THEN "Sr" (MP_TAC o SPEC `1`) THEN SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)];
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `&1`; `(W:num->num->real^(3,2)finite_sum->real^1) 1 3`;
                   `\q:real^(3,2)finite_sum.
                      lift(drop((W:num->num->real^(3,2)finite_sum->real^1) 3 3 q) +
                           drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))`;
                   `\q:real^(3,2)finite_sum. lift(ns_bstress c n (fstcart q)$2)`;
                   `fstcart(p:real^(3,2)finite_sum)`; `sndcart(p:real^(3,2)finite_sum)`] NS_PF_SI_YMEAN_ROW) THEN
    REWRITE_TAC[PASTECART_FST_SND] THEN BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH] THEN USE_THEN "Sr" (MP_TAC o SPEC `2`) THEN SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)]] THEN
  MATCH_MP_TAC NS_PF_SI_YMEAN_FIBRE_EQ THEN X_GEN_TAC `y:real^2` THEN BETA_TAC THEN
  SUBGOAL_THEN `pastecart (fstcart(p:real^(3,2)finite_sum)) (y:real^2) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
    ALL_TAC; ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  USE_THEN "EQ" (fun th -> MP_TAC(MATCH_MP (SPEC `pastecart (fstcart(p:real^(3,2)finite_sum)) (y:real^2)` th)
                     (ASSUME `pastecart (fstcart(p:real^(3,2)finite_sum)) (y:real^2) IN ns_ldom (ns69_h c)`))) THEN
  REWRITE_TAC[FSTCART_PASTECART] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT2 th]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[real_div; LIFT_DROP] THEN REAL_ARITH_TAC);;

let NS_PF_SI_PRE_MRES_YM = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr pm.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr /\
     ns_pf_si_pmok0 c g us w0 pr pm
     ==> ns_mcls c (ns69g_n0 g) (&6 / &5)
           (\n p. ns_ymean (\q. lift(ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                                (ns_pf_si_wpr0 c g pr) (\p. vec 0) (\p. vec 0) pm n q$2))
                           (fstcart p)) /\
         ns_mcls c (ns69g_n0 g) (&6 / &5)
           (\n p. ns_ymean (\q. lift(ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                                (ns_pf_si_wpr0 c g pr) (\p. vec 0) (\p. vec 0) pm n q$3))
                           (fstcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_ROWS_INGR) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `W = \n. ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                       (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n` THEN
  SUBGOAL_THEN `!n. ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                       (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n =
                    (W:num->num->num->real^(3,2)finite_sum->real^1) n`
    (LABEL_TAC "Weq") THENL [EXPAND_TAC "W" THEN REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "Weq" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "W") (CONJUNCTS_THEN2 (LABEL_TAC "S") (LABEL_TAC "P"))) THEN
  SUBGOAL_THEN
   `!n i j. ns69g_n0 g <= n /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
            ==> smooth_map_on (ns_ldom (ns69_h c)) ((W:num->num->num->real^(3,2)finite_sum->real^1) n i j) /\
                (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a ==> W n i j (ns_tshift a p) = W n i j p)`
  (LABEL_TAC "Wr") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&1`;
                   `\n (q:real^(3,2)finite_sum). lift(drop((W:num->num->num->real^(3,2)finite_sum->real^1) n i j q))`; `n:num`]
           NS_PF_SI_MCLS_REG) THEN
    ASM_SIMP_TAC[LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ns69g_n0 g <= n
                    ==> smooth_map_on (ns_ldom (ns69_h c)) (\q:real^(3,2)finite_sum. lift(inv((fstcart q)$1)))`
  (LABEL_TAC "Ri") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`] NS_PF_BM_INVR) THEN
    ASM_REWRITE_TAC[ns_pf_mu_mult] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THEN
    EXISTS_TAC `\n (p:real^(3,2)finite_sum).
                  lift(drop(ns_cop_r (ns69_h c) n
                              (\q:real^(3,2)finite_sum. lift(drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 2) (fstcart q)) -
                                                             ns_bstress c n (fstcart q)$1)) p) +
                       (&2 * (inv((fstcart p)$1) *
                              (drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 2) (fstcart p)) - ns_bstress c n (fstcart p)$1)) +
                        drop(ns_ymean (ns_cop_z (ns69_h c) n ((W:num->num->num->real^(3,2)finite_sum->real^1) n 3 2)) (fstcart p))))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&2`;
                     `\n (q:real^(3,2)finite_sum). drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 2) (fstcart q)) -
                                                   ns_bstress c n (fstcart q)$1`;
                     `\n. (W:num->num->num->real^(3,2)finite_sum->real^1) n 3 2`] NS_PF_SI_YROW_CLASS) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\n (q:real^(3,2)finite_sum). lift(drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 2) (fstcart q)) -
                                            ns_bstress c n (fstcart q)$1)) =
          (\n (q:real^(3,2)finite_sum). lift((drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 2) (fstcart q)) -
                                              ns_beps (ns69_h c) n * ns_T0star c (fstcart q)$1) -
                                             (ns_bstress c n (fstcart q)$1 -
                                              ns_beps (ns69_h c) n * ns_T0star c (fstcart q)$1)))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
                          ALL_TAC] THEN
        MATCH_MP_TAC NS_PF_MU_MCLS_LSUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                        `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `1`]
                 NS_PF_SI_PRE_B2) THEN
          ASM_REWRITE_TAC[ARITH] THEN USE_THEN "Weq" (fun th -> REWRITE_TAC[th]);
          MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&2` THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `1`] NS_PF_BSTRESS_CLASSES) THEN
            ASM_SIMP_TAC[ARITH];
            REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC]];
        MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [USE_THEN "W" (MP_TAC o SPECL [`3`; `2`]) THEN REWRITE_TAC[ARITH; LIFT_DROP; ETA_AX];
                        REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                  `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_SI_PRE_YM_EQ) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
    USE_THEN "Weq" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]);
    MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THEN
    EXISTS_TAC `\n (p:real^(3,2)finite_sum).
                  lift(drop(ns_cop_r (ns69_h c) n
                              (\q:real^(3,2)finite_sum. lift(drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 3) (fstcart q)) -
                                                             ns_bstress c n (fstcart q)$2)) p) +
                       (&1 * (inv((fstcart p)$1) *
                              (drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 3) (fstcart p)) - ns_bstress c n (fstcart p)$2)) +
                        drop(ns_ymean (ns_cop_z (ns69_h c) n (\q:real^(3,2)finite_sum. lift(drop((W:num->num->num->real^(3,2)finite_sum->real^1) n 3 3 q) + drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q)))) (fstcart p))))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&1`;
                     `\n (q:real^(3,2)finite_sum). drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 3) (fstcart q)) -
                                                   ns_bstress c n (fstcart q)$2`;
                     `\n. \q:real^(3,2)finite_sum. lift(drop((W:num->num->num->real^(3,2)finite_sum->real^1) n 3 3 q) + drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))`] NS_PF_SI_YROW_CLASS) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\n (q:real^(3,2)finite_sum). lift(drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 3) (fstcart q)) -
                                            ns_bstress c n (fstcart q)$2)) =
          (\n (q:real^(3,2)finite_sum). lift((drop(ns_ymean ((W:num->num->num->real^(3,2)finite_sum->real^1) n 1 3) (fstcart q)) -
                                              ns_beps (ns69_h c) n * ns_T0star c (fstcart q)$2) -
                                             (ns_bstress c n (fstcart q)$2 -
                                              ns_beps (ns69_h c) n * ns_T0star c (fstcart q)$2)))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
                          ALL_TAC] THEN
        MATCH_MP_TAC NS_PF_MU_MCLS_LSUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                        `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `2`]
                 NS_PF_SI_PRE_B2) THEN
          ASM_REWRITE_TAC[ARITH] THEN USE_THEN "Weq" (fun th -> REWRITE_TAC[th]);
          MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&2` THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `2`] NS_PF_BSTRESS_CLASSES) THEN
            ASM_SIMP_TAC[ARITH];
            REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC]];
        MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1 - ns_kap` THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `&1` THEN
          ASM_SIMP_TAC[ARITH] THEN REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
          REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                  `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                  `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_SI_PRE_YM_EQ) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
    USE_THEN "Weq" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])]);;

(* The tangential mean residuals of the pre-state and their auxiliary       *)
(* averages (9.11).                                                          *)
let NS_PF_SI_PRE_MRES = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr pm.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr /\
     ns_pf_si_pmok0 c g us w0 pr pm
     ==> ns_mcls c (ns69g_n0 g) (&1 - ns_kap)
           (\n p. lift(ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                                  (\p. vec 0) (\p. vec 0) pm n p$2)) /\
         ns_mcls c (ns69g_n0 g) (&1 - ns_kap)
           (\n p. lift(ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                                  (\p. vec 0) (\p. vec 0) pm n p$3)) /\
         ns_mcls c (ns69g_n0 g) (&6 / &5)
           (\n p. ns_ymean (\q. lift(ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                                (ns_pf_si_wpr0 c g pr) (\p. vec 0) (\p. vec 0) pm n q$2))
                           (fstcart p)) /\
         ns_mcls c (ns69g_n0 g) (&6 / &5)
           (\n p. ns_ymean (\q. lift(ns_st_mres c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                                (ns_pf_si_wpr0 c g pr) (\p. vec 0) (\p. vec 0) pm n q$3))
                           (fstcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_MRES_CLS) THEN MP_TAC(SPEC_ALL NS_PF_SI_PRE_MRES_YM) THEN
  ASM_SIMP_TAC[]);;

print_string "NS_PF_SI_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: the remainder clause (R) of the pre-state, from              *)
(* NS_PF_S1_R_NEW (ns_pf_s1_rnew.ml).  The OLD state is the base alone:      *)
(* harmonics {1, -1}, zero waves, zero means, zero mean pressure; its        *)
(* residual is axisymmetric, so (R) holds with zero amplitudes               *)
(* (NS_PF_SI_OLD_R, by the equivariance toolkit ns_pf_step_meanup.ml).  One  *)
(* P9.1 pair at m = 1 (the primary pulse t, pr of NS_PF_PRIM_PULSE with zero *)
(* source) gives the new waves; on the labels they are the primary curl      *)
(* potentials ns_pf_si_wpot and the cut pulse pressures ns_pf_si_wpr0        *)
(* (NS_PF_SI_NP_EQ, NS_PF_SI_NPR_EQ).  The new harmonic set is {1, -1} UNION *)
(* {2, -2} = ns_pf_si_hs; F2 gives the self-interaction at +-2; the mean     *)
(* cross terms and the old-wave terms vanish.                                *)
(* ========================================================================= *)

(* The bodies of the context are those of the unit ns_pf_s1_rnew.          *)
let NS_PF_SI_S1_BODIES = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     (ns_pf_si_p91 c g us <=> ns_pf_s1_p91 c g us) /\ (ns_pf_si_f2 c g us <=> ns_pf_s1_f2 c g us)`,
  REWRITE_TAC[ns_pf_si_p91; ns_pf_s1_p91; ns_pf_si_f2; ns_pf_s1_f2]);;

(* The old harmonic set and the new one.                                    *)
let NS_PF_SI_HS1_FACTS = prove
 (`FINITE {&1:int, --(&1)} /\ ~(&0 IN {&1:int, --(&1)}) /\
   (!m:int. m IN {&1, --(&1)} ==> --m IN {&1, --(&1)})`,
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let NS_PF_SI_H12_INIT = prove
 (`ns_pf_s1_H12 {&1:int, --(&1)} = {&2, --(&2)} /\
   {&1:int, --(&1)} UNION ns_pf_s1_H12 {&1, --(&1)} = ns_pf_si_hs`,
  SUBGOAL_THEN `ns_pf_s1_H12 {&1:int, --(&1)} = {&2, --(&2)}` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_s1_H12; EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:int` THEN EQ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_INT_ARITH_TAC;
      STRIP_TAC THENL
       [MAP_EVERY EXISTS_TAC [`&1:int`; `&1:int`]; MAP_EVERY EXISTS_TAC [`--(&1):int`; `--(&1):int`]] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV];
    REWRITE_TAC[ns_pf_si_hs; EXTENSION; IN_UNION; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]]);;

(* Zero families and fields.                                                *)
let NS_PF_SI_WCUT_CX0 = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha.
     ns_wcls_cut c g P alpha (\lab:num#(int#int#int)#bool. \p:real^(3,2)finite_sum. Cx(&0))`,
  REWRITE_TAC[GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO]);;

let NS_PF_SI_WF_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a (z:real^(3,1)finite_sum) (y:real^2).
     ns_wave_field c g us Hs a
       (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) z y = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wave_field] THEN BETA_TAC THEN
  SUBGOAL_THEN `!Phi (x:real^3). ns_wave_term Phi (\i:num. Cx(&0)) x = vec 0`
    (fun th -> REWRITE_TAC[th; VSUM_0; VECTOR_MUL_RZERO]) THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN BETA_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0]);;

let NS_PF_SI_ZERO_FIELDS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) h.
     ns_wave_pot c g us Hs (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) =
       (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3) /\
     ns_gcurl h (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3) = (\z y. vec 0) /\
     ns_wave_pr c g us Hs (\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0)) =
       (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN
  REWRITE_TAC[ns_wave_pot; NS_PF_SI_WF_ZERO; NS_PF_MU_GCURL_ZERO] THEN
  REWRITE_TAC[ns_wave_pr] THEN BETA_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; RE_CX; SUM_0; REAL_MUL_RZERO; LIFT_NUM]);;

let NS_PF_SI_X_ZERO = prove
 (`!h (W:real^(3,1)finite_sum->real^2->real^3).
     ns_pf_s1_X h (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3) W = (\z y. vec 0) /\
     ns_pf_s1_X h W (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3) = (\z y. vec 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_pf_s1_X] THEN BETA_TAC THEN
  REWRITE_TAC[VEC_COMPONENT; VECTOR_MUL_LZERO; NS_PF_MU_GP_ZERO; VECTOR_MUL_RZERO; VSUM_0;
              VECTOR_ADD_LID]);;

let NS_PF_SI_V_ZERO = prove
 (`!c:ns69ctx. ns_pf_s1_V c (\p:real^(3,2)finite_sum. vec 0:real^1) (\p. vec 0) =
               (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3)`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_s1_V] THEN BETA_TAC THEN
  REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; NS_PF_MU_GCURL_ZERO; VECTOR_ADD_RID]);;

let NS_PF_SI_PHYS_ZERO_FLAT = prove
 (`!h qb. ns_pf_s1_flat h qb (ns_phys h (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_phys h (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3) = (\z. vec 0)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_phys]; REWRITE_TAC[NS_PF_S1_FLAT_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The old state: the base alone.                                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SI_OLD_REG = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns_st_regular c g us {&1, --(&1)}
       (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0))
       (\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0))
       (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)
       (\p:real^(3,2)finite_sum. vec 0:real^1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_st_regular; NS_PF_SI_HS1_FACTS] THEN BETA_TAC THEN
  REWRITE_TAC[NS_PF_SI_WCUT_CX0; IN_INSERT; NOT_IN_EMPTY] THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

(* The residual of the old state is rotation equivariant off the axis.      *)
let NS_PF_SI_OLD_EQUIV = prove
 (`!(c:ns69ctx) (g:ns69geo) us cc ss (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ cc pow 2 + ss pow 2 = &1 /\ pastecart z y IN ns_pf_mu_Sd c g
     ==> ns_st_res c g us {&1, --(&1)}
           (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0))
           (\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0))
           (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)
           (\p:real^(3,2)finite_sum. vec 0:real^1) (ns_rot cc ss z) y =
         ns_rot3 cc ss
           (ns_st_res c g us {&1, --(&1)}
              (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0))
              (\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0))
              (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)
              (\p:real^(3,2)finite_sum. vec 0:real^1) z y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_MU_SD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(SPEC `c:ns69ctx` NS_PF_MU_BASE_EQUIV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  (* smoothness of the old velocity and pressure on Sd *)
  MP_TAC(BETA_RULE(ISPECL
    [`c:ns69ctx`; `g:ns69geo`; `us:real`; `{&1:int, --(&1)}`;
     `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`;
     `\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0)`;
     `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
     `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
     `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`]
    NS_PF_MU_PIECES_SMOOTH)) THEN
  REWRITE_TAC[VECTOR_ADD_LID; NS_PF_SI_OLD_REG] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  (* the old velocity is the mean velocity field M of the toolkit *)
  SUBGOAL_THEN
   `!z y. ns_pf_mu_M c g us {&1:int, --(&1)}
            (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0))
            (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) z y =
          ns_st_vel c g us {&1:int, --(&1)}
            (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0))
            (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) z y`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_mu_M; ns_pf_mu_W; NS_PF_SI_ZERO_FIELDS] THEN BETA_TAC THEN
    REWRITE_TAC[VECTOR_SUB_RZERO];
    ALL_TAC] THEN
  (* the old pressure is the base pressure *)
  SUBGOAL_THEN
   `!z y. ns_st_pr c g us {&1:int, --(&1)}
            (\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0))
            (\p:real^(3,2)finite_sum. vec 0:real^1) z y = ns69_pB c z`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_st_pr; NS_PF_SI_ZERO_FIELDS] THEN BETA_TAC THEN REWRITE_TAC[VECTOR_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`ns69_h c`;
     `ns_st_vel c g us {&1:int, --(&1)}
        (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0))
        (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)`;
     `ns_st_pr c g us {&1:int, --(&1)}
        (\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0))
        (\p:real^(3,2)finite_sum. vec 0:real^1)`;
     `ns_pf_mu_Sd c g`] NS_PF_TOOLS_GRES_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`cc':real`; `ss':real`; `z':real^(3,1)finite_sum`; `y':real^2`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_MU_SD_POINT) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_forall(concl th) && can (find_term ((=) `ns_pf_mu_M`)) (concl th)
                              then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      MATCH_MP_TAC NS_PF_MU_M_EQUIV THEN
      MAP_EVERY EXISTS_TAC [`\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0)`;
                            `\p:real^(3,2)finite_sum. vec 0:real^1`] THEN
      ASM_REWRITE_TAC[NS_PF_SI_OLD_REG];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`cc:real`; `ss:real`; `z:real^(3,1)finite_sum`; `y:real^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MU_SD_POINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_st_res] THEN BETA_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MATCH_MP LINEAR_SUB (SPECL [`cc:real`; `ss:real`] NS_PF_TOOLS_ROT3_LINEAR)]);;

(* The remainder clause (R) of the old state, with zero amplitudes: its      *)
(* residual equals its angular mean (off the axis by equivariance, on the   *)
(* axis by continuity).                                                      *)
let NS_PF_SI_OLD_R = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns_pf_s1_flat (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
           (ns_phys (ns69_h c)
              (\z y. ns_st_res c g us {&1, --(&1)}
                       (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0))
                       (\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0))
                       (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)
                       (\p:real^(3,2)finite_sum. vec 0:real^1) z y -
                     ns_amean (ns_st_res c g us {&1, --(&1)}
                       (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0))
                       (\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0))
                       (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1)
                       (\p:real^(3,2)finite_sum. vec 0:real^1)) z y -
                     ns_wave_field c g us {&1, --(&1)} (&2 * ns_aexp (ns69_h c) + &1 / &2)
                       (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) z y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* smoothness (NS_PF_STATE_RES_SMOOTH for the old state) *)
  MP_TAC(ISPECL
    [`c:ns69ctx`; `g:ns69geo`; `us:real`; `{&1:int, --(&1)}`;
     `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`;
     `\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0)`;
     `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
     `\p:real^(3,2)finite_sum. vec 0:real^1`;
     `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`]
    NS_PF_STATE_RES_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_SI_OLD_REG; NS_PF_CORE_MCLS_VIEW_ZERO] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `&0` THEN REWRITE_TAC[NS_PF_SI_WCUT_CX0];
    DISCH_TAC] THEN
  MATCH_MP_TAC NS_PF_S1_FLAT_EQ THEN EXISTS_TAC `\z:real^(3,1)finite_sum. vec 0:real^3` THEN
  ASM_REWRITE_TAC[NS_PF_S1_FLAT_ZERO] THEN BETA_TAC THEN
  MATCH_MP_TAC NS_PF_S1_AXIS_DENSE THEN
  ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; SMOOTH_MAP_ON_CONTINUOUS_ON; ETA_AX] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  REWRITE_TAC[ns_phys; NS_PF_SI_WF_ZERO; VECTOR_SUB_RZERO] THEN
  MATCH_MP_TAC(VECTOR_ARITH `b = a ==> a - b = vec 0:real^3`) THEN
  MATCH_MP_TAC NS_PF_MU_AXI_MEAN_AT THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_SI_OLD_EQUIV THEN ASM_SIMP_TAC[NS_PF_MU_SD_LD]);;

(* ------------------------------------------------------------------------- *)
(* The new waves of the pair at m = 1 are the pre-state waves.              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SI_CURLPOT_CMUL = prove
 (`!kk (n:real^3) (t:num->complex) a i.
     Cx a * ns_curlpot kk n t i = ns_curlpot kk n (\j. Cx a * t j) i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_curlpot; ns_ccross] THEN BETA_TAC THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

(* On the labels, the curl potentials of the cut pulse are the primary ones. *)
let NS_PF_SI_NP_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     (!lab i p. lab IN ns_labels c g
                ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * t lab i p =
                    w0 lab (&1) i p) /\
     (!lab i p. cnj(w0 lab (&1) i p) = w0 lab (&1) i p) /\
     (!lab i p. w0 lab (--(&1)) i p = w0 lab (&1) i p)
     ==> !lab k i p. lab IN ns_labels c g
                     ==> Cx(&0) + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab k i p =
                         ns_pf_si_wpot c g us w0 lab k i p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "psi") (CONJUNCTS_THEN2 (LABEL_TAC "re") (LABEL_TAC "neg"))) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
    ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int (&1)) (ns_lnorm c g us lab p)
               (\k'. t lab k' p) i =
    ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int (&1)) (ns_lnorm c g us lab p)
               (\j. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (&1) j p) i`
  (LABEL_TAC "one") THENL
   [REWRITE_TAC[NS_PF_SI_CURLPOT_CMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN X_GEN_TAC `j:num` THEN
    USE_THEN "psi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_s1_np; ns_pf_s1_cut; ns_pf_si_wpot; IN_INSERT; NOT_IN_EMPTY] THEN BETA_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_LID] THEN
  ASM_CASES_TAC `k = &1:int` THENL
   [ASM_REWRITE_TAC[INT_ABS_NUM] THEN USE_THEN "one" ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `k = --(&1):int` THENL
   [ASM_REWRITE_TAC[INT_ABS_NUM; INT_ABS_NEG; INT_ARITH `~(--(&1):int = &1)`] THEN
    USE_THEN "one" SUBST1_TAC THEN
    USE_THEN "neg" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[int_neg_th; REAL_MUL_RNEG] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_PF_SI_CURLPOT_NEG THEN BETA_TAC THEN USE_THEN "re" (fun th -> REWRITE_TAC[th]);
    ASM_REWRITE_TAC[]]);;

(* The wave field only sees the amplitudes on the labels.                   *)
let NS_PF_SI_WAVE_FIELD_LAB = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f' z y.
     (!lab m i p. lab IN ns_labels c g /\ m IN Hs ==> f' lab m i p = f lab m i p)
     ==> ns_wave_field c g us Hs a f' z y = ns_wave_field c g us Hs a f z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
  REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  BETA_TAC THEN ASM_SIMP_TAC[]);;

(* The cut pulse pressures of the pair are the pre-state pressures.         *)
let NS_PF_SI_NPR_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     (\lab m p. Cx(&0) + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p) = ns_pf_si_wpr0 c g pr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `k:int`; `p:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[ns_pf_s1_npr; ns_pf_s1_cpr; ns_pf_si_wpr0; IN_INSERT; NOT_IN_EMPTY] THEN BETA_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_LID] THEN
  ASM_CASES_TAC `k = &1:int` THENL [ASM_REWRITE_TAC[INT_ABS_NUM]; ALL_TAC] THEN
  ASM_CASES_TAC `k = --(&1):int` THENL
   [ASM_REWRITE_TAC[INT_ABS_NUM; INT_ABS_NEG; INT_ARITH `~(--(&1):int = &1)`];
    ASM_REWRITE_TAC[]]);;

(* The new residual is the residual of the pre-state.                       *)
let NS_PF_SI_RES_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (pm:real^(3,2)finite_sum->real^1).
     (!lab k i p. lab IN ns_labels c g
                  ==> Cx(&0) + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab k i p =
                      ns_pf_si_wpot c g us w0 lab k i p)
     ==> ns_st_res c g us ({&1, --(&1)} UNION ns_pf_s1_H12 {&1, --(&1)})
           (\lab m i p. Cx(&0) + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
           (\lab m p. Cx(&0) + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p)
           (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) pm =
         ns_st_res c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
           (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) pm`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONJUNCT2 NS_PF_SI_H12_INIT; NS_PF_SI_NPR_EQ] THEN
  SUBGOAL_THEN
   `ns_wave_pot c g us ns_pf_si_hs
      (\lab m i p. Cx(&0) + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p) =
    ns_wave_pot c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_wave_pot] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC NS_PF_SI_WAVE_FIELD_LAB THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[ns_st_res; ns_st_vel; ns_st_pot]]);;

(* The P9.1 pair at m = 1 of the primary pulse (zero source).               *)
let NS_PF_SI_PAIR1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr.
     ns_pf_s1_p91 c g us /\ ns_pf_si_ppok c g us w0 t pr
     ==> ?f1. ns_pf_s1_pair c g us (&1 / &2) (&1)
                (\lab:num#(int#int#int)#bool. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) t pr f1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pf_s1_p91hyp c g us (&1 / &2) (&1)
      (\lab:num#(int#int#int)#bool. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) t pr`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_si_ppok c g us w0 t pr` THEN
    REWRITE_TAC[ns_pf_si_ppok; ns_pf_s1_p91hyp] THEN BETA_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[NS_PF_SI_WCUT_CX0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_S1_P91_USE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`&1 / &2`; `&1:int`;
     `\lab:num#(int#int#int)#bool. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`;
     `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
     `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`]) THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&1:int = &0)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
      STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
  ASM_REWRITE_TAC[ns_pf_s1_pair]);;

(* The new waves of the pair at m = 1: classes, velocity amplitudes, the    *)
(* new residual amplitudes nf of Proposition 9.1, conjugate symmetry.       *)
let NS_PF_SI_NEWW = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns_pf_si_ctx c g us /\
     ns_pf_s1_pair c g us (&1 / &2) (&1)
       (\lab:num#(int#int#int)#bool. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) t pr f1
     ==> (!m. m IN {&1:int, --(&1)} /\ &0 < m
              ==> ns_pf_s1_pair c g us (&1 / &2) m
                    (\lab:num#(int#int#int)#bool. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) t pr f1) /\
         (!m i. m IN {&1:int, --(&1)} /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2 + &1 / &2) (\lab. ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i) /\
                    ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m i)) /\
         (!lab m i p. ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab (--m) i p = cnj(ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)) /\
         (!k i. k IN {&1:int, --(&1)} /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2 + &1 / &2 - &3 * ns_kap)
                      (\lab. ns_pf_s1_nf {&1, --(&1)} (\m:int. f1) lab k i)) /\
         (!k. ~(k IN {&1:int, --(&1)})
              ==> !lab i. ns_pf_s1_nf {&1, --(&1)} (\m:int. f1) lab k i = (\p. Cx(&0))) /\
         (!lab k i p. ns_pf_s1_nf {&1, --(&1)} (\m:int. f1) lab (--k) i p =
                      cnj(ns_pf_s1_nf {&1, --(&1)} (\m:int. f1) lab k i p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  SUBGOAL_THEN
   `!m. m IN {&1:int, --(&1)} /\ &0 < m
        ==> ns_pf_s1_pair c g us (&1 / &2) m
              (\lab:num#(int#int#int)#bool. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) t pr f1`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      SUBGOAL_THEN `F` CONTR_TAC THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `&1 / &2`; `{&1:int, --(&1)}`;
     `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`;
     `\m:int. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)`;
     `\m:int. (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)`;
     `\m:int. (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`] NS_PF_S1_NEW_WAVES)) THEN
  ASM_REWRITE_TAC[NS_PF_SI_HS1_FACTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!lab i p. (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (--(&1)) i p = cnj(f1 lab (&1) i p)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_s1_pair c g us (&1 / &2) (&1)
                   (\lab:num#(int#int#int)#bool. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) t pr f1` THEN
    REWRITE_TAC[ns_pf_s1_pair] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `{&1:int, --(&1)}`;
     `\m:int. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)`;
     `\m:int. (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)`;
     `\m:int. (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`] NS_PF_S1_NEW_CNJ)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_PF_SI_HS1_FACTS] THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      SUBGOAL_THEN `F` CONTR_TAC THEN ASM_INT_ARITH_TAC];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC NS_PF_VAMP_CUT THEN
  MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1 / &2 + &1 / &2`] THEN ASM_SIMP_TAC[]);;

(* F2: the self-interaction of the new waves lives at the harmonics +-2.     *)
let NS_PF_SI_FS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     ns_pf_s1_f2 c g us /\
     (!m i. m IN {&1:int, --(&1)} /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2 + &1 / &2) (\lab. ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m i)) /\
     (!lab m i p. ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab (--m) i p = cnj(ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p))
     ==> ?fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
           (!m i. m IN ns_pf_s1_H12 {&1, --(&1)} /\ 1 <= i /\ i <= 3
                  ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2 + &1 / &2 - ns_kap) (\lab. fs lab m i)) /\
           (!lab m i p. fs lab (--m) i p = cnj(fs lab m i p)) /\
           ns_pf_s1_flat (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
             (ns_phys (ns69_h c)
                (\z y. ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us {&1, --(&1)} (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
                                             (ns_gcurl (ns69_h c) (ns_wave_pot c g us {&1, --(&1)} (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)))) z y -
                       ns_amean (ns_pf_s1_X (ns69_h c)
                                  (ns_gcurl (ns69_h c) (ns_wave_pot c g us {&1, --(&1)} (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
                                  (ns_gcurl (ns69_h c) (ns_wave_pot c g us {&1, --(&1)} (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))) z y -
                       ns_wave_field c g us (ns_pf_s1_H12 {&1, --(&1)}) (&2 * ns_aexp (ns69_h c) + &1 / &2)
                         fs z y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `&1 / &2`; `&1 / &2`;
                 `{&1:int, --(&1)}`; `{&1:int, --(&1)}`; `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`; `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`] NS_PF_S1_F2_APPLY) THEN
  ASM_REWRITE_TAC[NS_PF_SI_HS1_FACTS; GSYM ns_pf_s1_H12] THEN MESON_TAC[]);;

print_string "NS_PF_SI_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the residual clauses of the pre-state and the pre-state.     *)
(* ========================================================================= *)

(* (R) for the pre-state, by NS_PF_S1_R_NEW from the old state             *)
(* (the base alone, whose (R) holds by axisymmetry): Proposition 9.1 for the *)
(* primary waves (harmonics +-1, exponent 1 - 3 kap) and their              *)
(* self-interaction F2 (harmonics +-2, exponent 1 - kap).                   *)
let NS_PF_SI_PRE_R = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 t pr pm.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 /\ ns_pf_si_ppok c g us w0 t pr /\
     ns_pf_si_pmok0 c g us w0 pr pm
     ==> ?f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
           (!m i. m IN ns_pf_si_hs /\ 1 <= i /\ i <= 3
                  ==> ns_wcls_cut c g (ns_lenv c g us) (&1 - &3 * ns_kap) (\lab. f lab m i)) /\
           (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
           (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                  ==> ?C. !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                              ==> norm(iterated_partial l
                                         (ns_phys (ns69_h c)
                                            (\z y. ns_st_res c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                                             (ns_pf_si_wpr0 c g pr)
                                                             (\p. vec 0) (\p. vec 0) pm z y -
                                                   ns_amean (ns_st_res c g us ns_pf_si_hs
                                                               (ns_pf_si_wpot c g us w0) (ns_pf_si_wpr0 c g pr)
                                                               (\p. vec 0) (\p. vec 0) pm) z y -
                                                   ns_wave_field c g us ns_pf_si_hs
                                                     (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y))
                                         z)
                                  <= C * ns_qq (ns69_h c) z pow N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS_C) THEN
  SUBGOAL_THEN `ns_pf_s1_p91 c g us /\ ns_pf_s1_f2 c g us` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pf_si_ctx; NS_PF_SI_S1_BODIES]; ALL_TAC] THEN
  (* the primary amplitudes are real and even in m *)
  SUBGOAL_THEN
   `(!lab i p. cnj((w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (&1) i p) = w0 lab (&1) i p) /\
    (!lab i p. w0 lab (--(&1)) i p = w0 lab (&1) i p)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_GOOD_FACTS) THEN
    ASM_REWRITE_TAC[NS_PF_SI_W0_FACTS];
    ALL_TAC] THEN
  (* on the labels the new waves are the pre-state waves *)
  SUBGOAL_THEN
   `!lab k i p. lab IN ns_labels c g ==> Cx(&0) + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab k i p = ns_pf_si_wpot c g us w0 lab k i p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SI_NP_EQ THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pf_si_ppok c g us w0 t pr` THEN REWRITE_TAC[ns_pf_si_ppok] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the pair at m = 1, the new waves and their self-interaction *)
  MP_TAC(SPEC_ALL NS_PF_SI_PAIR1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`) THEN
  MP_TAC(SPEC_ALL NS_PF_SI_NEWW) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_SI_FS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` STRIP_ASSUME_TAC) THEN
  (* the regularity and the mean pressure of the pre-state *)
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_REGULAR_PM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_MU_REGULAR_MEANS) THEN
  SUBGOAL_THEN `(!p:real^(3,2)finite_sum. (fstcart p)$1 = &0 ==> (pm:real^(3,2)finite_sum->real^1) p = vec 0) /\
                ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_si_pmok0 c g us w0 pr pm` THEN REWRITE_TAC[ns_pf_si_pmok0] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "off") ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "off" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ns_creg; IN_ELIM_THM; REAL_LT_REFL];
      MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ALPHA THEN EXISTS_TAC `&1 - ns_kap` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the new residual amplitudes fN: classes and conjugate symmetry *)
  SUBGOAL_THEN
   `!m i. 1 <= i /\ i <= 3
          ==> ns_wcls_cut c g (ns_lenv c g us) (&1 - &3 * ns_kap)
                (\lab. ns_pf_s1_fN {&1, --(&1)} (\m:int. f1) (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) fs (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) lab m i)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_FN_CLASS THEN
    MAP_EVERY EXISTS_TAC [`&1 / &2 + &1 / &2 - &3 * ns_kap`; `&1`; `&1 / &2 + &1 / &2 - ns_kap`; `&1`] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[NS_PF_SI_WCUT_CX0] THEN REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab m i p. ns_pf_s1_fN {&1, --(&1)} (\m:int. f1) (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) fs (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) lab (--m) i p =
                cnj(ns_pf_s1_fN {&1, --(&1)} (\m:int. f1) (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) fs (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) lab m i p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_FN_CNJ THEN BETA_TAC THEN
    ASM_REWRITE_TAC[NS_PF_SI_HS1_FACTS; CNJ_CX] THEN
    MP_TAC(SPEC `{&1:int, --(&1)}` NS_PF_S1_H12_FACTS) THEN REWRITE_TAC[NS_PF_SI_HS1_FACTS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the (R) update NS_PF_S1_R_NEW from the old state (the base alone) *)
  MP_TAC(BETA_RULE(ISPECL
    [`c:ns69ctx`; `g:ns69geo`; `us:real`; `&1 / &2`; `{&1:int, --(&1)}`;
     `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`; `\lab:num#(int#int#int)#bool. \m:int. \p:real^(3,2)finite_sum. Cx(&0)`;
     `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
     `\p:real^(3,2)finite_sum. vec 0:real^1`; `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`;
     `\m:int. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)`;
     `\m:int. (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)`;
     `\m:int. (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`; `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`; `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`;
     `&1`; `&1 / &2 + &1 / &2 - ns_kap`; `&1`; `pm:real^(3,2)finite_sum->real^1`] NS_PF_S1_R_NEW)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_SI_OLD_REG; NS_PF_SI_HS1_FACTS; NS_PF_SI_WCUT_CX0; CNJ_CX]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[MATCH_MP NS_PF_SI_RES_EQ
    (ASSUME `!lab k i p. lab IN ns_labels c g ==> Cx(&0) + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab k i p = ns_pf_si_wpot c g us w0 lab k i p`)] THEN
  REWRITE_TAC[CONJUNCT2 NS_PF_SI_H12_INIT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SI_OLD_R THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[NS_PF_SI_ZERO_FIELDS; NS_PF_SI_X_ZERO] THEN BETA_TAC THEN
      REWRITE_TAC[NS_PF_MU_AMEAN_ZERO_FIELD; NS_PF_SI_WF_ZERO; VECTOR_SUB_REFL; NS_PF_SI_PHYS_ZERO_FLAT];
      REWRITE_TAC[NS_PF_SI_V_ZERO; NS_PF_SI_X_ZERO] THEN BETA_TAC THEN
      REWRITE_TAC[NS_PF_SI_WF_ZERO; VECTOR_SUB_REFL; NS_PF_SI_PHYS_ZERO_FLAT];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_STATE_RES_SMOOTH THEN BETA_TAC THEN
      ASM_REWRITE_TAC[NS_PF_CORE_MCLS_VIEW_ZERO] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  EXISTS_TAC `ns_pf_s1_fN {&1:int, --(&1)} (\m:int. f1) (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) fs (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[ns_pf_s1_flat]) THEN REWRITE_TAC[]]);;

(* The primary pulse pair of statement B at a geometry.                    *)
let NS_PF_SI_PP_AT = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0 ==> ?t pr. ns_pf_si_ppok c g us w0 t pr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_si_ctx c g us`) THEN REWRITE_TAC[ns_pf_si_ctx; ns_pf_si_ctx0] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_si_pp c g us` THEN REWRITE_TAC[ns_pf_si_pp; GSYM ns_pf_si_ppok] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The pre-state.                                                           *)
let NS_PF_SI_PRESTATE_AT = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
     ns_pf_si_ctx c g us /\ ns_pf_cycle_good c g us w0
     ==> ?wpr pm. ns_pf_core_gstate c g us w0 (&1 - &3 * ns_kap) (&1 - ns_kap) (&6 / &5) (&1 - ns_kap)
                    ns_pf_si_hs (ns_pf_si_wpot c g us w0) wpr (\p. vec 0) (\p. vec 0) pm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PP_AT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`
    (X_CHOOSE_TAC `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`)) THEN
  EXISTS_TAC `ns_pf_si_wpr0 c g pr` THEN
  MP_TAC(ASSUME `ns_pf_si_ctx c g us`) THEN REWRITE_TAC[ns_pf_si_ctx; ns_pf_si_ctx0] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_PM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `pm:real^(3,2)finite_sum->real^1`) THEN
  EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_R) THEN MP_TAC(SPEC_ALL NS_PF_SI_PRE_MRES) THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_GR) THEN MP_TAC(SPEC_ALL NS_PF_SI_PRE_MEANC) THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_VAMP_C) THEN MP_TAC(SPEC_ALL NS_PF_SI_PRE_CNJ) THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_WPR) THEN MP_TAC(SPEC_ALL NS_PF_SI_PRE_WPOT_C) THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_DEF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "meanc") THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ASSUME_TAC(GEN `m:int` (SPEC_ALL NS_PF_SI_PRE_ZERO)) THEN
  MP_TAC NS_PF_SI_HS_FACTS THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  UNDISCH_TAC `ns_pf_si_pmok0 c g us w0 pr pm` THEN REWRITE_TAC[ns_pf_si_pmok0] THEN STRIP_TAC THEN
  (* the axis *)
  SUBGOAL_THEN `!p:real^(3,2)finite_sum. (fstcart p)$1 = &0 ==> (pm:real^(3,2)finite_sum->real^1) p = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ns_creg; IN_ELIM_THM; REAL_LT_REFL];
    ALL_TAC] THEN
  (* the mean pressure class *)
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) (pm:real^(3,2)finite_sum->real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ALPHA THEN EXISTS_TAC `&1 - ns_kap` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the mean velocity rows and the moments vanish *)
  SUBGOAL_THEN
   `!k. ns_mcls c (ns69g_n0 g) (&19 / &10)
          (\n p. lift(ns_st_meanc c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                  (\p. vec 0) (\p. vec 0) n p$k)) /\
        ns_mcls c (ns69g_n0 g) (&9 / &10)
          (\n p. lift(ns_st_meanc c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                  (\p. vec 0) (\p. vec 0) n p$k)) /\
        (!e n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
                 ==> ns_rmom e (\p. lift(ns_st_meanc c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                                    (\p. vec 0) (\p. vec 0) n p$k)) y = &0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_MR_MCLS_LOCAL THEN
      EXISTS_TAC `\n:num p:real^(3,2)finite_sum. vec 0:real^1` THEN
      ASM_SIMP_TAC[NS_PF_CORE_MCLS_ZERO; VEC_COMPONENT; LIFT_NUM];
      MATCH_MP_TAC NS_PF_MR_MCLS_LOCAL THEN
      EXISTS_TAC `\n:num p:real^(3,2)finite_sum. vec 0:real^1` THEN
      ASM_SIMP_TAC[NS_PF_CORE_MCLS_ZERO; VEC_COMPONENT; LIFT_NUM];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `e:num`;
                     `\p. lift(ns_st_meanc c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                                           (\p:real^(3,2)finite_sum. vec 0:real^1)
                                           (\p:real^(3,2)finite_sum. vec 0:real^1) n p$k)`;
                     `\p:real^(3,2)finite_sum. vec 0:real^1`; `y:real^2`]
        NS_PF_RADIAL_RMOM_LDOM_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[VEC_COMPONENT; LIFT_NUM]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC NS_PF_RADIAL_RMOM_YMEAN_ZERO THEN EXISTS_TAC `ns69_h c` THEN
      ASM_REWRITE_TAC[ns_ymean; INTEGRAL_0]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[NS_PF_CORE_MCLS_VIEW_ZERO] THEN
  ASM_SIMP_TAC[] THEN EXISTS_TAC `&1 - ns_kap` THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_SI_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: the initialization at a geometry and NS_PF_STEP_INIT.       *)
(* ========================================================================= *)

let ns_pf_si_st6 sfx =
  let v n ty = mk_var(n ^ sfx, ty) in
  [v "Hs" `:int->bool`; v "wpot" `:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
   v "wpr" `:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
   v "Psi" `:real^(3,2)finite_sum->real^1`; v "vth" `:real^(3,2)finite_sum->real^1`;
   v "pm" `:real^(3,2)finite_sum->real^1`];;

let ns_pf_si_choose6 sfx =
  let [hs; wp; wr; ps; vt; pm] = ns_pf_si_st6 sfx in
  DISCH_THEN(X_CHOOSE_THEN hs (X_CHOOSE_THEN wp (X_CHOOSE_THEN wr
   (X_CHOOSE_THEN ps (X_CHOOSE_THEN vt (X_CHOOSE_THEN pm STRIP_ASSUME_TAC))))));;

let NS_PF_SI_INIT_AT = prove
 (`!(c:ns69ctx) (g:ns69geo) us. ns_pf_si_ctx c g us ==> ns_pf_core_init c g us`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_core_init] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_si_ctx; ns_pf_si_ctx0]) THEN
  X_GEN_TAC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_SI_PRESTATE_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wpr0:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`
    (X_CHOOSE_TAC `pm0:real^(3,2)finite_sum->real^1`)) THEN
  (* the temporal update (Step 3, exponent-generic) *)
  UNDISCH_TAC `ns_pf_si_s3 c g us` THEN REWRITE_TAC[ns_pf_si_s3] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
     `&1 - &3 * ns_kap`; `&1 - ns_kap`; `&6 / &5`; `&1 - ns_kap`; `&1 - ns_kap`;
     `ns_pf_si_hs`; `ns_pf_si_wpot c g us w0`;
     `wpr0:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
     `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
     `pm0:real^(3,2)finite_sum->real^1`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NS_PF_SI_LEDGER]; ALL_TAC] THEN
  ns_pf_si_choose6 "1" THEN
  (* the five-row correction (Step 4, exponent-generic), read at stage 0 *)
  UNDISCH_TAC `ns_pf_si_s4 c g us` THEN REWRITE_TAC[ns_pf_si_s4] THEN
  DISCH_THEN(MP_TAC o SPECL
    ([`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
      `min (&1 - &3 * ns_kap) (&1 - ns_kap)`;
      `min (&6 / &5) ((&1 - ns_kap) + &1 - &2 * ns_kap)`;
      `min (&6 / &5) ((&1 - ns_kap) + &1 - &2 * ns_kap)`;
      `min (&1 - ns_kap) (&1 - ns_kap)`; `&1 - ns_kap`] @ ns_pf_si_st6 "1")) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NS_PF_SI_LEDGER]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hs2:int->bool`
   (X_CHOOSE_THEN `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
   (X_CHOOSE_THEN `wpr2:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`
   (X_CHOOSE_THEN `Psi2:real^(3,2)finite_sum->real^1`
   (X_CHOOSE_THEN `vth2:real^(3,2)finite_sum->real^1`
   (X_CHOOSE_THEN `pm2:real^(3,2)finite_sum->real^1`
     (MP_TAC o SPEC `0` o CONJUNCT1))))))) THEN
  REWRITE_TAC[NS_PF_SI_LEDGER] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC (ns_pf_si_st6 "2") THEN ASM_REWRITE_TAC[]);;

(* NS_PF_STEP_INIT.                                                         *)
let NS_PF_STEP_INIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
    ==> ns_eventually_g g (\g'. ns_pf_core_init c g' us)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_SI_CTX_EVENTUALLY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] NS_PF_CYCLE_EVENTUALLY_MONO) THEN
  REWRITE_TAC[NS_PF_SI_INIT_AT]);;

print_string "NS_PF_SI_F9_LOADED\n";;

