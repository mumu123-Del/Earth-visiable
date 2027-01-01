(* ========================================================================= *)
(* Unit ns_pf_step2: Step 2 of Proposition 9.6, the signed correction of     *)
(* the auxiliary-averaged tangential residual (up to (9.14)), as             *)
(* NS_PF_STEP_2, on top of the core ns_pf_cycle_core.ml.                     *)
(*                                                                           *)
(* Route (paper Step 2): the auxiliary averages F of the two tangential      *)
(* mean residuals, the moment-corrected sources F - b M (M the weighted      *)
(* radial moment, b the fixed interior bump), the radial primitives          *)
(* Sigma = -T_e(F - b M) (Lemma 8.2, Cor 8.5 core), the signed increment     *)
(* L Sigma = ns_pf_core_lsig of (7.31) for the explicit primary data, its    *)
(* uncut pulse (the generic primary-pulse core of ns_pf_prim_pulse.ml), the  *)
(* Prop 9.1 corrections at m = 1 with zero source, the mean step as in       *)
(* Step 1 (ns_pf_step1.ml), and the exact covariance (7.34) =                *)
(* NS_PF_CORE_SIGNED_COV summed over the labels.                             *)
(*                                                                           *)
(* Fragment f0: header, the construction, the generic pulse core (from       *)
(* ns_pf_prim_pulse.ml) in this unit's form, and the bodies used eventually. *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_state_covid.ml";;
needs "src/ns_pf_state_res.ml";;
needs "src/ns_pf_covclass.ml";;
needs "src/ns_pf_radial.ml";;
needs "src/ns_pf_rankupd_views.ml";;
needs "src/ns_pf_rankupd.ml";;
needs "src/ns_pf_meanc_rows.ml";;
needs "src/ns_pf_mean_update.ml";;
needs "src/ns_pf_s1_resupd.ml";;
needs "src/ns_pf_s1_rnew.ml";;
needs "src/ns_pf_step1.ml";;
needs "src/ns_pf_cov_l77.ml";;
needs "src/ns_pf_stagebounds.ml";;
needs "src/ns_pf_prim_pulse.ml";;
needs "src/ns_pf_si_pre.ml";;
needs "src/ns_pf_cov_camp.ml";;
needs "src/ns_pf_s2_covexact.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The construction.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The harmonic set extended by the primary harmonics +1, -1.               *)
let ns_pf_s2_hs = new_definition
 `ns_pf_s2_hs (Hs:int->bool) = Hs UNION {&1, --(&1)}`;;

(* The auxiliary average of the tangential row k of band n, as a lifted     *)
(* field that does not depend on the torus variable.                        *)
let ns_pf_s2_ym = new_definition
 `ns_pf_s2_ym (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
              (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
              (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
              (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
              (pm:real^(3,2)finite_sum->real^1) n k (p:real^(3,2)finite_sum) =
    ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$k)) (fstcart p)`;;

(* The moment-corrected source F - b M of the paper (b = qs^kk sg(R/sqrt qs), *)
(* M = the e-th weighted radial moment of F at the (Z, T) point).           *)
let ns_pf_s2_src = new_definition
 `ns_pf_s2_src (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
               (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
               (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
               (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
               (pm:real^(3,2)finite_sum->real^1) n e k (sg:real->real) kk (p:real^(3,2)finite_sum) =
    lift(drop(ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k p) -
         ns_qs (ns69_h c) (fstcart p) rpow kk *
         sg((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) *
         ns_rmom e (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k) (ns_zt p))`;;

(* The normalized stress pair Sigma = (Sigma_theta, Sigma_z) of band n.     *)
let ns_pf_s2_sg = new_definition
 `ns_pf_s2_sg (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
              (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
              (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
              (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
              (pm:real^(3,2)finite_sum->real^1) n (p:real^(3,2)finite_sum) =
    vector[drop(--(ns_Te c g n 2 (ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 2 2 (ns69g_sgth g) (--(&3 / &2))) p));
           drop(--(ns_Te c g n 1 (ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 1 3 (ns69g_sgz g) (--(&1))) p))]:real^2`;;

(* The slow factor of the signed increment (7.31): incr(H, T0*, Sigma/eps)_s. *)
let ns_pf_s2_sfac = new_definition
 `ns_pf_s2_sfac (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                (Sg:num->real^(3,2)finite_sum->real^2) (lab:num#(int#int#int)#bool)
                (p:real^(3,2)finite_sum) =
    ns_incr (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))
            (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)$(if SND(SND lab) then 1 else 2)`;;

(* The signed increment is the cut primary-shape amplitude ns_pf_pp_camp     *)
(* with slow factor a = sfac.                                                *)
let NS_PF_S2_LSIG_FORM = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) lab i p.
     ns_pf_core_lsig c g th Sg lab (&1) i p = ns_pf_pp_camp c g th (ns_pf_s2_sfac c g th Sg) lab i p`,
  REWRITE_TAC[ns_pf_core_lsig; ns_pf_s2_sfac; ns_pf_pp_camp]);;

let NS_PF_S2_LSIG_FORM_FUN = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) lab i.
     ns_pf_core_lsig c g th Sg lab (&1) i = ns_pf_pp_camp c g th (ns_pf_s2_sfac c g th Sg) lab i`,
  REWRITE_TAC[FUN_EQ_THM; NS_PF_S2_LSIG_FORM]);;


(* The generic uncut primary pulse, from NS_PF_PP_CORE of                    *)
(* ns_pf_prim_pulse.ml, in the form used by this unit.                       *)
let NS_PF_S2_PULSE_GEN = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. !beta C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                 (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real).
                 &0 < c1 /\ ns_pf_cov_hpulse c g' us C c1 th /\
                 (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\
                 ns_wcls c g' (ns_lenv c g' us) beta (\lab. ns_pf_pp_camp c g' th a lab 1)
                 ==> ?(t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
                      (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
                       ns_pf_s1_p91hyp c g' us beta (&1) (\lab i q. Cx(&0)) t pr /\
                       (!lab i p. lab IN ns_labels c g'
                                  ==> Cx(ns69g_psi g' (ns_vcoord c g' lab (sndcart p) / ns_Ls c g' lab)) *
                                      t lab i p = ns_pf_pp_camp c g' th a lab i p))`,
  REWRITE_TAC[ns_pf_s1_p91hyp; GSYM CONJ_ASSOC] THEN MATCH_ACCEPT_TAC NS_PF_PP_CORE);;

let ns_pf_s2_pg = ns_pf_s1_mk_body "ns_pf_s2_pg" NS_PF_S2_PULSE_GEN;;

(* The new residual amplitudes of Step 2: the old ones are kept (zero source *)
(* in Proposition 9.1), plus the P9.1 remainders, the old x new and new x   *)
(* new interactions (F2) and the mean x new interaction (F1).               *)
let ns_pf_s2_fN = new_definition
 `ns_pf_s2_fN (Hs:int->bool) (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
              (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
              (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm =
    \lab k i p. ns_pf_s1_rs Hs f lab k i p + ns_pf_s1_nf {&1, --(&1)} FP lab k i p +
                ns_pf_s1_rs (ns_pf_s1_H12 Hs) fo lab k i p + ns_pf_s1_rs Hs fm lab k i p +
                Cx(&1 / &2) * ns_pf_s1_rs (ns_pf_s1_H12 Hs) fs lab k i p`;;

(* The body of Lemma 7.7 at one geometry.                                    *)
let ns_pf_s2_l77 = ns_pf_s1_mk_body "ns_pf_s2_l77" NS_LEMMA_7_7;;

(* NS_PF_COV_CAMP_INCR_FIX of ns_pf_cov_camp.ml:                             *)
(* the signed increment of a stress pair in M_alpha (torus independent) is  *)
(* in W_(alpha - 1/2): eps^(1/2) times the Prop 7.6 class alpha - 1 of incr, *)
(* times the slow cutoff and the pulse profile.                             *)
let NS_PF_S2_LSIG_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) alpha
    (Sg:num->real^(3,2)finite_sum->real^2) i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_covmat_ok c g (ns_pf_cov_H c g th) /\
     ns_mcls c (ns69g_n0 g) alpha Sg /\ (!n p a. Sg n (ns_tshift a p) = Sg n p) /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha - &1 / &2)
           (\lab. ns_pf_pp_camp c g th
                    (\lab p. ns_incr (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))
                                     (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)$
                                     (if SND(SND lab) then 1 else 2))
                    lab i)`,
  MATCH_ACCEPT_TAC NS_PF_COV_CAMP_INCR_FIX);;


print_string "NS_PF_S2_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: proved components: harmonic supersets (STATE_SUPERSET,     *)
(* EXTEND), the new residual amplitudes (FN_CLASS, FN_CNJ), the ledger      *)
(* (CEXP) and the new waves on all harmonics (NP_FACTS).                    *)
(* ========================================================================= *)

(* Fields of a state do not see harmonics where the amplitudes vanish.     *)
let NS_PF_S2_STATE_SUPERSET = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex).
     Hs SUBSET Hs' /\
     (!m. ~(m IN Hs) ==> !lab i. wpot lab m i = (\p. Cx(&0)) /\ wpr lab m = (\p. Cx(&0)))
     ==> (!Psi. ns_st_pot c g us Hs' wpot Psi = ns_st_pot c g us Hs wpot Psi) /\
         (!pm. ns_st_pr c g us Hs' wpr pm = ns_st_pr c g us Hs wpr pm) /\
         (!Psi vth. ns_st_vel c g us Hs' wpot Psi vth = ns_st_vel c g us Hs wpot Psi vth) /\
         (!Psi vth pm. ns_st_res c g us Hs' wpot wpr Psi vth pm = ns_st_res c g us Hs wpot wpr Psi vth pm) /\
         (!Psi vth pm. ns_st_mres c g us Hs' wpot wpr Psi vth pm = ns_st_mres c g us Hs wpot wpr Psi vth pm) /\
         (!Psi vth. ns_st_gr c g us Hs' wpot wpr Psi vth = ns_st_gr c g us Hs wpot wpr Psi vth) /\
         (!Psi vth. ns_st_meanc c g us Hs' wpot Psi vth = ns_st_meanc c g us Hs wpot Psi vth) /\
         (!Psi vth. ns_st_cov c g us Hs' wpot Psi vth = ns_st_cov c g us Hs wpot Psi vth) /\
         (!Psi vth. ns_st_defects c g us Hs' wpot wpr Psi vth = ns_st_defects c g us Hs wpot wpr Psi vth)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_wave_pot c g us Hs' wpot = ns_wave_pot c g us Hs wpot /\
                ns_wave_pr c g us Hs' wpr = ns_wave_pr c g us Hs wpr` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_wave_pot] THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_SUPERSET; MATCH_MP_TAC NS_PF_S1_WAVE_PR_SUPERSET] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!Psi. ns_st_pot c g us Hs' wpot Psi = ns_st_pot c g us Hs wpot Psi` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_st_pot]; ALL_TAC] THEN
  SUBGOAL_THEN `!pm. ns_st_pr c g us Hs' wpr pm = ns_st_pr c g us Hs wpr pm` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_st_pr]; ALL_TAC] THEN
  SUBGOAL_THEN `!Psi vth. ns_st_vel c g us Hs' wpot Psi vth = ns_st_vel c g us Hs wpot Psi vth` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_st_vel]; ALL_TAC] THEN
  SUBGOAL_THEN `!Psi vth pm. ns_st_res c g us Hs' wpot wpr Psi vth pm = ns_st_res c g us Hs wpot wpr Psi vth pm`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ns_st_res]; ALL_TAC] THEN
  SUBGOAL_THEN `!Psi vth pm. ns_st_mres c g us Hs' wpot wpr Psi vth pm = ns_st_mres c g us Hs wpot wpr Psi vth pm`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM; ns_st_mres]; ALL_TAC] THEN
  SUBGOAL_THEN `!Psi vth. ns_st_meanc c g us Hs' wpot Psi vth = ns_st_meanc c g us Hs wpot Psi vth` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; ns_st_meanc]; ALL_TAC] THEN
  SUBGOAL_THEN `!Psi vth. ns_st_cov c g us Hs' wpot Psi vth = ns_st_cov c g us Hs wpot Psi vth` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; ns_st_cov]; ALL_TAC] THEN
  SUBGOAL_THEN `!Psi vth. ns_st_gr c g us Hs' wpot wpr Psi vth = ns_st_gr c g us Hs wpot wpr Psi vth` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; ns_st_gr]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; ns_st_defects]);;

let NS_PF_S2_EXTEND = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) bw cE cEa cD (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1).
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> ns_pf_core_gstate c g us w0 bw cE cEa cD (ns_pf_s2_hs Hs) wpot wpr Psi vth pm`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_CORE_GSTATE_VANISH) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_pf_s2_hs Hs`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`] NS_PF_S2_STATE_SUPERSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ns_pf_s2_hs; SUBSET_UNION]; STRIP_TAC] THEN
  UNDISCH_TAC `ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!m:int. m IN ns_pf_s2_hs Hs <=> m IN Hs \/ m = &1 \/ m = --(&1)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_s2_hs; IN_UNION; IN_INSERT; NOT_IN_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `!m:int i. ~(m IN Hs) ==> (\lab. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i) = (\lab p. vec 0) /\
                          (\lab. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m) = (\lab p. vec 0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_s2_hs; FINITE_UNION; FINITE_INSERT; FINITE_EMPTY] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[INT_NEG_NEG];
    MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN ASM_CASES_TAC `(m:int) IN Hs` THEN
    ASM_SIMP_TAC[NS_PF_CORE_WCLS_CUT_ZERO];
    X_GEN_TAC `m:int` THEN STRIP_TAC THEN ASM_CASES_TAC `(m:int) IN Hs` THEN
    ASM_SIMP_TAC[NS_PF_CORE_WCLS_CUT_ZERO];
    X_GEN_TAC `m:int` THEN ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\lab (m:int) (i:num) (p:real^(3,2)finite_sum).
                if m IN Hs then (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p
                else Cx(&0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN ASM_CASES_TAC `(m:int) IN Hs` THEN
  ASM_REWRITE_TAC[ETA_AX] THENL [ASM_MESON_TAC[]; REWRITE_TAC[GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO]];
    REPEAT GEN_TAC THEN ASM_CASES_TAC `(m:int) IN Hs` THENL
   [SUBGOAL_THEN `--(m:int) IN Hs` ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME `!m:int. m IN Hs ==> --m IN Hs`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(--(m:int) IN Hs)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(MATCH_MP (ASSUME `!m:int. m IN Hs ==> --m IN Hs`) (ASSUME `--(m:int) IN Hs`)) THEN
      REWRITE_TAC[INT_NEG_NEG] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[CNJ_CX]]];
    SUBGOAL_THEN
     `!z y. ns_wave_field c g us (ns_pf_s2_hs Hs) (&2 * ns_aexp (ns69_h c) + &1 / &2)
              (\lab (m:int) (i:num) (p:real^(3,2)finite_sum).
                 if m IN Hs then (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p
                 else Cx(&0)) z y =
            ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y`
     (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN
      TRANS_TAC EQ_TRANS `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
              (\lab (m:int) (i:num) (p:real^(3,2)finite_sum).
                 if m IN Hs then (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p
                 else Cx(&0)) z y` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_SUPERSET THEN SIMP_TAC[ns_pf_s2_hs; SUBSET_UNION];
        MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_EQ THEN SIMP_TAC[]];
      ASM_REWRITE_TAC[]]]);;

let NS_PF_S2_FN_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us bw bf an ao as am (Hs:int->bool)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     bw <= bf /\ bw <= an /\ bw <= ao /\ bw <= as /\ bw <= am /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) bf (\lab. f lab m i)) /\
     (!k i. k IN {&1, --(&1)} /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) an (\lab. ns_pf_s1_nf {&1, --(&1)} FP lab k i)) /\
     (!k. ~(k IN {&1, --(&1)}) ==> !lab i. ns_pf_s1_nf {&1, --(&1)} FP lab k i = (\p. Cx(&0))) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) ao (\lab. fo lab m i)) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) as (\lab. fs lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) am (\lab. fm lab m i))
     ==> !m i. 1 <= i /\ i <= 3
               ==> ns_wcls_cut c g (ns_lenv c g us) bw (\lab. ns_pf_s2_fN Hs f FP fo fs fm lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_s2_fN] THEN
  REPEAT(MATCH_MP_TAC NS_PF_CORE_WCUT_ADD_LENV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THENL
   [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_S1_RS_CLASS THEN EXISTS_TAC `bf:real` THEN ASM_SIMP_TAC[];
    ASM_CASES_TAC `(m:int) IN {&1, --(&1)}` THENL
     [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN
      EXISTS_TAC `an:real` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO]];
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_S1_RS_CLASS THEN EXISTS_TAC `ao:real` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_S1_RS_CLASS THEN EXISTS_TAC `am:real` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `bw:real`; `&1 / &2`;
                   `\lab:num#(int#int#int)#bool. ns_pf_s1_rs (ns_pf_s1_H12 Hs) fs lab m i`] NS_PF_S1_WCUT_CMUL_LENV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_S1_RS_CLASS THEN EXISTS_TAC `as:real` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[]]]);;

let NS_PF_S2_FN_CNJ = prove
 (`!(Hs:int->bool) (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm.
     (!m. m IN Hs ==> --m IN Hs) /\ (!m. m IN ns_pf_s1_H12 Hs ==> --m IN ns_pf_s1_H12 Hs) /\
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
     (!lab k i p. ns_pf_s1_nf {&1, --(&1)} FP lab (--k) i p = cnj(ns_pf_s1_nf {&1, --(&1)} FP lab k i p)) /\
     (!lab m i p. fo lab (--m) i p = cnj(fo lab m i p)) /\
     (!lab m i p. fs lab (--m) i p = cnj(fs lab m i p)) /\
     (!lab m i p. fm lab (--m) i p = cnj(fm lab m i p))
     ==> !lab m i p. ns_pf_s2_fN Hs f FP fo fs fm lab (--m) i p = cnj(ns_pf_s2_fN Hs f FP fo fs fm lab m i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s2_fN] THEN
  MP_TAC(ISPECL [`Hs:int->bool`; `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_S1_RS_CNJ) THEN
  MP_TAC(ISPECL [`ns_pf_s1_H12 Hs`; `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_S1_RS_CNJ) THEN
  MP_TAC(ISPECL [`ns_pf_s1_H12 Hs`; `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_S1_RS_CNJ) THEN
  MP_TAC(ISPECL [`Hs:int->bool`; `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_S1_RS_CNJ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX]);;


(* The slow factor of the signed increment only depends on the slow point.  *)
let NS_PF_S2_SFAC_YINDEP = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (Sg:num->real^(3,2)finite_sum->real^2).
     (!n p a. Sg n (ns_tshift a p) = Sg n p)
     ==> !lab p q. fstcart p = fstcart q
                   ==> ns_pf_s2_sfac c g th Sg lab p = ns_pf_s2_sfac c g th Sg lab q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pf_s2_sfac] THEN
  SUBGOAL_THEN `ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p =
                ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) q`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[ns_pf_cov_H]; ALL_TAC] THEN
  SUBGOAL_THEN `(Sg:num->real^(3,2)finite_sum->real^2) (ns_lband lab) p = Sg (ns_lband lab) q`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `q = ns_tshift (sndcart q - sndcart p) (p:real^(3,2)finite_sum)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_tshift] THEN ASM_REWRITE_TAC[GSYM PASTECART_FST_SND; FSTCART_PASTECART] THEN
    REWRITE_TAC[PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART] THEN VECTOR_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* The slow factor as the lambda of the shared camp class lemma.           *)
let NS_PF_S2_SFAC_ETA = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (Sg:num->real^(3,2)finite_sum->real^2).
     ns_pf_s2_sfac c g th Sg =
     (\lab p. ns_incr (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))
                      (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)$
                      (if SND(SND lab) then 1 else 2))`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_s2_sfac]);;

(* The ledger exponents of the cycle in terms of B = ns_Bexp j.               *)
let NS_PF_S2_CEXP = prove
 (`!j. ns_Cexp j = ns_Bexp j + &1 / &2 /\ ns_Hexp j = (ns_Bexp j + &1 / &2) - &2 * ns_kap`,
  REWRITE_TAC[ns_Cexp; ns_Bexp; ns_Hexp] THEN REAL_ARITH_TAC);;

(* The new waves of Step 2 read on all harmonics.                             *)
let NS_PF_S2_NP_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns_pf_s1_pair c g us alpha (&1) (\lab i q. Cx(&0)) t pr FP
     ==> (!k i. 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                      (\lab. ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab k i)) /\
         (!k. ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                (\lab. ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab k)) /\
         (!k i. 1 <= i /\ i <= 3
                ==> ns_wcls c g (ns_lenv c g us) alpha
                      (\lab. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab k i)) /\
         (!k i. 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - &3 * ns_kap)
                      (\lab. ns_pf_s1_nf {&1, --(&1)} (\m:int. FP) lab k i)) /\
         (!k. ~(k IN {&1, --(&1)})
              ==> !lab i. ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab k i = (\p. Cx(&0)) /\
                          ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab k = (\p. Cx(&0)) /\
                          ns_pf_s1_nf {&1, --(&1)} (\m:int. FP) lab k i = (\p. Cx(&0))) /\
         (!lab k i p. ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab (--k) i p =
                      cnj(ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab k i p)) /\
         (!lab k p. ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab (--k) p =
                    cnj(ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab k p)) /\
         (!lab k i p. ns_pf_s1_nf {&1, --(&1)} (\m:int. FP) lab (--k) i p =
                      cnj(ns_pf_s1_nf {&1, --(&1)} (\m:int. FP) lab k i p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&0 IN {&1:int, --(&1)}) /\ (!m:int. m IN {&1, --(&1)} ==> --m IN {&1, --(&1)}) /\
                (!m:int. m IN {&1, --(&1)} /\ &0 < m <=> m = &1)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `{&1:int, --(&1)}`;
                 `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`;
                 `\m:int. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)`;
                 `\m:int. (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)`;
                 `\m:int. (FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`]
         NS_PF_S1_NEW_WAVES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "npc") (CONJUNCTS_THEN2 (LABEL_TAC "nprc")
    (CONJUNCTS_THEN2 (LABEL_TAC "vnp") (CONJUNCTS_THEN2 (LABEL_TAC "nfc") (LABEL_TAC "nz"))))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `{&1:int, --(&1)}`;
                 `\m:int. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)`;
                 `\m:int. (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)`;
                 `\m:int. (FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`]
         NS_PF_S1_NEW_CNJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ns_pf_s1_pair c g us alpha (&1) (\lab i q. Cx(&0)) t pr FP` THEN
    REWRITE_TAC[ns_pf_s1_pair] THEN MESON_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THEN
  (ASM_CASES_TAC `(k:int) IN {&1, --(&1)}` THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
   USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((k:int) IN {&1, --(&1)})`) o SPEC `k:int`) THEN
   DISCH_THEN(fun th -> REWRITE_TAC[th; GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO]) THEN
   SUBGOAL_THEN `(\lab p. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab k i p) =
                 (\lab:num#(int#int#int)#bool. \p:real^(3,2)finite_sum. vec 0:real^2)`
     (fun th -> REWRITE_TAC[REWRITE_RULE[ETA_AX] th; NS_PF_S1_WCLS_ZERO]) THEN
   REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
   MATCH_MP_TAC NS_PF_S1_VAMP_ZERO THEN ASM_SIMP_TAC[]));;

(* Classes of vector families built from scalar families.                   *)
let NS_PF_S2_MCLS_BASIS = prove
 (`!(c:ns69ctx) n0 alpha (gf:num->real^(3,2)finite_sum->real) k.
     ns69_fixed c /\ 1 <= k /\ k <= dimindex(:N) /\
     ns_mcls c n0 alpha (\n p. lift(gf n p))
     ==> ns_mcls c n0 alpha (\n p. gf n p % (basis k:real^N))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls; ns_wbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "reg") (LABEL_TAC "wb"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `linear (\x:real^1. drop x % (basis k:real^N))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "reg" (MP_TAC o C MP (ASSUME `n0:num <= n`) o SPEC `n:num`) THEN
    REWRITE_TAC[LIFT_EQ; GSYM LIFT_NUM] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_ldom (ns69_h c)`; `\p. lift((gf:num->real^(3,2)finite_sum->real) n p)`;
                     `\p:real^(3,2)finite_sum. basis k:real^N`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
      ASM_REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_CONST];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_MUL_LZERO]];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "wb" (MP_TAC o C MP (ASSUME `ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l`) o
                 SPEC `l:num list`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `p:real^(3,2)finite_sum`] THEN
  ASM_CASES_TAC `n0:num <= m` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  SUBGOAL_THEN `p IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ns_cshell c` THEN REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "reg" (MP_TAC o C MP (ASSUME `n0:num <= m`) o SPEC `m:num`) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `ns_ldom (ns69_h c)`; `\x:real^1. drop x % (basis k:real^N)`;
                 `\p. lift((gf:num->real^(3,2)finite_sum->real) m p)`] NS_PF_MU_IP_LINEAR_COMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
  ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NORM_MUL; NORM_BASIS; REAL_MUL_RID; GSYM NORM_1] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `p:real^(3,2)finite_sum`]) THEN ASM_REWRITE_TAC[]);;

let NS_PF_S2_MCLS_VEC2 = prove
 (`!(c:ns69ctx) n0 alpha (g1:num->real^(3,2)finite_sum->real) g2.
     ns69_fixed c /\ 1 <= n0 /\
     ns_mcls c n0 alpha (\n p. lift(g1 n p)) /\ ns_mcls c n0 alpha (\n p. lift(g2 n p))
     ==> ns_mcls c n0 alpha (\n p. vector[g1 n p; g2 n p]:real^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\n p. vector[(g1:num->real^(3,2)finite_sum->real) n p; g2 n p]:real^2) =
                (\n p. g1 n p % basis 1 + g2 n p % basis 2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_S2_MCLS_BASIS THEN ASM_REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC);;

print_string "NS_PF_S2_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1b: the remainder clause (R) of the new state (adapted from     *)
(* NS_PF_S1_R_OFFAXIS / NS_PF_S1_R_NEW of ns_pf_s1_rnew.ml).                 *)
(* Step 2 adds the Proposition 9.1 corrections of ONE pulse at m = 1 with   *)
(* ZERO source, so the old residual amplitudes f are kept: the new          *)
(* amplitudes are ns_pf_s2_fN = f + nf + fo + fm + fs / 2.  The algebra is   *)
(* NS_PF_S1_R_ALGEBRA with wfp := wave(f) + wave(nf).                        *)
(* ========================================================================= *)

(* The wave field of the new residual amplitudes.                           *)
let NS_PF_S2_WFN = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fo fs fm z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ (!m. m IN Hs ==> --m IN Hs) /\ &1 IN Hs
     ==> ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) a (ns_pf_s2_fN Hs f FP fo fs fm) z y =
         ns_wave_field c g us Hs a f z y +
         ns_wave_field c g us Hs a (ns_pf_s1_nf {&1, --(&1)} FP) z y +
         ns_wave_field c g us (ns_pf_s1_H12 Hs) a fo z y +
         ns_wave_field c g us Hs a fm z y +
         (&1 / &2) % ns_wave_field c g us (ns_pf_s1_H12 Hs) a fs z y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `Hs:int->bool` NS_PF_S1_H12_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{&1:int, --(&1)} SUBSET Hs` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `H12 = ns_pf_s1_H12 Hs` THEN
  REWRITE_TAC[ns_pf_s2_fN] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `(Hs:int->bool) UNION H12`; `a:real`;
                 `ns_pf_s1_rs Hs f`;
                 `\lab k i p. ns_pf_s1_nf {&1, --(&1)} FP lab k i p + ns_pf_s1_rs H12 fo lab k i p +
                              ns_pf_s1_rs Hs fm lab k i p + Cx(&1 / &2) * ns_pf_s1_rs H12 fs lab k i p`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_WAVE_FIELD_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `(Hs:int->bool) UNION H12`; `a:real`;
                 `ns_pf_s1_nf {&1, --(&1)} FP`;
                 `\lab k i p. ns_pf_s1_rs H12 fo lab k i p + ns_pf_s1_rs Hs fm lab k i p +
                              Cx(&1 / &2) * ns_pf_s1_rs H12 fs lab k i p`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_WAVE_FIELD_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `(Hs:int->bool) UNION H12`; `a:real`;
                 `ns_pf_s1_rs H12 fo`;
                 `\lab k i p. ns_pf_s1_rs Hs fm lab k i p + Cx(&1 / &2) * ns_pf_s1_rs H12 fs lab k i p`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_WAVE_FIELD_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `(Hs:int->bool) UNION H12`; `a:real`;
                 `ns_pf_s1_rs Hs fm`; `\lab k i p. Cx(&1 / &2) * ns_pf_s1_rs H12 fs lab k i p`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_WAVE_FIELD_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `(Hs:int->bool) UNION H12`; `a:real`;
                 `&1 / &2`; `ns_pf_s1_rs H12 fs`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_WAVE_FIELD_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!(H0:int->bool) (F0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
      H0 SUBSET Hs UNION H12
      ==> ns_wave_field c g us (Hs UNION H12) a (ns_pf_s1_rs H0 F0) z y = ns_wave_field c g us H0 a F0 z y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `ns_wave_field c g us H0 a (ns_pf_s1_rs H0 F0) z y` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_SUPERSET THEN ASM_SIMP_TAC[ns_pf_s1_rs];
      MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_EQ THEN SIMP_TAC[ns_pf_s1_rs]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBSET_UNION] THEN
  SUBGOAL_THEN `ns_wave_field c g us (Hs UNION H12) a (ns_pf_s1_nf {&1, --(&1)} FP) z y =
                ns_wave_field c g us Hs a (ns_pf_s1_nf {&1, --(&1)} FP) z y` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `ns_wave_field c g us {&1, --(&1)} a (ns_pf_s1_nf {&1, --(&1)} FP) z y` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_SUPERSET THEN REWRITE_TAC[ns_pf_s1_nf] THEN
    ASM SET_TAC[];
    REWRITE_TAC[VECTOR_ADD_AC]]);;

(* The linearized residual of the new waves: the zero-source P9.1 bracket   *)
(* plus the wave field of the P9.1 remainders.                              *)
let NS_PF_S2_G_DECOMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y.
     ns69_setup c g us /\ FINITE Hs /\ {&1, --(&1)} SUBSET Hs /\
     ns_pf_s1_pair c g us alpha (&1) (\lab i q. Cx(&0)) t pr FP /\
     pastecart z y IN ns_pfru_om c g
     ==> ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                 (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
                 (ns_wave_pr c g us Hs (ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr))) z y =
         ns_pf_s1_linrem c g us (&1) t pr (\lab i q. Cx(&0)) FP z y +
         ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
           (ns_pf_s1_nf {&1, --(&1)} (\m:int. FP)) z y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) =
    ns_wave_pot c g us {&1, --(&1)} (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) /\
    ns_wave_pr c g us Hs (ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr)) =
    ns_wave_pr c g us {&1, --(&1)} (ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr)) /\
    ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_s1_nf {&1, --(&1)} (\m:int. FP)) z y =
    ns_wave_field c g us {&1, --(&1)} (&2 * ns_aexp (ns69_h c) + &1 / &2)
      (ns_pf_s1_nf {&1, --(&1)} (\m:int. FP)) z y`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_wave_pot] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_SUPERSET THEN ASM_REWRITE_TAC[ns_pf_s1_np];
      MATCH_MP_TAC NS_PF_S1_WAVE_PR_SUPERSET THEN ASM_REWRITE_TAC[ns_pf_s1_npr];
      MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_SUPERSET THEN ASM_REWRITE_TAC[ns_pf_s1_nf]] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `{&1:int, --(&1)}`;
                 `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`;
                 `\m:int. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)`;
                 `\m:int. (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)`;
                 `\m:int. (FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_G_DECOMP) THEN
  SUBGOAL_THEN `{m:int | m IN {&1, --(&1)} /\ &0 < m} = {&1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VSUM_SING; IN_SING; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; CNJ_CX] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [INT_ARITH_TAC;
      X_GEN_TAC `m:int` THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN UNDISCH_TAC `&0 < --(&1):int` THEN INT_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ns_wave_field c g us {&1, --(&1)} (&2 * ns_aexp (ns69_h c) + &1 / &2)
      (\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)) z y = vec 0`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_wave_field] THEN
    SIMP_TAC[NS_PF_SB_WAVE_TERM_ZERO; COMPLEX_VEC_0; VSUM_0; VECTOR_MUL_RZERO];
    REWRITE_TAC[VECTOR_SUB_RZERO]]);;

(* The update identity off the axis.                                         *)
let NS_PF_S2_R_OFFAXIS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha bw (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm ao as am
    (pm':real^(3,2)finite_sum->real^1) z y.
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\ (!m. m IN Hs ==> --m IN Hs) /\ &1 IN Hs /\
     (!lab m i p. ~(m IN Hs) ==> wpot lab m i p = Cx(&0)) /\
     (!lab m p. ~(m IN Hs) ==> wpr lab m p = Cx(&0)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) bw (\lab. f lab m i)) /\
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
     ns_pf_s1_pair c g us alpha (&1) (\lab i q. Cx(&0)) t pr FP /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) ao (\lab. fo lab m i)) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) as (\lab. fs lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) am (\lab. fm lab m i)) /\
     smooth_map_on (ns_creg c g) pm' /\
     pastecart z y IN ns_pfru_om c g
     ==> let h = ns69_h c and A2 = &2 * ns_aexp (ns69_h c) + &1 / &2 in
         let np = ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)
         and npr = ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) in
         let W = ns_gcurl h (ns_wave_pot c g us Hs np)
         and Wo = ns_gcurl h (ns_wave_pot c g us Hs wpot) and V = ns_pf_s1_V c Psi vth in
         let Ls = ns_pf_s1_linrem c g us (&1) t pr (\lab i q. Cx(&0)) FP in
         let res' = ns_st_res c g us (Hs UNION ns_pf_s1_H12 Hs)
                      (\lab m i p. wpot lab m i p + np lab m i p)
                      (\lab m p. wpr lab m p + npr lab m p) Psi vth pm'
         and res = ns_st_res c g us Hs wpot wpr Psi vth pm in
         res' z y - ns_amean res' z y -
         ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) A2 (ns_pf_s2_fN Hs f (\m:int. FP) fo fs fm) z y =
         (res z y - ns_amean res z y - ns_wave_field c g us Hs A2 f z y) +
         (Ls z y - ns_amean Ls z y) +
         (ns_pf_s1_X h Wo W z y - ns_amean (ns_pf_s1_X h Wo W) z y -
          ns_wave_field c g us (ns_pf_s1_H12 Hs) A2 fo z y) +
         ((ns_pf_s1_X h W V z y - ns_wave_field c g us Hs A2 fm z y) -
          ns_amean (\z y. ns_pf_s1_X h W V z y - ns_wave_field c g us Hs A2 fm z y) z y) +
         (&1 / &2) % (ns_pf_s1_X h W W z y - ns_amean (ns_pf_s1_X h W W) z y -
                      ns_wave_field c g us (ns_pf_s1_H12 Hs) A2 fs z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_S1_REG_FACTS o CONJ (ASSUME `ns69_setup c g us`)) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_OM_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_BASE_OM) THEN
  MP_TAC(SPEC `Hs:int->bool` NS_PF_S1_H12_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S2_NP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{&1:int, --(&1)} SUBSET Hs` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* smoothness on the rank-update domain *)
  SUBGOAL_THEN
   `smooth_map_on (ns_pfru_om c g)
      (\w. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)))
             (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g) (\w. ns_pf_s1_V c Psi vth (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_wave_pr c g us Hs (ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr)) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. (\z y. pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_st_res c g us Hs wpot wpr Psi vth pm (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
             (ns_pf_s1_nf {&1, --(&1)} (\m:int. FP)) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) fm (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_V_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_PR_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_MEAN_LIFT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RANKUPD_STRES_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN REWRITE_TAC[ns_st_regular] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `bw:real`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2 - &3 * ns_kap`] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `am:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_pfru_om c g)
      (\w. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
             (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
             (ns_wave_pr c g us Hs (ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr))) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. (\z y. (lambda i. drop(ns_gpartial (ns69_h c) i
                               (\z y. pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)) z y)):real^3)
           (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot))
             (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
             (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_pf_s1_X (ns69_h c)
             (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
             (ns_pf_s1_V c Psi vth) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_pf_s1_X (ns69_h c)
             (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
             (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
             (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_pf_s1_linrem c g us (&1) t pr (\lab i q. Cx(&0)) FP (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_S1_GLIN_SMOOTH_S THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RANKUPD_LAMBDA3_SMOOTH THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
      GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_S1_GP_SMOOTH_S THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_X_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_X_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_X_SMOOTH THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `&1:int`;
                     `\lab:num#(int#int#int)#bool. \m:int. \i:num. \p:real^(3,2)finite_sum. Cx(&0)`;
                     `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                     `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                     `FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_LINREM_OM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[CNJ_CX; INT_ARITH `~(&1:int = &0)`] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO];
        DISCH_THEN(ACCEPT_TAC o BETA_RULE)]];
    ALL_TAC] THEN
  (* the residual update and the linear decomposition along the orbit *)
  SUBGOAL_THEN
   `!z y. pastecart z y IN ns_pfru_om c g
          ==> ns_st_res c g us (Hs UNION ns_pf_s1_H12 Hs)
                (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
                (\lab m p. wpr lab m p + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p) Psi vth pm' z y =
              ns_st_res c g us Hs wpot wpr Psi vth pm z y +
              ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
                (ns_wave_pr c g us Hs (ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr))) z y +
              (\z y. (lambda i. drop(ns_gpartial (ns69_h c) i
                        (\z y. pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)) z y)):real^3) z y +
              ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot))
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)))) z y +
              ns_pf_s1_X (ns69_h c)
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
                (ns_pf_s1_V c Psi vth) z y +
              (&1 / &2) % ns_pf_s1_X (ns69_h c)
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)))) z y /\
              ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
                (ns_wave_pr c g us Hs (ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr))) z y =
              ns_pf_s1_linrem c g us (&1) t pr (\lab i q. Cx(&0)) FP z y -
              ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y +
              ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
                (\lab m i p. f lab m i p + ns_pf_s1_nf {&1, --(&1)} (\m:int. FP) lab m i p) z y`
  (LABEL_TAC "upd") THENL
   [MAP_EVERY X_GEN_TAC [`z1:real^(3,1)finite_sum`; `y1:real^2`] THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_S1_RES_UPDATE THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_REWRITE_TAC[SUBSET_UNION] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      (SUBGOAL_THEN `~((m:int) IN {&1, --(&1)})` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                     `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                     `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `ns_pf_s1_nf {&1, --(&1)} (\m:int. FP)`;
                     `z1:real^(3,1)finite_sum`; `y1:real^2`] NS_PF_S1_WAVE_FIELD_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `Hs:int->bool`;
                     `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                     `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                     `FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `z1:real^(3,1)finite_sum`; `y1:real^2`] NS_PF_S2_G_DECOMP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ns_st_res c g us Hs wpot wpr Psi vth pm`;
    `ns_st_res c g us (Hs UNION ns_pf_s1_H12 Hs)
       (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
       (\lab m p. wpr lab m p + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p) Psi vth pm'`;
    `ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
       (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
       (ns_wave_pr c g us Hs (ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr)))`;
    `\z y. (lambda i. drop(ns_gpartial (ns69_h c) i
             (\z y. (pm':real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y) -
                    (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) z y)):real^3`;
    `ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot))
       (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))`;
    `ns_pf_s1_X (ns69_h c)
       (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
       (ns_pf_s1_V c Psi vth)`;
    `ns_pf_s1_X (ns69_h c)
       (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))
       (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t))))`;
    `ns_pf_s1_linrem c g us (&1) t pr (\lab i q. Cx(&0)) FP`;
    `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f`;
    `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
       (\lab m i p. f lab m i p + ns_pf_s1_nf {&1, --(&1)} (\m:int. FP) lab m i p)`;
    `ns_wave_field c g us (ns_pf_s1_H12 Hs) (&2 * ns_aexp (ns69_h c) + &1 / &2) fo`;
    `ns_wave_field c g us (ns_pf_s1_H12 Hs) (&2 * ns_aexp (ns69_h c) + &1 / &2) fs`;
    `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) fm`;
    `ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) (&2 * ns_aexp (ns69_h c) + &1 / &2)
       (ns_pf_s2_fN Hs f (\m:int. FP) fo fs fm)`;
    `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_R_ALGEBRA) THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_pfru_om c g)
      (\w. ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
             (\lab m i p. f lab m i p + ns_pf_s1_nf {&1, --(&1)} (\m:int. FP) lab m i p)
             (fstcart w) (sndcart w))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                   `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                   `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `ns_pf_s1_nf {&1, --(&1)} (\m:int. FP)`] NS_PF_S1_WAVE_FIELD_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:real^1` THEN
      USE_THEN "upd" (MP_TAC o SPECL [`ns_rot (cos(drop s)) (sin(drop s)) z`; `y:real^2`]) THEN
      ASM_SIMP_TAC[NS_PF_S1_OM_ROT];
      X_GEN_TAC `s:real^1` THEN
      USE_THEN "upd" (MP_TAC o SPECL [`ns_rot (cos(drop s)) (sin(drop s)) z`; `y:real^2`]) THEN
      ASM_SIMP_TAC[NS_PF_S1_OM_ROT];
      USE_THEN "upd" (MP_TAC o SPECL [`z:real^(3,1)finite_sum`; `y:real^2`]) THEN ASM_SIMP_TAC[];
      USE_THEN "upd" (MP_TAC o SPECL [`z:real^(3,1)finite_sum`; `y:real^2`]) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                     `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `\m:int. (FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`;
                     `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S2_WFN) THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                     `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                     `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `ns_pf_s1_nf {&1, --(&1)} (\m:int. FP)`;
                     `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_WAVE_FIELD_ADD) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC;
      CONV_TAC(RAND_CONV(DEPTH_CONV BETA_CONV)) THEN
      MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `g:ns69geo`;
                               `\p:real^(3,2)finite_sum. (pm':real^(3,2)finite_sum->real^1) p - pm p`;
                               `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_PD_AMEAN)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_MEAN_LIFT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      MATCH_MP_TAC NS_PF_CORE_AMEAN_WAVE_AT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_CORE_AMEAN_WAVE_AT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_CORE_AMEAN_WAVE_AT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* The remainder clause of the new state.                                    *)
let NS_PF_S2_R_NEW = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha bw (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm ao as am
    (pm':real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\ (!m. m IN Hs ==> --m IN Hs) /\ &1 IN Hs /\
     (!lab m i p. ~(m IN Hs) ==> wpot lab m i p = Cx(&0)) /\
     (!lab m p. ~(m IN Hs) ==> wpr lab m p = Cx(&0)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) bw (\lab. f lab m i)) /\
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
     ns_pf_s1_pair c g us alpha (&1) (\lab i q. Cx(&0)) t pr FP /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) ao (\lab. fo lab m i)) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) as (\lab. fs lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) am (\lab. fm lab m i)) /\
     smooth_map_on (ns_creg c g) pm'
     ==> let h = ns69_h c and qb = ns_bQ (ns69g_n0 g) / &2 and A2 = &2 * ns_aexp (ns69_h c) + &1 / &2 in
         let np = ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)
         and npr = ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) in
         let W = ns_gcurl h (ns_wave_pot c g us Hs np)
         and Wo = ns_gcurl h (ns_wave_pot c g us Hs wpot) and V = ns_pf_s1_V c Psi vth in
         let res' = ns_st_res c g us (Hs UNION ns_pf_s1_H12 Hs)
                      (\lab m i p. wpot lab m i p + np lab m i p)
                      (\lab m p. wpr lab m p + npr lab m p) Psi vth pm'
         and res = ns_st_res c g us Hs wpot wpr Psi vth pm in
         ns_pf_s1_flat h qb (ns_phys h (\z y. res z y - ns_amean res z y - ns_wave_field c g us Hs A2 f z y)) /\
         ns_pf_s1_flat h qb (ns_phys h (\z y. ns_pf_s1_X h Wo W z y - ns_amean (ns_pf_s1_X h Wo W) z y -
                                              ns_wave_field c g us (ns_pf_s1_H12 Hs) A2 fo z y)) /\
         ns_pf_s1_flat h qb (ns_phys h (\z y. ns_pf_s1_X h W V z y - ns_wave_field c g us Hs A2 fm z y)) /\
         ns_pf_s1_flat h qb (ns_phys h (\z y. ns_pf_s1_X h W W z y - ns_amean (ns_pf_s1_X h W W) z y -
                                              ns_wave_field c g us (ns_pf_s1_H12 Hs) A2 fs z y)) /\
         smooth_map_on (ns_local_domain h qb)
           (ns_phys h (\z y. res' z y - ns_amean res' z y -
                             ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) A2
                               (ns_pf_s2_fN Hs f (\m:int. FP) fo fs fm) z y))
         ==> ns_pf_s1_flat h qb
               (ns_phys h (\z y. res' z y - ns_amean res' z y -
                                 ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) A2
                                   (ns_pf_s2_fN Hs f (\m:int. FP) fo fs fm) z y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Rold") (CONJUNCTS_THEN2 (LABEL_TAC "Ro")
    (CONJUNCTS_THEN2 (LABEL_TAC "Rm") (CONJUNCTS_THEN2 (LABEL_TAC "Rs") (LABEL_TAC "sm"))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_S1_REG_FACTS o CONJ (ASSUME `ns69_setup c g us`)) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  (* the zero-source P9.1 remainder bracket is flat *)
  SUBGOAL_THEN
   `ns_pf_s1_flat (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
      (ns_phys (ns69_h c) (ns_pf_s1_linrem c g us (&1) t pr (\lab i q. Cx(&0)) FP))`
  (LABEL_TAC "Ls") THENL
   [UNDISCH_TAC `ns_pf_s1_pair c g us alpha (&1) (\lab i q. Cx(&0)) t pr FP` THEN
    REWRITE_TAC[ns_pf_s1_pair; ns_pf_s1_flat] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the angular means of the bracket and of the F1 remainder *)
  USE_THEN "Rm" (fun th -> LABEL_TAC "aRm" (MATCH_MP NS_PF_S1_FLAT_AMEAN
     (CONJ (ASSUME `&0 < ns69_h c`) (CONJ (ASSUME `ns69_h c < &1 / &2`) th)))) THEN
  USE_THEN "Ls" (fun th -> LABEL_TAC "aLs" (MATCH_MP NS_PF_S1_FLAT_AMEAN
     (CONJ (ASSUME `&0 < ns69_h c`) (CONJ (ASSUME `ns69_h c < &1 / &2`) th)))) THEN
  (* the right-hand side of the update identity is flat *)
  USE_THEN "Rold" (fun r0 -> USE_THEN "Ls" (fun l -> USE_THEN "aLs" (fun al ->
  USE_THEN "Ro" (fun ro -> USE_THEN "Rm" (fun rm -> USE_THEN "aRm" (fun arm ->
  USE_THEN "Rs" (fun rs ->
    let hp = ASSUME `&0 < ns69_h c` and hq = ASSUME `ns69_h c < &1 / &2` in
    let fadd a b = BETA_RULE(MATCH_MP NS_PF_S1_FLAT_ADD (CONJ hp (CONJ hq (CONJ a b))))
    and fsub a b = BETA_RULE(MATCH_MP NS_PF_S1_FLAT_SUB (CONJ hp (CONJ hq (CONJ a b))))
    and fcmul k a = BETA_RULE(SPEC k (MATCH_MP NS_PF_S1_FLAT_CMUL (CONJ hp (CONJ hq a)))) in
    LABEL_TAC "RHS" (fadd r0 (fadd (fsub l al) (fadd ro (fadd (fsub rm arm) (fcmul `&1 / &2` rs)))))))))))) THEN
  USE_THEN "RHS" (fun th -> MATCH_MP_TAC(MATCH_MP NS_PF_S1_FLAT_EQ_ALT th)) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM VECTOR_SUB_EQ] THEN
  MATCH_MP_TAC NS_PF_S1_AXIS_DENSE THEN
  ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THENL
     [USE_THEN "sm" MP_TAC; USE_THEN "RHS" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ns_pf_s1_flat])] THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  REWRITE_TAC[VECTOR_SUB_EQ; ns_phys] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `bw:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `FP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `ao:real`; `as:real`; `am:real`; `pm':real^(3,2)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`] NS_PF_S2_R_OFFAXIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ns_pfru_om; IN_ELIM_THM; FSTCART_PASTECART] THEN
    UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
    MP_TAC(SPEC `ns69g_n0 g` NS_PF_LABELS_BQ_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

print_string "NS_PF_S2_F1B_LOADED\n";;

(* ========================================================================= *)
(* Fragment fy: tools for the improved auxiliary average (9.14): the moment  *)
(* class S_alpha under the Z, T partials and the factor eps (SCLS_PD,        *)
(* SCLS_EPS), the finite-band raise of a mean class (MCLS_RAISE, for the     *)
(* bands n0 and n0 + 1 where the slow partition is incomplete), the product  *)
(* crho P as a radial moment (CRHO_PROD), and the class S_(cD + 1) of the    *)
(* weighted radial moments of the auxiliary averages (MOM_CLASS, from        *)
(* Proposition 8.4: M_theta = eps d_Z J_theta, M_z = eps d_Z (J_z + crho P)). *)
(* ========================================================================= *)

let NS_PF_S2_SCLS_PD = prove
 (`!h n0 alpha (G:num->real^2->real^N) i.
     &0 < h /\ h < &1 / &2 /\ 1 <= i /\ i <= 2 /\ ns_scls h n0 alpha G
     ==> ns_scls h n0 alpha (\n. partial_derivative i (G n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls; ns_wbound] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ztdom h)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_OPEN_ZTDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND l [i:num]`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL_APPEND; ALL; DIMINDEX_2]; ALL_TAC] THEN
  REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC]);;

let NS_PF_S2_SCLS_EPS = prove
 (`!h n0 alpha (G:num->real^2->real^N).
     &0 < h /\ h < &1 / &2 /\ ns_scls h n0 alpha G
     ==> ns_scls h n0 (alpha + &1) (\n y. ns_beps h n % G n y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls; ns_wbound] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ztdom h)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_OPEN_ZTDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN
  ASM_CASES_TAC `n0:num <= n` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `ns_ztdom h`; `ns_beps h n`; `(G:num->real^2->real^N) n`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[NORM_MUL] THEN
  SUBGOAL_THEN `abs(ns_beps h n) = ns_beps h n` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_REFL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:real^2`]) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_beps h n rpow (alpha + &1) = ns_beps h n * ns_beps h n rpow alpha` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `C * (ns_beps h n * ns_beps h n rpow alpha) * (ns_bS n * &1) pow b * &1 =
                ns_beps h n * (C * ns_beps h n rpow alpha * (ns_bS n * &1) pow b * &1)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* A rate on the first finitely many bands is absorbed by the constant.    *)
let NS_PF_S2_EPS_RATE = prove
 (`!h N n a b. &0 < h /\ n <= N
               ==> ns_beps h n rpow a <= (ns_beps h N rpow (a - b) + &1) * ns_beps h n rpow b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_BEPS) THEN
  MP_TAC(SPECL [`h:real`; `N:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_beps h N <= ns_beps h n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_beps] THEN MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[ns_bQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_beps h n rpow a = ns_beps h n rpow (a - b) * ns_beps h n rpow b` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
  ASM_CASES_TAC `&0 <= a - b` THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ &0 <= y ==> x <= y + &1`) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC RPOW_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= y + &1`) THEN
    SUBGOAL_THEN `a - b = --(b - a)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC]]);;

let NS_PF_S2_MCLS_RAISE = prove
 (`!(c:ns69ctx) n0 N a b (f:num->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= n0 /\ n0 <= N /\ ns_mcls c n0 a f /\ ns_mcls c N b f
     ==> ns_mcls c n0 b f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls; ns_wbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wa"))
                     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "wb")))))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "wa" (MP_TAC o C MP (ASSUME `ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l`) o
                 SPEC `l:num list`) THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` (LABEL_TAC "a1"))) THEN
  USE_THEN "wb" (MP_TAC o C MP (ASSUME `ALL (\i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)) l`) o
                 SPEC `l:num list`) THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` (LABEL_TAC "a2"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `KK = ns_beps (ns69_h c) N rpow (a - b) + &1` THEN
  SUBGOAL_THEN `&0 <= KK` ASSUME_TAC THENL
   [EXPAND_TAC "KK" THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &1`) THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`abs C1 * KK + abs C2`; `MAX b1 b2`] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN
  ASM_CASES_TAC `n0:num <= n` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= ns_bS n * ns_shelld c p` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
     [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`&1`; `ns_bS n`; `&1`; `ns_shelld c p`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[REAL_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!bb. bb <= MAX b1 b2
                     ==> (ns_bS n * ns_shelld c p) pow bb <= (ns_bS n * ns_shelld c p) pow (MAX b1 b2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `SD = (ns_bS n * ns_shelld c p) pow (MAX b1 b2)` THEN
  SUBGOAL_THEN `&0 <= SD` ASSUME_TAC THENL
   [EXPAND_TAC "SD" THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n rpow a /\ &0 <= ns_beps (ns69_h c) n rpow b` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_beps (ns69_h c) n rpow b * SD * ns_shellw c p <=
                ns_beps (ns69_h c) n rpow b * SD * ns_shellw c p` (K ALL_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `N:num <= n` THENL
   [SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN (if (N:num) <= n then ns_cshell c else {})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "a2" (MP_TAC o C MP (ASSUME `(p:real^(3,2)finite_sum) IN (if (N:num) <= n then ns_cshell c else {})`) o
                   SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs C2 * ns_beps (ns69_h c) n rpow b * SD * ns_shellw c p` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs C2 * ns_beps (ns69_h c) n rpow b * (ns_bS n * ns_shelld c p) pow b2 * ns_shellw c p` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_RULE `b2 <= MAX b1 b2`]];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= a * k ==> c2 <= a * k + c2`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]];
    SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN (if (n0:num) <= n then ns_cshell c else {})` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "a1" (MP_TAC o C MP (ASSUME `(p:real^(3,2)finite_sum) IN (if (n0:num) <= n then ns_cshell c else {})`) o
                   SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MP_TAC(SPECL [`ns69_h c`; `N:num`; `n:num`; `a:real`; `b:real`] NS_PF_S2_EPS_RATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs C1 * ns_beps (ns69_h c) n rpow a * SD * ns_shellw c p` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs C1 * ns_beps (ns69_h c) n rpow a * (ns_bS n * ns_shelld c p) pow b1 * ns_shellw c p` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_RULE `b1 <= MAX b1 b2`]];
      REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= z ==> x <= y + z`) THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(KK * ns_beps (ns69_h c) n rpow b) * SD * ns_shellw c p` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
          REWRITE_TAC[REAL_MUL_ASSOC; REAL_LE_REFL]];
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE]]]]);;

let NS_PF_S2_CRHO_PROD = prove
 (`!(c:ns69ctx) (g:ns69geo) (P:real^2->real^1) y.
     ns69_fixed c /\ ns_geo_mean c g /\ y IN ns_ztdom (ns69_h c)
     ==> ns_crho c g y * drop(P y) =
         &1 / &2 * ns_rmom 2 (\q. (ns_rhoc c g (fstcart q) * drop(P(ns_zt q))) % (vec 1:real^1)) y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN
   `ns_rmom 2 (\q. (ns_rhoc c g (fstcart q) * drop((P:real^2->real^1)(ns_zt q))) % (vec 1:real^1)) y =
    ns_rmom 2 (\q. drop(P y) % lift(ns_rhoc c g (fstcart q))) y`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_rmom] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real` THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ns_ymean] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `H:real^2` THEN
    REWRITE_TAC[ns_zt; FSTCART_PASTECART; VECTOR_3] THEN
    SUBGOAL_THEN `vector[(y:real^2)$1; y$2]:real^2 = y` SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]; ALL_TAC] THEN
    REWRITE_TAC[GSYM LIFT_EQ_CMUL; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `2`; `drop((P:real^2->real^1) y)`;
                 `\q:real^(3,2)finite_sum. lift(ns_rhoc c g (fstcart q))`; `y:real^2`] NS_PF_RADIAL_RMOM_CMUL1) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_RHO_ADM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_RADIAL_CRHO_RMOM] THEN REAL_ARITH_TAC);;

let NS_PF_S2_MOM_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) bw cE cEa cD (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\ 6 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> ns_scls (ns69_h c) (ns69g_n0 g) (cD + &1)
           (\n y. lift(ns_rmom 2 (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n 2) y)) /\
         ns_scls (ns69_h c) (ns69g_n0 g) (cD + &1)
           (\n y. lift(ns_rmom 1 (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n 3) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup] THEN DISCH_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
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
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> ?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2))) /\
    (?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3))) /\
    (?a. ns_mcls c (ns69g_n0 g) a (ns_st_gr c g us Hs wpot wpr Psi vth))`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [REPEAT CONJ_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  (* Proposition 8.4 at every band and (Z, T) point *)
  SUBGOAL_THEN
   `!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
          ==> ns_rmom 2 (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n 2) y =
              ns_beps (ns69_h c) n *
              drop(partial_derivative 1 (\y'. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y'$2)) y) /\
              ns_rmom 1 (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n 3) y =
              ns_beps (ns69_h c) n *
              drop(partial_derivative 1 (\y'. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y'$3 +
                                                   ns_crho c g y' * ns_st_defects c g us Hs wpot wpr Psi vth n y'$1)) y)`
  (LABEL_TAC "p84") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `n:num`; `y:real^2`] NS_PROP_8_4) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!e k. ns_rmom e (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k) y =
                        ns_rmom e (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$k)) y`
      (fun th -> REWRITE_TAC[th]) THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_RMOM_YMEAN_EQ THEN EXISTS_TAC `ns69_h c` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k`; `x:real^3`; `vec 0:real^2`]
                  NS_PF_RANKUPD_YMEAN_YCONST) THEN
    REWRITE_TAC[ns_pf_s2_ym; FSTCART_PASTECART];
    ALL_TAC] THEN
  (* the defect components *)
  SUBGOAL_THEN `!k. ns_scls (ns69_h c) (ns69g_n0 g) cD
                      (\n y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$k))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_SCLS_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  (* the axial family D_3 + crho D_1, with crho D_1 = 1/2 rmom_2 (rhoc D_1) *)
  SUBGOAL_THEN `ns_scls (ns69_h c) (ns69g_n0 g) cD
                  (\n y. lift(ns_rmom 2 (\q. (ns_rhoc c g (fstcart q) *
                                              ns_st_defects c g us Hs wpot wpr Psi vth n (ns_zt q)$1) % vec 1) y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `cD:real`; `2`;
                   `\n q. (ns_rhoc c g (fstcart q) *
                           ns_st_defects c g us Hs wpot wpr Psi vth n (ns_zt q)$1) % (vec 1:real^1)`]
                  NS_PF_RADIAL_SCLS_RMOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns69g_n0 g`; `cD:real`;
                   `\n y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$1)`] NS_PF_SB_RHO_SCLS) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_scls (ns69_h c) (ns69g_n0 g) cD
                  (\n y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$3 +
                              ns_crho c g y * ns_st_defects c g us Hs wpot wpr Psi vth n y$1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_SCLS_LOCAL THEN
    EXISTS_TAC `\n y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$3) +
                      lift(&1 / &2 * ns_rmom 2 (\q. (ns_rhoc c g (fstcart q) *
                                ns_st_defects c g us Hs wpot wpr Psi vth n (ns_zt q)$1) % vec 1) y)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CORE_SCLS_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_MU_SCLS_LCMUL THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`;
                     `\y:real^2. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$1)`;
                     `y:real^2`] NS_PF_S2_CRHO_PROD) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[LIFT_ADD]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_SCLS_LOCAL THEN
    EXISTS_TAC `\n y. ns_beps (ns69_h c) n %
                      partial_derivative 1 (\y'. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y'$2)) y` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_S2_SCLS_EPS THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MP_TAC(ISPECL [`ns69_h c`; `ns69g_n0 g`; `cD:real`;
                     `\n y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$2)`; `1`] NS_PF_S2_SCLS_PD) THEN
      ASM_REWRITE_TAC[ARITH];
      MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN STRIP_TAC THEN
      USE_THEN "p84" (MP_TAC o SPECL [`n:num`; `y:real^2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[LIFT_CMUL; LIFT_DROP]];
    MATCH_MP_TAC NS_PF_RADIAL_SCLS_LOCAL THEN
    EXISTS_TAC `\n y. ns_beps (ns69_h c) n %
                      partial_derivative 1 (\y'. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y'$3 +
                                                      ns_crho c g y' *
                                                      ns_st_defects c g us Hs wpot wpr Psi vth n y'$1)) y` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_S2_SCLS_EPS THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MP_TAC(ISPECL [`ns69_h c`; `ns69g_n0 g`; `cD:real`;
                     `\n y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$3 +
                                 ns_crho c g y * ns_st_defects c g us Hs wpot wpr Psi vth n y$1)`; `1`]
                    NS_PF_S2_SCLS_PD) THEN
      ASM_REWRITE_TAC[ARITH];
      MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN STRIP_TAC THEN
      USE_THEN "p84" (MP_TAC o SPECL [`n:num`; `y:real^2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[LIFT_CMUL; LIFT_DROP]]]);;

print_string "NS_PF_S2_FY_LOADED\n";;

(* ========================================================================= *)
(* Fragment fz: the waves of (9.13).  The signed increment L Sigma is real,  *)
(* the same at +-1 and transverse to the label normal; the new potentials   *)
(* at +-1 are its curl potentials, so the new velocity amplitudes are        *)
(* L Sigma plus the curl remainder (7.38), in W_(a + 1/2 - kap) by Lemma 7.7 *)
(* (RS_CUT); the old deviation vamp - w0 is a cut family in W_(17/25)        *)
(* (RW_CUT); the covariance change dw splits into the leading signed         *)
(* covariance P = B(w0, L Sigma) and the remainder (DW_SPLIT).               *)
(* ========================================================================= *)

(* The signed increment is real and the same at the harmonics +1 and -1.     *)
let NS_PF_S2_LSIG_PM = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) lab i p.
     ns_pf_core_lsig c g th Sg lab (--(&1)) i = ns_pf_core_lsig c g th Sg lab (&1) i /\
     cnj(ns_pf_core_lsig c g th Sg lab (&1) i p) = ns_pf_core_lsig c g th Sg lab (&1) i p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_pf_core_lsig] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX]);;

let NS_PF_S2_LSIG_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) lab (m:int) i.
     ~(m = &1 \/ m = --(&1)) ==> ns_pf_core_lsig c g th Sg lab m i = (\p. Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_pf_core_lsig] THEN ASM_REWRITE_TAC[]);;

(* The curl potential is complex linear in the amplitude.                    *)
let NS_PF_S2_CURLPOT_CMUL = prove
 (`!kk (n:real^3) (t:num->complex) a i.
     ns_curlpot kk n (\j. a * t j) i = a * ns_curlpot kk n t i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_curlpot; ns_ccross; complex_div] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

(* The signed increment is transverse to the label normal.                   *)
let NS_PF_S2_LSIG_NORMAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th (Sg:num->real^(3,2)finite_sum->real^2) lab (m:int)
    (p:real^(3,2)finite_sum).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g
     ==> ns_cdot (ns_lnorm c g us lab p) (\j. ns_pf_core_lsig c g th Sg lab m j p) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_core_lsig] THEN
  ASM_CASES_TAC `((m:int) = &1 \/ m = --(&1)) /\ (p:real^(3,2)finite_sum) IN ns_cshell c` THEN
  ASM_REWRITE_TAC[NS_PF_SI_CDOT_ZERO] THEN
  REWRITE_TAC[NS_PF_SI_CDOT_REAL; CX_INJ] THEN
  SUBGOAL_THEN `ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart(p:real^(3,2)finite_sum)) = &0 \/
                ns_lnorm c g us lab p dot ns_pf_cov_bhat c g th lab p = &0`
    (DISJ_CASES_THEN (fun th' -> REWRITE_TAC[th'; REAL_MUL_LZERO; REAL_MUL_RZERO])) THEN
  ASM_CASES_TAC `ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart(p:real^(3,2)finite_sum)) = &0` THEN
  ASM_REWRITE_TAC[ns_pf_cov_bhat] THEN
  ASM_CASES_TAC `sndcart(p:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THEN
  ASM_REWRITE_TAC[DOT_RZERO; DOT_RMUL; REAL_ENTIRE] THEN
  ASM_CASES_TAC `ns69g_psi g (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) / ns_Ls c g lab) = &0` THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISJ2_TAC THEN
  MATCH_MP_TAC NS_PF_SI_TH_NORMAL THEN
  MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[]);;

(* The new potentials at +-1 are the curl potentials of the signed increment. *)
let NS_PF_S2_NP_CURLPOT = prove
 (`!(c:ns69ctx) (g:ns69geo) us th (Sg:num->real^(3,2)finite_sum->real^2)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab (m:int) k (p:real^(3,2)finite_sum).
     (!lab i p. lab IN ns_labels c g
                ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * t lab i p =
                    ns_pf_core_lsig c g th Sg lab (&1) i p) /\
     lab IN ns_labels c g /\ (m = &1 \/ m = --(&1))
     ==> ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m k p =
         ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) (ns_lnorm c g us lab p)
                    (\k'. ns_pf_core_lsig c g th Sg lab m k' p) k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "psit") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `(\j:num. Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * t lab j p) =
                (\j. ns_pf_core_lsig c g th Sg lab (&1) j p)` (LABEL_TAC "fe") THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN USE_THEN "psit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ns_pf_s1_np; ns_pf_s1_cut; IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[int_neg_th; int_of_num_th; NS_PF_S2_LSIG_PM] THEN
  REWRITE_TAC[GSYM NS_PF_S2_CURLPOT_CMUL] THEN USE_THEN "fe" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[REAL_ARITH `x * --(&1) = --(x * &1)`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_SI_CURLPOT_NEG THEN
  REWRITE_TAC[NS_PF_S2_LSIG_PM]);;

(* The velocity amplitudes of the new waves at +-1: the signed increment     *)
(* plus the curl remainder of its curl potential (7.38).                     *)
let NS_PF_S2_VAMP_NP = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th (Sg:num->real^(3,2)finite_sum->real^2)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab (m:int) j (p:real^(3,2)finite_sum).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     (!lab. lab IN ns_labels c g ==> ~(ns_lp c g us lab = &0)) /\
     (!lab i p. lab IN ns_labels c g
                ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * t lab i p =
                    ns_pf_core_lsig c g th Sg lab (&1) i p) /\
     lab IN ns_labels c g /\ (m = &1 \/ m = --(&1)) /\ 1 <= j /\ j <= 3
     ==> ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m j p =
         ns_pf_core_lsig c g th Sg lab m j p +
         ns_curlrem (ns69_h c) (ns_lband lab)
           (\k p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) (ns_lnorm c g us lab p)
                             (\k'. ns_pf_core_lsig c g th Sg lab m k' p) k) j p`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m =
                (\k p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) (ns_lnorm c g us lab p)
                                  (\k'. ns_pf_core_lsig c g th Sg lab m k' p) k)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MAP_EVERY X_GEN_TAC [`k:num`; `q:real^(3,2)finite_sum`] THEN
    MATCH_MP_TAC NS_PF_S2_NP_CURLPOT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_vamp; GSYM ns_lnorm; ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!k. ns_pf_core_lsig c g th Sg lab m k p = Cx(&0)`
      (fun th -> REWRITE_TAC[th; NS_PF_SI_CURLPOT_ZERO; NS_PF_SI_CCROSS_ZERO; COMPLEX_MUL_RZERO]) THEN
    ASM_REWRITE_TAC[ns_pf_core_lsig]] THEN
  MP_TAC(ISPECL [`ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m`; `ns_lnorm c g us lab p`;
                 `\k. ns_pf_core_lsig c g th Sg lab m k p`; `j:num`] NS_PF_SI_CCROSS_CURLPOT) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_COV_KFREQ_GE) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN ASM_REWRITE_TAC[];
        REAL_ARITH_TAC];
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[int_neg_th; int_of_num_th] THEN
      REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o AP_TERM `\v:real^3. v$2`) THEN
    REWRITE_TAC[ns_lnorm; ns_pnormal; VECTOR_3; VEC_COMPONENT; real_div; REAL_ENTIRE; REAL_INV_EQ_0] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_S2_LSIG_NORMAL THEN
    MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[]]);;

(* A cut family in some class is cut in every class it belongs to.           *)
let NS_PF_S2_CUT_RAISE = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns_wcls_cut c g P alpha a /\ ns_wcls c g P beta a ==> ns_wcls_cut c g P beta a`,
  REWRITE_TAC[ns_wcls_cut] THEN MESON_TAC[]);;

(* The curl remainders of the signed increment (Lemma 7.7): the velocity    *)
(* amplitudes of the new waves minus the signed increment, in W_(a+1/2-kap). *)
let NS_PF_S2_RS_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th (Sg:num->real^(3,2)finite_sum->real^2) alpha
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (m:int) j.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ ns_pf_s2_l77 c g us /\
     (!lab. lab IN ns_labels c g ==> ~(ns_lp c g us lab = &0)) /\
     (!lab i p. lab IN ns_labels c g
                ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * t lab i p =
                    ns_pf_core_lsig c g th Sg lab (&1) i p) /\
     (!i. 1 <= i /\ i <= 3
          ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_pf_core_lsig c g th Sg lab (&1) i)) /\
     1 <= j /\ j <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - ns_kap)
           (\lab p. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m j p -
                    ns_pf_core_lsig c g th Sg lab m j p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `(m:int) = &1 \/ m = --(&1)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `(\lab p. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m j p -
                           ns_pf_core_lsig c g th Sg lab m j p) = (\lab p. vec 0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
      ASM_SIMP_TAC[NS_PF_S2_LSIG_OFF] THEN
      SUBGOAL_THEN `ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m j p = Cx(&0)`
        SUBST1_TAC THENL
       [MATCH_MP_TAC NS_PF_S1_VAMP_ZERO THEN GEN_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; ns_pf_s1_np; IN_INSERT; NOT_IN_EMPTY] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_VEC_0]];
      REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO]]] THEN
  UNDISCH_TAC `ns_pf_s2_l77 c g us` THEN REWRITE_TAC[ns_pf_s2_l77] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`alpha:real`; `m:int`;
     `\lab:num#(int#int#int)#bool. \k:num. \p:real^(3,2)finite_sum. ns_pf_core_lsig c g th Sg lab m k p`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN INT_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[NS_PF_S2_LSIG_PM; ETA_AX] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  MATCH_MP_TAC NS_PF_SI_WCLS_CUT_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                 `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                 `Sg:num->real^(3,2)finite_sum->real^2`;
                 `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`; `m:int`; `j:num`; `p:real^(3,2)finite_sum`] NS_PF_S2_VAMP_NP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC COMPLEX_RING);;

(* The deviation of the old velocity amplitudes from the primary amplitudes, *)
(* as cut families in W_(17/25).                                              *)
let NS_PF_S2_RW_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us th bw cE cEa cD (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (m:int) i.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_primary c g us (ns_pf_cov_w0 c g th) /\
     ns_pf_core_gstate c g us (ns_pf_cov_w0 c g th) bw cE cEa cD Hs wpot wpr Psi vth pm /\
     m IN Hs /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (&17 / &25)
           (\lab p. ns_vamp c g us wpot lab m i p - ns_pf_cov_w0 c g th lab m i p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ns69_fixed c /\ &0 < ns69g_r0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_slot_system] THEN
    DISCH_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `ns_pf_core_gstate c g us (ns_pf_cov_w0 c g th) bw cE cEa cD Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_S2_CUT_RAISE THEN EXISTS_TAC `&1 / &2` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `(\lab p. ns_vamp c g us wpot lab m i p - ns_pf_cov_w0 c g th lab m i p) =
                (\lab p. ns_vamp c g us wpot lab m i p + --(&1) % ns_pf_cov_w0 c g th lab m i p)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_CMUL; CX_NEG] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CORE_WCUT_ADD_LENV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_VAMP_CUT THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_S1_WCUT_CMUL_LENV THEN ASM_REWRITE_TAC[ETA_AX] THEN
    UNDISCH_TAC `ns_primary c g us (ns_pf_cov_w0 c g th)` THEN REWRITE_TAC[ns_primary] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(m:int) = &1` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(m:int) = --(&1)` THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\lab. ns_pf_cov_w0 c g th lab (--(&1)) i) = (\lab. ns_pf_cov_w0 c g th lab (&1) i)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_PF_SI_W0_FACTS]; ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[GSYM COMPLEX_VEC_0] THEN REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO]]]);;

(* The leading signed covariance P_ij = B(w0, L Sigma) of (9.13) and the      *)
(* remainder of the covariance change: the transverse correction with the    *)
(* old-wave deviation, the curl remainders, and the self-interaction.        *)
let ns_pf_s2_P = new_definition
 `ns_pf_s2_P (c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) n i j
             (p:real^(3,2)finite_sum) =
    ns_pf_s1_bil c g n {&1, --(&1)} (\lab m. ns_pf_cov_w0 c g th lab m i)
                 (\lab m. ns_pf_core_lsig c g th Sg lab m j) p +
    ns_pf_s1_bil c g n {&1, --(&1)} (\lab m. ns_pf_core_lsig c g th Sg lab m i)
                 (\lab m. ns_pf_cov_w0 c g th lab m j) p`;;

let ns_pf_s2_rem = new_definition
 `ns_pf_s2_rem (c:ns69ctx) (g:ns69geo) us th (Sg:num->real^(3,2)finite_sum->real^2) (Hs:int->bool)
               (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
               (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n i j
               (p:real^(3,2)finite_sum) =
    ns_pf_s1_bil c g n Hs (\lab m. ns_pf_cov_w0 c g th lab m i)
                 (\lab m q. ns_vamp c g us np lab m j q - ns_pf_core_lsig c g th Sg lab m j q) p +
    ns_pf_s1_bil c g n Hs (\lab m q. ns_vamp c g us wpot lab m i q - ns_pf_cov_w0 c g th lab m i q)
                 (\lab m. ns_pf_core_lsig c g th Sg lab m j) p +
    ns_pf_s1_bil c g n Hs (\lab m q. ns_vamp c g us wpot lab m i q - ns_pf_cov_w0 c g th lab m i q)
                 (\lab m q. ns_vamp c g us np lab m j q - ns_pf_core_lsig c g th Sg lab m j q) p +
    ns_pf_s1_bil c g n Hs (\lab m. ns_pf_core_lsig c g th Sg lab m i)
                 (\lab m q. ns_vamp c g us wpot lab m j q - ns_pf_cov_w0 c g th lab m j q) p +
    ns_pf_s1_bil c g n Hs (\lab m q. ns_vamp c g us np lab m i q - ns_pf_core_lsig c g th Sg lab m i q)
                 (\lab m. ns_pf_cov_w0 c g th lab m j) p +
    ns_pf_s1_bil c g n Hs (\lab m q. ns_vamp c g us np lab m i q - ns_pf_core_lsig c g th Sg lab m i q)
                 (\lab m q. ns_vamp c g us wpot lab m j q - ns_pf_cov_w0 c g th lab m j q) p +
    ns_pf_s1_bil c g n Hs (\lab m. ns_vamp c g us np lab m i) (\lab m. ns_vamp c g us np lab m j) p`;;

(* The covariance change splits into the leading term and the remainder.    *)
let NS_PF_S2_DW_SPLIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us th (Sg:num->real^(3,2)finite_sum->real^2) (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n i j (p:real^(3,2)finite_sum).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ &1 IN Hs /\ --(&1) IN Hs
     ==> ns_pf_s1_dw c g us Hs wpot np n i j p =
         ns_pf_s2_P c g th Sg n i j p + ns_pf_s2_rem c g us th Sg Hs wpot np n i j p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_s1_dw; ns_pf_s2_P; ns_pf_s2_rem] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `Hs:int->bool`;
                 `\lab m. ns_vamp c g us wpot lab m i`; `\lab m. ns_vamp c g us np lab m j`;
                 `\lab m. ns_pf_cov_w0 c g th lab m i`;
                 `\lab m q. ns_vamp c g us wpot lab m i q - ns_pf_cov_w0 c g th lab m i q`;
                 `\lab m. ns_pf_core_lsig c g th Sg lab m j`;
                 `\lab m q. ns_vamp c g us np lab m j q - ns_pf_core_lsig c g th Sg lab m j q`;
                 `p:real^(3,2)finite_sum`] NS_PF_S1_BIL_EXPAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `Hs:int->bool`;
                 `\lab m. ns_vamp c g us np lab m i`; `\lab m. ns_vamp c g us wpot lab m j`;
                 `\lab m. ns_pf_core_lsig c g th Sg lab m i`;
                 `\lab m q. ns_vamp c g us np lab m i q - ns_pf_core_lsig c g th Sg lab m i q`;
                 `\lab m. ns_pf_cov_w0 c g th lab m j`;
                 `\lab m q. ns_vamp c g us wpot lab m j q - ns_pf_cov_w0 c g th lab m j q`;
                 `p:real^(3,2)finite_sum`] NS_PF_S1_BIL_EXPAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `{&1, --(&1)} SUBSET (Hs:int->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `{&1:int, --(&1)}`; `Hs:int->bool`;
                 `\lab m. ns_pf_cov_w0 c g th lab m i`; `\lab m. ns_pf_core_lsig c g th Sg lab m j`;
                 `p:real^(3,2)finite_sum`] NS_PF_S1_BIL_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_pf_cov_w0];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `{&1:int, --(&1)}`; `Hs:int->bool`;
                 `\lab m. ns_pf_core_lsig c g th Sg lab m i`; `\lab m. ns_pf_cov_w0 c g th lab m j`;
                 `p:real^(3,2)finite_sum`] NS_PF_S1_BIL_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_pf_core_lsig];
    DISCH_THEN SUBST1_TAC] THEN
  VECTOR_ARITH_TAC);;

(* The class of a bilinear form of two cut families, lowered.               *)
let NS_PF_S2_BIL_CLASS_GE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha beta gamma
    (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) b.
     ns69_setup c g us /\ FINITE Hs /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. a lab m) /\
                      ns_wcls_cut c g (ns_lenv c g us) beta (\lab. b lab m)) /\
     gamma <= alpha + beta
     ==> ns_mcls c (ns69g_n0 g) gamma (\n p. ns_pf_s1_bil c g n Hs a b p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `alpha + beta:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_S1_BIL_CLASS THEN EXISTS_TAC `us:real` THEN ASM_SIMP_TAC[]);;

(* The remainder of the covariance change is in W_(B + 17/25 - kap) x ...:   *)
(* the class M_(B + 0.68 - kap) = M_(C + 0.18 - kap) of (9.13).               *)
let NS_PF_S2_REM_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us th (Sg:num->real^(3,2)finite_sum->real^2) (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) B i j.
     ns69_setup c g us /\ FINITE Hs /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     &7 / &10 <= B /\
     (!m k. m IN Hs /\ 1 <= k /\ k <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_pf_cov_w0 c g th lab m k) /\
                ns_wcls_cut c g (ns_lenv c g us) (B - ns_kap) (\lab. ns_pf_core_lsig c g th Sg lab m k) /\
                ns_wcls_cut c g (ns_lenv c g us) (&17 / &25)
                  (\lab q. ns_vamp c g us wpot lab m k q - ns_pf_cov_w0 c g th lab m k q) /\
                ns_wcls_cut c g (ns_lenv c g us) ((B - ns_kap) + &1 / &2 - ns_kap)
                  (\lab q. ns_vamp c g us np lab m k q - ns_pf_core_lsig c g th Sg lab m k q) /\
                ns_wcls_cut c g (ns_lenv c g us) (B - ns_kap) (\lab. ns_vamp c g us np lab m k)) /\
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> ns_mcls c (ns69g_n0 g) (B + &17 / &25 - ns_kap)
           (\n p. ns_pf_s2_rem c g us th Sg Hs wpot np n i j p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `0` NS_PF_S1_BEXP_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_s2_rem] THEN
  REPEAT(MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_PF_S2_BIL_CLASS_GE THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[] THENL
   [MAP_EVERY EXISTS_TAC [`&1 / &2`; `(B - ns_kap) + &1 / &2 - ns_kap`];
    MAP_EVERY EXISTS_TAC [`&17 / &25`; `B - ns_kap`];
    MAP_EVERY EXISTS_TAC [`&17 / &25`; `(B - ns_kap) + &1 / &2 - ns_kap`];
    MAP_EVERY EXISTS_TAC [`B - ns_kap`; `&17 / &25`];
    MAP_EVERY EXISTS_TAC [`(B - ns_kap) + &1 / &2 - ns_kap`; `&1 / &2`];
    MAP_EVERY EXISTS_TAC [`(B - ns_kap) + &1 / &2 - ns_kap`; `&17 / &25`];
    MAP_EVERY EXISTS_TAC [`B - ns_kap`; `B - ns_kap`]] THEN
  ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The leading signed covariance is in M_(B + 1/2 - kap).                     *)
let NS_PF_S2_P_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us th (Sg:num->real^(3,2)finite_sum->real^2) B i j.
     ns69_setup c g us /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     (!m k. (m = &1 \/ m = --(&1)) /\ 1 <= k /\ k <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_pf_cov_w0 c g th lab m k) /\
                ns_wcls_cut c g (ns_lenv c g us) (B - ns_kap) (\lab. ns_pf_core_lsig c g th Sg lab m k)) /\
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> ns_mcls c (ns69g_n0 g) (B + &1 / &2 - ns_kap) (\n p. ns_pf_s2_P c g th Sg n i j p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_s2_P] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_S2_BIL_CLASS_GE THEN EXISTS_TAC `us:real` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THENL
   [MAP_EVERY EXISTS_TAC [`&1 / &2`; `B - ns_kap`]; MAP_EVERY EXISTS_TAC [`B - ns_kap`; `&1 / &2`]] THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

(* Torus independence in the fstcart form.                                   *)
let NS_PF_S2_TSHIFT_FST = prove
 (`!(f:num->real^(3,2)finite_sum->real^N).
     (!n p a. f n (ns_tshift a p) = f n p) ==> !n p q. fstcart p = fstcart q ==> f n p = f n q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q = ns_tshift (sndcart q - sndcart p) (p:real^(3,2)finite_sum)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_tshift] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VECTOR_ARITH `(a:real^2) + (b - a) = b`; PASTECART_FST_SND];
    ASM_REWRITE_TAC[]]);;


(* The primary amplitudes are cut families in W_(1/2) at every harmonic.     *)
let NS_PF_S2_W0_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us th (m:int) i.
     ns_primary c g us (ns_pf_cov_w0 c g th) /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_pf_cov_w0 c g th lab m i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_primary] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(m:int) = &1` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(m:int) = --(&1)` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\lab. ns_pf_cov_w0 c g th lab (--(&1)) i) = (\lab. ns_pf_cov_w0 c g th lab (&1) i)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_PF_SI_W0_FACTS]; ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[GSYM COMPLEX_VEC_0] THEN REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO]]);;

(* The signed increment is a cut family at every harmonic.                   *)
let NS_PF_S2_LSIG_CUT_ALL = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha th (Sg:num->real^(3,2)finite_sum->real^2) (m:int) i.
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. ns_pf_core_lsig c g th Sg lab (&1) i)) /\
     1 <= i /\ i <= 3
     ==> ns_wcls_cut c g P alpha (\lab. ns_pf_core_lsig c g th Sg lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(m:int) = &1` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(m:int) = --(&1)` THENL
   [ASM_REWRITE_TAC[NS_PF_S2_LSIG_PM; ETA_AX] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `Sg:num->real^(3,2)finite_sum->real^2`] NS_PF_S2_LSIG_OFF) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO]]);;

let NS_PF_S2_P_ETA = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) n i j.
     ns_pf_s2_P c g th Sg n i j =
     (\p. ns_pf_s1_bil c g n {&1, --(&1)} (\lab m. ns_pf_cov_w0 c g th lab m i)
                       (\lab m. ns_pf_core_lsig c g th Sg lab m j) p +
          ns_pf_s1_bil c g n {&1, --(&1)} (\lab m. ns_pf_core_lsig c g th Sg lab m i)
                       (\lab m. ns_pf_cov_w0 c g th lab m j) p)`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_s2_P]);;

print_string "NS_PF_S2_FZ_LOADED\n";;

(* ========================================================================= *)
(* Fragment fv: the auxiliary averages and the chart views.  Linearity and  *)
(* the factors 1/R of the auxiliary average; the average of a band view at  *)
(* a chart point (Haar invariance of the J-powers); the auxiliary averages  *)
(* of the tangential rows and the moment-corrected sources are band views   *)
(* of global physical fields (for the gluing of Sigma across the bands in    *)
(* the exact covariance identity).                                           *)
(* ========================================================================= *)

(* The physical torus mean of the angular mean of the residual (row k), as  *)
(* a global lifted field, and the physical moment-corrected source.         *)
let ns_pf_s2_yg = new_definition
 `ns_pf_s2_yg (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
              (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
              (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
              (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
              (pm:real^(3,2)finite_sum->real^1) k (P:real^(3,2)finite_sum) =
    ns_ymean (\Q. lift(ns_pfru_gm (ns_st_res c g us Hs wpot wpr Psi vth pm) Q$k)) (fstcart P)`;;

let ns_pf_s2_gsrc = new_definition
 `ns_pf_s2_gsrc (c:ns69ctx) (Yg:real^(3,2)finite_sum->real^1) e kk (sg:real->real)
                (w:real^(3,2)finite_sum) =
    Yg w - (ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart w)) rpow kk *
            sg((fstcart w)$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart w)))) *
            ns_pfru_phys e Yg (ns_pfru_mzt (fstcart w))) % vec 1`;;

(* Auxiliary averages: linearity, the radial chart operator, 1/R factors.    *)
let NS_PF_S2_YMEAN_ADD = prove
 (`!h (A:real^(3,2)finite_sum->real^N) B x.
     smooth_map_on (ns_ldom h) A /\ smooth_map_on (ns_ldom h) B /\ x IN ns_cdom h
     ==> ns_ymean (\q. A q + B q) x = ns_ymean A x + ns_ymean B x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MATCH_MP_TAC INTEGRAL_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[]);;

let NS_PF_S2_YMEAN_RINV = prove
 (`!h (F0:real^(3,2)finite_sum->real^1) k x.
     smooth_map_on (ns_ldom h) F0 /\ x IN ns_cdom h
     ==> ns_ymean (\q. lift(k * inv((fstcart q)$1) * drop(F0 q))) x =
         lift(k * inv(x$1) * drop(ns_ymean F0 x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL; LIFT_DROP; VECTOR_MUL_ASSOC] THEN
  MP_TAC(ISPECL [`F0:real^(3,2)finite_sum->real^1`; `\z:real^3. k * inv(z$1)`; `x:real^3`]
                NS_PF_MEANFIX_YMEAN_CMUL_FST) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  DISJ1_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_S2_FIBRE_SMOOTH = prove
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

let NS_PF_S2_BQ_RPOW_NZ = prove
 (`!n a. ~(ns_bQ n rpow a = &0)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]);;

(* The auxiliary average of a band view at a chart point (as in the view     *)
(* lemma of Step 3 in ns_pf_step3.ml): the fibre of the view is the          *)
(* physical fibre read through J^(-clev), and the J-power preserves the      *)
(* torus mean (Haar).                                                        *)
let NS_PF_S2_YMEAN_VIEW = prove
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
    REWRITE_TAC[VECTOR_MUL_ASSOC] THEN SIMP_TAC[REAL_MUL_LINV; NS_PF_S2_BQ_RPOW_NZ; VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ff:real^2->real^N) continuous_on (:real^2)` ASSUME_TAC THENL
   [USE_THEN "ff" SUBST1_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC NS_PF_S2_FIBRE_SMOOTH THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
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

(* The auxiliary averages of the tangential rows are band views of the      *)
(* torus mean of the angular mean of the physical residual.                 *)
let NS_PF_S2_YM_VIEW = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1) alpha k n (p:real^(3,2)finite_sum).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_mcls c (ns69g_n0 g) alpha (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$k)) /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k p =
         ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2)
           (ns_pf_s2_yg c g us Hs wpot wpr Psi vth pm k) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_pf_s2_ym; ns_view; ns_pf_s2_yg; FSTCART_PASTECART] THEN
  ABBREV_TAC `x = fstcart (p:real^(3,2)finite_sum)` THEN
  SUBGOAL_THEN `(x:real^3) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = ns_chart (ns69_h c) n (ns_unchart (ns69_h c) n x)`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[NS_PF_LABELS_UNCHART]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_S2_YMEAN_VIEW THEN ASM_REWRITE_TAC[NS_PF_LABELS_UNCHART] THEN
  UNDISCH_TAC `ns_mcls c (ns69g_n0 g) alpha (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$k))` THEN
  REWRITE_TAC[ns_mcls] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `n:num`; `q:real^(3,2)finite_sum`] NS_PF_RANKUPD_MRES_VIEW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_view; VECTOR_MUL_COMPONENT; LIFT_CMUL]);;

(* The moment-corrected source F - b M of a band view is a band view (as     *)
(* NS_PF_RANKUPD_PIN_VIEW for the pressure moment).                          *)
let NS_PF_S2_SRC_VIEW = prove
 (`!(c:ns69ctx) n0 alpha a (YM:num->real^(3,2)finite_sum->real^1) (Yg:real^(3,2)finite_sum->real^1)
    e kk (sg:real->real) n (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_mcls c n0 alpha YM /\
     (!n p. n0 <= n /\ p IN ns_ldom (ns69_h c) ==> YM n p = ns_view (ns69_h c) n a Yg p) /\
     &2 * kk = --(&e + &1) /\ n0 <= n /\ p IN ns_ldom (ns69_h c)
     ==> lift(drop(YM n p) - ns_qs (ns69_h c) (fstcart p) rpow kk *
                             sg((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) *
                             ns_rmom e (YM n) (ns_zt p)) =
         ns_view (ns69_h c) n a (ns_pf_s2_gsrc c Yg e kk sg) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n:num`; `a:real`; `e:num`; `(YM:num->real^(3,2)finite_sum->real^1) n`;
                 `Yg:real^(3,2)finite_sum->real^1`; `ns_zt p`] NS_PF_RANKUPD_RMOM_BF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_zt] THEN MATCH_MP_TAC NS_PF_RANKUPD_LDOM_ZT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RANKUPD_MCLS_BF THEN MAP_EVERY EXISTS_TAC [`n0:num`; `alpha:real`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `x = fstcart (p:real^(3,2)finite_sum)` THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1 /\ &0 < x$3 /\ &0 < ns_qs (ns69_h c) x` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfru_zphys (ns69_h c) n (ns_zt p) = ns_pfru_mzt (ns_unchart (ns69_h c) n x)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_zt; ns_pfru_zphys; NS_PF_RANKUPD_MZT_UNCHART; VECTOR_2]; ALL_TAC] THEN
  REWRITE_TAC[ns_view; ns_pf_s2_gsrc; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_Q_UNCHART; NS_PF_LABELS_UNCHART] THEN
  SUBGOAL_THEN `(sqrt(ns_bQ n) * x$1) / sqrt(ns_bQ n * ns_qs (ns69_h c) x) = x$1 / sqrt(ns_qs (ns69_h c) x)`
    SUBST1_TAC THENL
   [SIMP_TAC[SQRT_MUL; REAL_LT_IMP_LE; NS_PF_RANKUPD_BQ_POS; ASSUME `&0 < ns_qs (ns69_h c) x`] THEN
    SUBGOAL_THEN `&0 < sqrt(ns_bQ n)` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN REWRITE_TAC[NS_PF_RANKUPD_BQ_POS]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SIMP_TAC[RPOW_MUL; REAL_LT_IMP_LE; NS_PF_RANKUPD_BQ_POS; ASSUME `&0 < ns_qs (ns69_h c) x`] THEN
  SUBGOAL_THEN `ns_bQ n rpow (a - (&e + &1) / &2) = ns_bQ n rpow a * ns_bQ n rpow kk` SUBST1_TAC THENL
   [SIMP_TAC[GSYM RPOW_ADD; NS_PF_RANKUPD_BQ_POS] THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_SUB; DROP_CMUL; DROP_VEC; LIFT_DROP] THEN CONV_TAC REAL_RING);;

(* The auxiliary average commutes with the radial chart operator (the same   *)
(* statement as NS_PF_SI_YMEAN_COPR of ns_pf_step_init.ml, which is not      *)
(* loaded here).                                                             *)
let NS_PF_S2_YMEAN_COPR = prove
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

(* The auxiliary average of a radial row cop_r P + k/R P of a smooth         *)
(* periodic P whose auxiliary average is a given slow field T0.              *)
let NS_PF_S2_ROWP_EXACT = prove
 (`!h n (Pt:real^(3,2)finite_sum->real^1) (T0:real^(3,2)finite_sum->real^1) k x y.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) Pt /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> Pt (ns_tshift a p) = Pt p) /\
     (!q. q IN ns_ldom h ==> ns_ymean Pt (fstcart q) = T0 q) /\ x IN ns_cdom h
     ==> ns_ymean (\q. lift(drop(ns_cop_r h n Pt q) + k * inv((fstcart q)$1) * drop(Pt q))) x =
         lift(drop(ns_cop_r h n T0 (pastecart x y)) + k * inv(x$1) * drop(T0 (pastecart x y)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h) /\ (!q. q IN ns_ldom h ==> &0 < (fstcart q)$1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (x:real^3) (y:real^2) IN ns_ldom h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (ns_cop_r h n (Pt:real^(3,2)finite_sum->real^1))` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_MU_COP_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h)
                  (\q. lift(k * inv((fstcart q)$1) * drop((Pt:real^(3,2)finite_sum->real^1) q)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_SM_CMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_MU_SM_MUL THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MP_TAC(SPECL [`h:real`; `1`] NS_PF_RADIAL_RINV_SMOOTH) THEN ASM_REWRITE_TAC[REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\q. lift(drop(ns_cop_r h n Pt q) + k * inv((fstcart q)$1) * drop((Pt:real^(3,2)finite_sum->real^1) q))) =
                (\q. ns_cop_r h n Pt q + lift(k * inv((fstcart q)$1) * drop(Pt q)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_ADD; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`h:real`; `ns_cop_r h n (Pt:real^(3,2)finite_sum->real^1)`;
                 `\q. lift(k * inv((fstcart q)$1) * drop((Pt:real^(3,2)finite_sum->real^1) q))`; `x:real^3`]
                NS_PF_S2_YMEAN_ADD)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pt:real^(3,2)finite_sum->real^1`; `k:real`; `x:real^3`] NS_PF_S2_YMEAN_RINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Pt:real^(3,2)finite_sum->real^1`; `x:real^3`; `y:real^2`]
                NS_PF_S2_YMEAN_COPR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `\p:real^(3,2)finite_sum. ns_ymean (Pt:real^(3,2)finite_sum->real^1) (fstcart p)`;
                 `T0:real^(3,2)finite_sum->real^1`; `pastecart (x:real^3) (y:real^2)`] NS_PF_RANKUPD_COP_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN `ns_ymean (Pt:real^(3,2)finite_sum->real^1) x = (T0:real^(3,2)finite_sum->real^1) (pastecart x (y:real^2))` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (x:real^3) (y:real^2)` o
      check (fun th -> can (find_term ((=) `T0:real^(3,2)finite_sum->real^1`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART];
    REWRITE_TAC[LIFT_ADD; LIFT_DROP]]);;

(* The fixed interior bump times an S_alpha family of (Z, T) is in M_alpha.  *)
let NS_PF_S2_BUMP_CLASS = prove
 (`!(c:ns69ctx) n0 alpha kk (sg:real->real) (G:num->real^2->real^1).
     ns69_fixed c /\ 1 <= n0 /\ smooth_map_on (:real^1) (lift o sg o drop) /\
     (!u. ~(sg u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)) /\
     ns_scls (ns69_h c) n0 alpha G
     ==> ns_mcls c n0 alpha
           (\n p. lift(ns_qs (ns69_h c) (fstcart p) rpow kk *
                       sg((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) *
                       drop(G n (ns_zt p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_M) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `ns69_m1 c`; `ns69_m2 c`;
                 `G:num->real^2->real^1`;
                 `\y:real^3. lift(y$3 rpow kk * (sg:real->real)(y$1 / sqrt(y$3)))`] NS_PF_RANKUPD_SM_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; NS_PF_RADIAL_BUMPK_SMOOTH] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfrad_gam; VECTOR_3; GSYM LIFT_NUM; LIFT_EQ] THEN
    MATCH_MP_TAC NS_PF_RADIAL_BUMPK_ZERO THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `p IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ns_pfrad_gam; VECTOR_3; LIFT_DROP] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM LIFT_EQ_CMUL] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC);;

(* A mean class from band n0 on is a mean class from any later band on.      *)
let NS_PF_S2_MCLS_N0_MONO = prove
 (`!(c:ns69ctx) n0 n1 a (f:num->real^(3,2)finite_sum->real^N).
     ns_mcls c n0 a f /\ n0 <= n1 ==> ns_mcls c n1 a f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls; ns_wbound] THEN STRIP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o
    check (fun th -> can (find_term (fun t -> is_const t && fst(dest_const t) = "iterated_partial")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN MAP_EVERY X_GEN_TAC [`n:num`; `x:real^(3,2)finite_sum`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real^(3,2)finite_sum`]) THEN
  SUBGOAL_THEN `n0 <= n:num` (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_S2_YMEAN_FIBRE_EQ = prove
 (`!(f:real^(3,2)finite_sum->real^N) f' x.
     (!y. f(pastecart x y) = f'(pastecart x y)) ==> ns_ymean f x = ns_ymean f' x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_S2_MCLS_REG = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^N) n.
     ns_mcls c n0 a f /\ n0 <= n
     ==> smooth_map_on (ns_ldom (ns69_h c)) (f n) /\
         (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a ==> f n (ns_tshift a p) = f n p)`,
  REWRITE_TAC[ns_mcls] THEN MESON_TAC[]);;

(* The class of a radial row cop_r D + k/R D + cop_z E.                      *)
let NS_PF_S2_ROW_CLASS = prove
 (`!(c:ns69ctx) n0 a b gamma k0 (D:num->real^(3,2)finite_sum->real^1) (E:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 a D /\ ns_mcls c n0 b E /\
     gamma <= a - ns_kap /\ gamma <= b + &1
     ==> ns_mcls c n0 gamma
           (\n q. lift(drop(ns_cop_r (ns69_h c) n (D n) q) + k0 * inv((fstcart q)$1) * drop(D n q) +
                       drop(ns_cop_z (ns69_h c) n (E n) q)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `0` NS_PF_S1_BEXP_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `a - ns_kap` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `D:num->real^(3,2)finite_sum->real^1`]
                  NS_PF_S1_MCLS_COPR1) THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC NS_PF_S1_MCLS_RINV1 THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `b + &1` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `b:real`; `E:num->real^(3,2)finite_sum->real^1`]
                  NS_PF_S1_MCLS_COPZ1) THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]]);;

(* The improved auxiliary average of a tangential row (Step 2, (9.14)): the  *)
(* row change splits into the leading signed covariance, whose auxiliary     *)
(* average T0 has the radial divergence bump - <MR>_Y (bands n0 + 2 on), and *)
(* the remainder; the bands n0, n0 + 1 are raised by the finite-band lemma.  *)
let NS_PF_S2_YMEAN_ROW = prove
 (`!(c:ns69ctx) n0 (MR':num->real^(3,2)finite_sum->real) (MR:num->real^(3,2)finite_sum->real)
    (D:num->real^(3,2)finite_sum->real^1) (E:num->real^(3,2)finite_sum->real^1)
    (Pt:num->real^(3,2)finite_sum->real^1) (Rm:num->real^(3,2)finite_sum->real^1)
    (T0:num->real^(3,2)finite_sum->real^1) (bump:num->real^(3,2)finite_sum->real)
    k0 a1 aD aR aP aB gamma.
     ns69_fixed c /\ 4 <= n0 /\
     ns_mcls c n0 a1 (\n p. lift(MR n p)) /\
     ns_mcls c n0 a1 (\n p. ns_ymean (\q. lift(MR n q)) (fstcart p)) /\
     ns_mcls c n0 aD D /\ ns_mcls c n0 aD E /\ ns_mcls c n0 aR Rm /\ ns_mcls c n0 aP Pt /\
     ns_mcls c n0 aB (\n p. lift(bump n p)) /\
     (!n q. n0 <= n /\ q IN ns_ldom (ns69_h c)
            ==> MR' n q = MR n q + drop(ns_cop_r (ns69_h c) n (D n) q) +
                          k0 * inv((fstcart q)$1) * drop(D n q) + drop(ns_cop_z (ns69_h c) n (E n) q)) /\
     (!n q. n0 <= n /\ q IN ns_ldom (ns69_h c) ==> D n q = Pt n q + Rm n q) /\
     (!n q. n0 + 2 <= n /\ q IN ns_ldom (ns69_h c) ==> ns_ymean (Pt n) (fstcart q) = T0 n q) /\
     (!n p. n0 + 2 <= n /\ p IN ns_ldom (ns69_h c)
            ==> drop(ns_cop_r (ns69_h c) n (T0 n) p) + k0 * inv((fstcart p)$1) * drop(T0 n p) =
                bump n p - drop(ns_ymean (\q. lift(MR n q)) (fstcart p))) /\
     aD - ns_kap <= a1 /\ gamma <= aB /\ gamma <= aR - ns_kap /\ gamma <= aD + &1
     ==> ns_mcls c n0 gamma (\n p. ns_ymean (\q. lift(MR' n q)) (fstcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPEC `0` NS_PF_S1_BEXP_FACTS) THEN STRIP_TAC THEN
  ABBREV_TAC `rowD = \n q. lift(drop(ns_cop_r (ns69_h c) n ((D:num->real^(3,2)finite_sum->real^1) n) q) +
                                k0 * inv((fstcart q)$1) * drop(D n q) +
                                drop(ns_cop_z (ns69_h c) n ((E:num->real^(3,2)finite_sum->real^1) n) q))` THEN
  ABBREV_TAC `rowR = \n q. lift(drop(ns_cop_r (ns69_h c) n ((Rm:num->real^(3,2)finite_sum->real^1) n) q) +
                                k0 * inv((fstcart q)$1) * drop(Rm n q) +
                                drop(ns_cop_z (ns69_h c) n ((E:num->real^(3,2)finite_sum->real^1) n) q))` THEN
  SUBGOAL_THEN `ns_mcls c n0 (aD - ns_kap) (rowD:num->real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "rowD" THEN MATCH_MP_TAC NS_PF_S2_ROW_CLASS THEN
    MAP_EVERY EXISTS_TAC [`aD:real`; `aD:real`] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_mcls c n0 gamma (rowR:num->real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "rowR" THEN MATCH_MP_TAC NS_PF_S2_ROW_CLASS THEN
    MAP_EVERY EXISTS_TAC [`aR:real`; `aD:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the auxiliary average of the new row, on all bands *)
  SUBGOAL_THEN
   `!n p. n0 <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_ymean (\q. lift((MR':num->real^(3,2)finite_sum->real) n q)) (fstcart p) =
              ns_ymean (\q. lift(MR n q)) (fstcart p) + ns_ymean ((rowD:num->real^(3,2)finite_sum->real^1) n) (fstcart p)`
  (LABEL_TAC "yall") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
     [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ns_ymean (\q. lift((MR:num->real^(3,2)finite_sum->real) n q) +
                              (rowD:num->real^(3,2)finite_sum->real^1) n q) (fstcart (p:real^(3,2)finite_sum))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_S2_YMEAN_FIBRE_EQ THEN X_GEN_TAC `y:real^2` THEN BETA_TAC THEN
      SUBGOAL_THEN `pastecart (fstcart (p:real^(3,2)finite_sum)) (y:real^2) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `pastecart (fstcart (p:real^(3,2)finite_sum)) (y:real^2)`] o
        check (fun th -> can (find_term ((=) `MR':num->real^(3,2)finite_sum->real`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "rowD" THEN
      REWRITE_TAC[LIFT_ADD];
      MATCH_MP_TAC NS_PF_S2_YMEAN_ADD THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a1:real`;
                       `\n p. lift((MR:num->real^(3,2)finite_sum->real) n p)`; `n:num`] NS_PF_S2_MCLS_REG) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MATCH_MP_TAC NS_PF_S1_MCLS_SMOOTH THEN
        MAP_EVERY EXISTS_TAC [`n0:num`; `aD - ns_kap`] THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* the class on all bands *)
  SUBGOAL_THEN `ns_mcls c n0 (aD - ns_kap)
                  (\n p. ns_ymean (\q. lift((MR':num->real^(3,2)finite_sum->real) n q)) (fstcart p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n (p:real^(3,2)finite_sum). ns_ymean (\q. lift((MR:num->real^(3,2)finite_sum->real) n q)) (fstcart p) +
                      ns_ymean ((rowD:num->real^(3,2)finite_sum->real^1) n) (fstcart p)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `a1:real` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_RADIAL_MCLS_YMEAN THEN ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN BETA_TAC THEN USE_THEN "yall" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* from band n0 + 2 on: the exact cancellation of the leading term *)
  SUBGOAL_THEN `ns_mcls c (n0 + 2) gamma
                  (\n p. ns_ymean (\q. lift((MR':num->real^(3,2)finite_sum->real) n q)) (fstcart p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n (p:real^(3,2)finite_sum). lift((bump:num->real^(3,2)finite_sum->real) n p) +
                      ns_ymean ((rowR:num->real^(3,2)finite_sum->real^1) n) (fstcart p)` THEN
    REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THENL
     [MATCH_MP_TAC NS_PF_S2_MCLS_N0_MONO THEN EXISTS_TAC `n0:num` THEN REWRITE_TAC[LE_ADD] THEN
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `aB:real` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_RADIAL_MCLS_YMEAN THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `n0 <= n:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
     [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `aP:real`; `Pt:num->real^(3,2)finite_sum->real^1`; `n:num`]
                  NS_PF_S2_MCLS_REG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `aR:real`; `Rm:num->real^(3,2)finite_sum->real^1`; `n:num`]
                  NS_PF_S2_MCLS_REG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    (* the leading row and its smoothness *)
    ABBREV_TAC `rowP = \q. lift(drop(ns_cop_r (ns69_h c) n ((Pt:num->real^(3,2)finite_sum->real^1) n) q) +
                                k0 * inv((fstcart q)$1) * drop(Pt n q))` THEN
    SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (rowP:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
     [EXPAND_TAC "rowP" THEN REWRITE_TAC[LIFT_ADD; LIFT_DROP; ETA_AX] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_ldom (ns69_h c)`; `(Pt:num->real^(3,2)finite_sum->real^1) n`]
                      NS_PF_MU_COP_SMOOTH) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
          SIMP_TAC[ETA_AX]];
        MATCH_MP_TAC NS_PF_MU_SM_CMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_PF_MU_SM_MUL THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
        MP_TAC(SPECL [`ns69_h c`; `1`] NS_PF_RADIAL_RINV_SMOOTH) THEN ASM_REWRITE_TAC[REAL_POW_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) ((rowR:num->real^(3,2)finite_sum->real^1) n)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_S1_MCLS_SMOOTH THEN MAP_EVERY EXISTS_TAC [`n0:num`; `gamma:real`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* the row of D splits on ldom *)
    SUBGOAL_THEN `!q. q IN ns_ldom (ns69_h c)
                      ==> (rowD:num->real^(3,2)finite_sum->real^1) n q =
                          (rowP:real^(3,2)finite_sum->real^1) q + (rowR:num->real^(3,2)finite_sum->real^1) n q`
    ASSUME_TAC THENL
     [X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["rowD"; "rowP"; "rowR"] THEN BETA_TAC THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_ldom (ns69_h c)`; `(Pt:num->real^(3,2)finite_sum->real^1) n`;
                     `(Rm:num->real^(3,2)finite_sum->real^1) n`; `(D:num->real^(3,2)finite_sum->real^1) n`;
                     `q:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; LIFT_DROP] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "yall" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN `ns_ymean ((rowD:num->real^(3,2)finite_sum->real^1) n) (fstcart (p:real^(3,2)finite_sum)) =
                  ns_ymean (rowP:real^(3,2)finite_sum->real^1) (fstcart p) + ns_ymean (rowR n) (fstcart p)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ns_ymean (\q. (rowP:real^(3,2)finite_sum->real^1) q +
                                 (rowR:num->real^(3,2)finite_sum->real^1) n q) (fstcart (p:real^(3,2)finite_sum))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_S2_YMEAN_FIBRE_EQ THEN X_GEN_TAC `y:real^2` THEN BETA_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
        MATCH_MP_TAC NS_PF_S2_YMEAN_ADD THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[ETA_AX]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_ymean (rowP:real^(3,2)finite_sum->real^1) (fstcart p) =
                  lift((bump:num->real^(3,2)finite_sum->real) n p -
                       drop(ns_ymean (\q. lift((MR:num->real^(3,2)finite_sum->real) n q)) (fstcart p)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "rowP" THEN
      MP_TAC(ISPECL [`ns69_h c`; `n:num`; `(Pt:num->real^(3,2)finite_sum->real^1) n`;
                     `(T0:num->real^(3,2)finite_sum->real^1) n`; `k0:real`;
                     `fstcart (p:real^(3,2)finite_sum)`; `sndcart (p:real^(3,2)finite_sum)`] NS_PF_S2_ROWP_EXACT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[PASTECART_FST_SND] THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LIFT_SUB; LIFT_DROP] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_S2_MCLS_RAISE THEN
  MAP_EVERY EXISTS_TAC [`n0 + 2`; `aD - ns_kap`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

print_string "NS_PF_S2_FV_LOADED\n";;

(* ========================================================================= *)
(* Fragment fo: the stress pair Sigma (NS_PF_S2_SG_FACTS, proved: class    *)
(* from Lemma 8.2 and the bump transfer, torus independence, and the        *)
(* radial divergence identities from the Cor 8.5 core), the gluing        *)
(* NS_PF_S2_SG_VIEW, and the improved auxiliary averages (9.14)            *)
(* NS_PF_S2_YMEAN (both rows through NS_PF_S2_YMEAN_ROW).                   *)
(* ========================================================================= *)

(* The moment-corrected sources are in the class of the auxiliary averages. *)
let NS_PF_S2_SRC_CLASS = prove
 (`!(c:ns69ctx) n0 alpha e kk (sg:real->real) (YM:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ smooth_map_on (:real^1) (lift o sg o drop) /\
     (!u. ~(sg u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)) /\
     ns_mcls c n0 alpha YM
     ==> ns_mcls c n0 alpha
           (\n p. lift(drop(YM n p) -
                       ns_qs (ns69_h c) (fstcart p) rpow kk *
                       sg((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) *
                       ns_rmom e (YM n) (ns_zt p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_M) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `e:num`; `YM:num->real^(3,2)finite_sum->real^1`]
         NS_PF_RADIAL_SCLS_RMOM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `ns69_m1 c`; `ns69_m2 c`;
                 `\n (y:real^2). lift(ns_rmom e ((YM:num->real^(3,2)finite_sum->real^1) n) y)`;
                 `\y:real^3. lift(y$3 rpow kk * (sg:real->real)(y$1 / sqrt(y$3)))`] NS_PF_RANKUPD_SM_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; NS_PF_RADIAL_BUMPK_SMOOTH] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfrad_gam; VECTOR_3; GSYM LIFT_NUM; LIFT_EQ] THEN
    MATCH_MP_TAC NS_PF_RADIAL_BUMPK_ZERO THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `p IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\n p. lift(drop((YM:num->real^(3,2)finite_sum->real^1) n p) -
                ns_qs (ns69_h c) (fstcart p) rpow kk *
                (sg:real->real)((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) *
                ns_rmom e (YM n) (ns_zt p))) =
    (\n p. YM n p -
           drop((\y:real^3. lift(y$3 rpow kk * sg(y$1 / sqrt(y$3)))) (ns_pfrad_gam (ns69_h c) p)) %
           (\n (y:real^2). lift(ns_rmom e (YM n) y)) n (ns_zt p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfrad_gam; VECTOR_3; LIFT_DROP; GSYM LIFT_CMUL; LIFT_SUB] THEN
    REWRITE_TAC[LIFT_DROP; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_SUB THEN ASM_REWRITE_TAC[]);;

(* The stress pair: class, torus independence, radial divergence identities. *)
let NS_PF_S2_SRC_ETA = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1) n e k (sg:real->real) kk.
     ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk =
     (\p. lift(drop(ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k p) -
               ns_qs (ns69_h c) (fstcart p) rpow kk *
               sg((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) *
               ns_rmom e (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k) (ns_zt p)))`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_s2_src]);;

let NS_PF_S2_SG_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) bw cE cEa cD (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\ 6 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     cEa <= cD + &1 /\
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> ns_mcls c (ns69g_n0 g) cEa (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) /\
         (!n p a. ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm n (ns_tshift a p) =
                  ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm n p) /\
         (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                ==> drop(ns_cop_r (ns69_h c) n (\q. lift(ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm n q$1)) p) +
                    &2 / (fstcart p)$1 * ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm n p$1 =
                    --drop(ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 2 2 (ns69g_sgth g) (--(&3 / &2)) p) /\
                    drop(ns_cop_r (ns69_h c) n (\q. lift(ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm n q$2)) p) +
                    inv((fstcart p)$1) * ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm n p$2 =
                    --drop(ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 1 3 (ns69g_sgz g) (--(&1)) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup] THEN DISCH_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(REWRITE_RULE[ns_geo_mean] (ASSUME `ns_geo_mean c g`)) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(smooth_map_on (:real^1) (lift o ns69g_sgth g o drop) /\
     (!u. ~(ns69g_sgth g u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c))) /\
    (smooth_map_on (:real^1) (lift o ns69g_sgz g o drop) /\
     (!u. ~(ns69g_sgz g u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `ns69g_sgth g` th) THEN MP_TAC(SPEC `ns69g_sgz g` th)) o
      check (fun th -> is_forall (concl th) && can (find_term ((=) `ns69g_rhob g`)) (concl th))) THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the auxiliary averages *)
  SUBGOAL_THEN
   `!k. k = 2 \/ k = 3
        ==> ns_mcls c (ns69g_n0 g) cEa (\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!k. (\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k) =
                       (\n p. ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$k)) (fstcart p))`
      (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_s2_ym]; ALL_TAC] THEN
    UNDISCH_TAC `ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
    GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the sources are torus independent *)
  SUBGOAL_THEN
   `!n e k sg kk q (a:real^2).
      ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk (ns_tshift a q) =
      ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk q`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_s2_src; ns_pf_s2_ym; ns_tshift; FSTCART_PASTECART; ns_zt]; ALL_TAC] THEN
  (* the classes of the sources and of the stress pair *)
  SUBGOAL_THEN
   `!e k sg kk. (k = 2 \/ k = 3) /\ e <= 2 /\ smooth_map_on (:real^1) (lift o sg o drop) /\
                (!u. ~(sg u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c))
                ==> ns_mcls c (ns69g_n0 g) cEa
                      (\n p. --(ns_Te c g n e (ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk) p))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NS_PF_RADIAL_MCLS_NEG THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `e:num`; `cEa:real`;
                   `\n. ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk`] NS_LEMMA_8_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `cEa:real`; `e:num`; `kk:real`; `sg:real->real`;
                     `\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k`] NS_PF_S2_SRC_CLASS) THEN
      ASM_SIMP_TAC[ETA_AX] THEN REWRITE_TAC[NS_PF_S2_SRC_ETA; ETA_AX];
      SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm =
                  (\n p. vector[drop(--(ns_Te c g n 2 (ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 2 2
                                                       (ns69g_sgth g) (--(&3 / &2))) p));
                                drop(--(ns_Te c g n 1 (ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 1 3
                                                       (ns69g_sgz g) (--(&1))) p))]:real^2)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_s2_sg]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_S2_MCLS_VEC2 THEN ASM_REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s2_sg] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `2`;
                   `ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 2 2 (ns69g_sgth g) (--(&3 / &2))`]
           NS_PF_RADIAL_TE_YINDEP) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `1`;
                   `ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 1 3 (ns69g_sgz g) (--(&1))`]
           NS_PF_RADIAL_TE_YINDEP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pf_s2_sg; VECTOR_2; LIFT_DROP; ETA_AX] THEN
    SUBGOAL_THEN
     `!e k sg kk. (k = 2 \/ k = 3) /\ e <= 2 /\ smooth_map_on (:real^1) (lift o sg o drop) /\
                  (!u. ~(sg u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)) /\
                  real_integral (real_interval[sqrt(&2 * ns69_m1 c),sqrt(&2 * ns69_m2 c)]) (\u. u pow e * sg u) = &1 /\
                  &2 * kk = --(&(e + 1))
                  ==> drop(ns_cop_r (ns69_h c) n
                             (\q. --(ns_Te c g n e (ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk) q)) p) +
                      &e / (fstcart p)$1 *
                      drop(--(ns_Te c g n e (ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk) p)) =
                      --drop(ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk p)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) cEa (\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k)` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `cEa:real`;
                     `\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k`; `n:num`] NS_PF_RADIAL_MCLS_ADM) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `cEa:real`; `e:num`;
                     `\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k`] NS_PF_RADIAL_SCLS_RMOM) THEN
      REWRITE_TAC[ns_scls] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rsm") ASSUME_TAC) THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `e:num`; `kk:real`; `sg:real->real`;
                     `ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k`;
                     `\y. ns_rmom e (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k) y`] NS_PF_RADIAL_C85_CORE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
        TRY(REWRITE_TAC[ns_pf_s2_ym; ns_tshift; FSTCART_PASTECART] THEN NO_TAC) THEN
        USE_THEN "rsm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[ETA_AX; GSYM NS_PF_S2_SRC_ETA] THEN
      DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `drop`) THEN REWRITE_TAC[DROP_ADD; DROP_CMUL; DROP_NEG] THEN
      REWRITE_TAC[ns_pf_s2_src; real_div; REAL_MUL_LID];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `2`; `ns69g_sgth g`; `--(&3 / &2)`]) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DROP_NEG] THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; REAL_ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `3`; `ns69g_sgz g`; `--(&1)`]) THEN
      ASM_REWRITE_TAC[REAL_POW_1] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DROP_NEG] THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; REWRITE_TAC[real_div; REAL_MUL_LID] THEN REAL_ARITH_TAC]]]);;

(* The stress pair is a band view of a global physical pair (the gluing of   *)
(* Sigma across the bands).                                                   *)
let NS_PF_S2_SG_VIEW = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) bw cE cEa cD (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\ 6 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> ?GS. !n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                    ==> ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm n p =
                        ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) GS p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup] THEN DISCH_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr Psi vth pm` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_GSTATE_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                          `bw:real`; `cE:real`; `cEa:real`; `cD:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ns_geo_mean] (ASSUME `ns_geo_mean c g`)) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(smooth_map_on (:real^1) (lift o ns69g_sgth g o drop) /\
     (!u. ~(ns69g_sgth g u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c))) /\
    (smooth_map_on (:real^1) (lift o ns69g_sgz g o drop) /\
     (!u. ~(ns69g_sgz g u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `ns69g_sgth g` th) THEN MP_TAC(SPEC `ns69g_sgz g` th)) o
      check (fun th -> is_forall (concl th) && can (find_term ((=) `ns69g_rhob g`)) (concl th))) THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  (* the sources as band views *)
  SUBGOAL_THEN
   `!e k sg kk. (k = 2 \/ k = 3) /\ smooth_map_on (:real^1) (lift o sg o drop) /\
                (!u. ~(sg u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)) /\
                &2 * kk = --(&e + &1)
                ==> !n. ns69g_n0 g <= n
                        ==> ns_pfru_bf c (ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk) /\
                            (!p. p IN ns_ldom (ns69_h c)
                                 ==> ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk p =
                                     ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2)
                                       (ns_pf_s2_gsrc c (ns_pf_s2_yg c g us Hs wpot wpr Psi vth pm k) e kk sg) p)`
  (LABEL_TAC "srcv") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) cE (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$k)) /\
                  ns_mcls c (ns69g_n0 g) cEa (\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k)`
      STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k) =
                    (\n p. ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$k)) (fstcart p))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_s2_ym]; ALL_TAC] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `cEa:real`;
                     `\n. ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n e k sg kk`; `n:num`]
                    NS_PF_RANKUPD_MCLS_BF) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `cEa:real`; `e:num`; `kk:real`; `sg:real->real`;
                     `\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k`] NS_PF_S2_SRC_CLASS) THEN
      ASM_SIMP_TAC[ETA_AX] THEN REWRITE_TAC[NS_PF_S2_SRC_ETA; ETA_AX];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[NS_PF_S2_SRC_ETA] THEN
      MP_TAC(BETA_RULE(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `cEa:real`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                     `\n. ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n k`;
                     `ns_pf_s2_yg c g us Hs wpot wpr Psi vth pm k`; `e:num`; `kk:real`; `sg:real->real`;
                     `n:num`; `p:real^(3,2)finite_sum`] NS_PF_S2_SRC_VIEW)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S2_YM_VIEW THEN
      EXISTS_TAC `cE:real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the radial primitives as band views *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `2`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                 `ns_pf_s2_gsrc c (ns_pf_s2_yg c g us Hs wpot wpr Psi vth pm 2) 2 (--(&3 / &2)) (ns69g_sgth g)`;
                 `\n. ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 2 2 (ns69g_sgth g) (--(&3 / &2))`]
                NS_PF_RANKUPD_TE_VIEW) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `1`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                 `ns_pf_s2_gsrc c (ns_pf_s2_yg c g us Hs wpot wpr Psi vth pm 3) 1 (--(&1)) (ns69g_sgz g)`;
                 `\n. ns_pf_s2_src c g us Hs wpot wpr Psi vth pm n 1 3 (ns69g_sgz g) (--(&1))`]
                NS_PF_RANKUPD_TE_VIEW) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [USE_THEN "srcv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "tz")] THEN
  ANTS_TAC THENL
   [USE_THEN "srcv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "tt")] THEN
  EXISTS_TAC `\w:real^(3,2)finite_sum.
                vector[drop(--(ns_pfru_te c g 2
                          (ns_pf_s2_gsrc c (ns_pf_s2_yg c g us Hs wpot wpr Psi vth pm 2) 2 (--(&3 / &2))
                                         (ns69g_sgth g)) w));
                       drop(--(ns_pfru_te c g 1
                          (ns_pf_s2_gsrc c (ns_pf_s2_yg c g us Hs wpot wpr Psi vth pm 3) 1 (--(&1))
                                         (ns69g_sgz g)) w))]:real^2` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_s2_sg] THEN
  USE_THEN "tt" (fun th -> ASM_SIMP_TAC[th]) THEN USE_THEN "tz" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[REAL_ARITH `(x + &1 / &2) - &1 / &2 = x`] THEN
  REWRITE_TAC[ns_view; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT;
              DROP_NEG; DROP_CMUL] THEN
  REAL_ARITH_TAC);;

let NS_PF_S2_YMEAN = prove
 (`!(c:ns69ctx) (g:ns69geo) us j (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (pm':real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\ 8 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pf_s2_l77 c g us /\
     &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\ ns_covmat_ok c g (ns_pf_cov_H c g th) /\
     ns69_cyclable c g us (ns_pf_cov_w0 c g th) /\
     ns_pf_core_gstate c g us (ns_pf_cov_w0 c g th) (ns_Bexp j + &2 / &5) (ns_Cexp j - ns_kap)
                       (ns_Cexp j - ns_kap) (ns_Cexp j - ns_kap) Hs wpot wpr Psi vth pm /\
     &1 IN Hs /\
     (!lab i p. lab IN ns_labels c g
                ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * t lab i p =
                    ns_pf_core_lsig c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) lab (&1) i p) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) (ns_Bexp j - ns_kap)
                  (\lab. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m i)) /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (ns_Hexp j) (\p. pm' p - pm p) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_st_mres c g us (Hs UNION ns_pf_s1_H12 Hs)
                  (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
                  (\lab m p. wpr lab m p + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p)
                  Psi vth pm' n p$2 =
                ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 +
                drop(ns_cop_r (ns69_h c) n
                       (ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 2) p) +
                &2 / (fstcart p)$1 *
                drop(ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 2 p) +
                drop(ns_cop_z (ns69_h c) n
                       (ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 3 2) p) /\
                ns_st_mres c g us (Hs UNION ns_pf_s1_H12 Hs)
                  (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
                  (\lab m p. wpr lab m p + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p)
                  Psi vth pm' n p$3 =
                ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 +
                drop(ns_cop_r (ns69_h c) n
                       (ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 3) p) +
                inv((fstcart p)$1) *
                drop(ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 3 p) +
                drop(ns_cop_z (ns69_h c) n
                       (\q. ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 3 3 q +
                            ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q) q) p))
     ==> !k. k = 2 \/ k = 3
             ==> ns_mcls c (ns69g_n0 g) (ns_Cexp j + &17 / &100)
                   (\n p. ns_ymean (\q. lift(ns_st_mres c g us (Hs UNION ns_pf_s1_H12 Hs)
                                              (\lab m i p. wpot lab m i p +
                                                           ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
                                              (\lab m p. wpr lab m p +
                                                         ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p)
                                              Psi vth pm' n q$k)) (fstcart p))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "rows" o
    check (fun th -> can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_cop_z")) (concl th))) THEN
  MP_TAC(SPEC `j:num` NS_PF_S1_BEXP_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_Cexp j = ns_Bexp j + &1 / &2 /\ ns_Hexp j = (ns_Bexp j + &1 / &2) - &2 * ns_kap`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [REWRITE_TAC[NS_PF_S2_CEXP]; ALL_TAC] THEN
  SUBGOAL_THEN `ns69_fixed c /\ &0 < ns69g_r0 g /\ &0 < us /\ 1 <= ns69g_n0 g /\ 4 <= ns69g_n0 g /\
                6 <= ns69g_n0 g`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_slot_system] THEN
    DISCH_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_CORE_ENVELOPE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_primary c g us (ns_pf_cov_w0 c g th)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_cyclable c g us (ns_pf_cov_w0 c g th)` THEN SIMP_TAC[ns69_cyclable]; ALL_TAC] THEN
  (* the old state *)
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr Psi vth pm` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_GSTATE_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`ns_pf_cov_w0 c g th`;
                          `ns_Bexp j + &2 / &5`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ns_pf_core_gstate]
    (ASSUME `ns_pf_core_gstate c g us (ns_pf_cov_w0 c g th) (ns_Bexp j + &2 / &5) ((ns_Bexp j + &1 / &2) - ns_kap)
                       ((ns_Bexp j + &1 / &2) - ns_kap) ((ns_Bexp j + &1 / &2) - ns_kap) Hs wpot wpr Psi vth pm`)) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `--(&1:int) IN Hs` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match [] `!m:int. m IN s ==> --m IN s`) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the stress pair: class, torus independence, divergence identities, view *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_cov_w0 c g th`;
                 `ns_Bexp j + &2 / &5`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                 `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_S2_SG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgc") (CONJUNCTS_THEN2 (LABEL_TAC "sgt") (LABEL_TAC "sgd"))) THEN
  SUBGOAL_THEN `!n p q. fstcart p = fstcart q ==> ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm n p = ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm n q` (LABEL_TAC "sgf") THENL
   [MATCH_MP_TAC NS_PF_S2_TSHIFT_FST THEN USE_THEN "sgt" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_cov_w0 c g th`;
                 `ns_Bexp j + &2 / &5`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                 `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_S2_SG_VIEW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `GS:real^(3,2)finite_sum->real^2` (LABEL_TAC "sgv")) THEN
  (* the signed increment *)
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3
                    ==> ns_wcls_cut c g (ns_lenv c g us) (ns_Bexp j - ns_kap)
                          (\lab. ns_pf_core_lsig c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) lab (&1) i)` (LABEL_TAC "lcut") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                   `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                   `ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm`; `i:num`] NS_PF_S2_LSIG_CLASS) THEN
    ASM_REWRITE_TAC[GSYM NS_PF_S2_SFAC_ETA; ETA_AX; GSYM NS_PF_S2_LSIG_FORM_FUN] THEN
    REWRITE_TAC[REAL_ARITH `((x + &1 / &2) - k) - &1 / &2 = x - k`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c g ==> ~(ns_lp c g us lab = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
      check (fun th -> can (find_term (fun t -> is_const t && fst(dest_const t) = "integer")) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the wave families of (9.13) *)
  SUBGOAL_THEN
   `!m k. m IN Hs /\ 1 <= k /\ k <= 3
          ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_pf_cov_w0 c g th lab m k) /\
              ns_wcls_cut c g (ns_lenv c g us) (ns_Bexp j - ns_kap) (\lab. ns_pf_core_lsig c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) lab m k) /\
              ns_wcls_cut c g (ns_lenv c g us) (&17 / &25)
                (\lab q. ns_vamp c g us wpot lab m k q - ns_pf_cov_w0 c g th lab m k q) /\
              ns_wcls_cut c g (ns_lenv c g us) ((ns_Bexp j - ns_kap) + &1 / &2 - ns_kap)
                (\lab q. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m k q - ns_pf_core_lsig c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) lab m k q) /\
              ns_wcls_cut c g (ns_lenv c g us) (ns_Bexp j - ns_kap) (\lab. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m k)`
  (LABEL_TAC "cls") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_S2_W0_CUT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S2_LSIG_CUT_ALL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S2_RW_CUT THEN
      MAP_EVERY EXISTS_TAC [`ns_Bexp j + &2 / &5`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                            `(ns_Bexp j + &1 / &2) - ns_kap`; `Hs:int->bool`;
                            `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                            `pm:real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S2_RS_CUT THEN MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the covariance changes, their leading terms and remainders *)
  SUBGOAL_THEN `FINITE (Hs:int->bool)` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j'. 1 <= i /\ i <= 3 /\ 1 <= j' /\ j' <= 3
           ==> ns_mcls c (ns69g_n0 g) ((ns_Bexp j - ns_kap) + &1 / &2)
                 (\n. ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n i j')` (LABEL_TAC "dwc") THENL
   [MATCH_MP_TAC NS_PF_S1_DW_CLASS THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j'. 1 <= i /\ i <= 3 /\ 1 <= j' /\ j' <= 3
           ==> ns_mcls c (ns69g_n0 g) (ns_Bexp j + &17 / &25 - ns_kap)
                 (\n. ns_pf_s2_rem c g us th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n i j')` (LABEL_TAC "remc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`; `ns_Bexp j`; `i:num`; `j':num`] NS_PF_S2_REM_CLASS) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "cls" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j'. 1 <= i /\ i <= 3 /\ 1 <= j' /\ j' <= 3
           ==> ns_mcls c (ns69g_n0 g) (ns_Bexp j + &1 / &2 - ns_kap)
                 (\n. ns_pf_s2_P c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) n i j')` (LABEL_TAC "pc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm`; `ns_Bexp j`; `i:num`; `j':num`] NS_PF_S2_P_CLASS) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `k:num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(m:int) IN Hs /\ 1 <= k /\ k <= 3`
      (fun th -> USE_THEN "cls" (MP_TAC o C MATCH_MP th)) THENL
     [POP_ASSUM MP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* the exact leading identity (NS_PF_S2_COV_EXACT) *)
  SUBGOAL_THEN
   `!n q k. ns69g_n0 g + 2 <= n /\ q IN ns_ldom (ns69_h c) /\ (k = 1 \/ k = 2)
            ==> ns_ymean (ns_pf_s2_P c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) n 1 (k + 1)) (fstcart q) = lift((ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) n q$k)`
  (LABEL_TAC "cex") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REWRITE_TAC[NS_PF_S2_P_ETA] THEN
    MATCH_MP_TAC NS_PF_S2_COV_EXACT THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                          `GS:real^(3,2)finite_sum->real^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the weighted radial moments (Prop 8.4) and the bump terms b M *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_cov_w0 c g th`;
                 `ns_Bexp j + &2 / &5`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                 `(ns_Bexp j + &1 / &2) - ns_kap`;
                 `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_S2_MOM_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mom2") (LABEL_TAC "mom3")) THEN
  MP_TAC(REWRITE_RULE[ns_geo_mean] (ASSUME `ns_geo_mean c g`)) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(smooth_map_on (:real^1) (lift o ns69g_sgth g o drop) /\
     (!u. ~(ns69g_sgth g u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c))) /\
    (smooth_map_on (:real^1) (lift o ns69g_sgz g o drop) /\
     (!u. ~(ns69g_sgz g u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `ns69g_sgth g` th) THEN MP_TAC(SPEC `ns69g_sgz g` th)) o
      check (fun th -> is_forall (concl th) && can (find_term ((=) `ns69g_rhob g`)) (concl th))) THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `((ns_Bexp j + &1 / &2) - ns_kap) + &1`; `--(&3 / &2)`;
                 `ns69g_sgth g`; `\n (y:real^2). lift(ns_rmom 2 (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n 2) y)`] NS_PF_S2_BUMP_CLASS) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(LABEL_TAC "bump2") THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `((ns_Bexp j + &1 / &2) - ns_kap) + &1`; `--(&1)`;
                 `ns69g_sgz g`; `\n (y:real^2). lift(ns_rmom 1 (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n 3) y)`] NS_PF_S2_BUMP_CLASS) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(LABEL_TAC "bump3") THEN
  (* the two tangential rows *)
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
   [MP_TAC(BETA_RULE(ISPECL
      [`c:ns69ctx`; `ns69g_n0 g`;
       `\n q. ns_st_mres c g us (Hs UNION ns_pf_s1_H12 Hs) (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p) (\lab m p. wpr lab m p + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p) Psi vth pm' n q$2`;
       `\n q. ns_st_mres c g us Hs wpot wpr Psi vth pm n q$2`;
       `\n. ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 2`;
       `\n. ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 3 2`;
       `\n. ns_pf_s2_P c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) n 1 2`;
       `\n. ns_pf_s2_rem c g us th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 2`;
       `\n (q:real^(3,2)finite_sum). lift((ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) n q$1)`;
       `\n (p:real^(3,2)finite_sum). ns_qs (ns69_h c) (fstcart p) rpow --(&3 / &2) *
                 ns69g_sgth g ((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) *
                 ns_rmom 2 (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n 2) (ns_zt p)`;
       `&2`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j - ns_kap) + &1 / &2`;
       `ns_Bexp j + &17 / &25 - ns_kap`; `ns_Bexp j + &1 / &2 - ns_kap`;
       `((ns_Bexp j + &1 / &2) - ns_kap) + &1`; `(ns_Bexp j + &1 / &2) + &17 / &100`]
      NS_PF_S2_YMEAN_ROW)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(USE_THEN "dwc" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN ARITH_TAC) THEN
    TRY(USE_THEN "remc" MATCH_MP_TAC THEN ARITH_TAC) THEN
    TRY(USE_THEN "pc" MATCH_MP_TAC THEN ARITH_TAC) THEN
    TRY(ASM_REAL_ARITH_TAC) THENL
     [MAP_EVERY X_GEN_TAC [`n:num`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      USE_THEN "rows" (MP_TAC o C MP (CONJ (ASSUME `ns69g_n0 g <= n`)
                                         (ASSUME `(q:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)`)) o
                       SPECL [`n:num`; `q:real^(3,2)finite_sum`]) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[real_div; REAL_MUL_ASSOC];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S2_DW_SPLIT THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      USE_THEN "cex" (MP_TAC o SPECL [`n:num`; `q:real^(3,2)finite_sum`; `1`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      USE_THEN "sgd" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
      REWRITE_TAC[ns_pf_s2_src; ns_pf_s2_ym; LIFT_DROP; DROP_NEG; real_div] THEN REAL_ARITH_TAC];
    MP_TAC(BETA_RULE(ISPECL
      [`c:ns69ctx`; `ns69g_n0 g`;
       `\n q. ns_st_mres c g us (Hs UNION ns_pf_s1_H12 Hs) (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p) (\lab m p. wpr lab m p + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p) Psi vth pm' n q$3`;
       `\n q. ns_st_mres c g us Hs wpot wpr Psi vth pm n q$3`;
       `\n. ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 3`;
       `\n (q:real^(3,2)finite_sum). ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 3 3 q +
                 ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q) q`;
       `\n. ns_pf_s2_P c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) n 1 3`;
       `\n. ns_pf_s2_rem c g us th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 3`;
       `\n (q:real^(3,2)finite_sum). lift((ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) n q$2)`;
       `\n (p:real^(3,2)finite_sum). ns_qs (ns69_h c) (fstcart p) rpow --(&1) *
                 ns69g_sgz g ((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) *
                 ns_rmom 1 (ns_pf_s2_ym c g us Hs wpot wpr Psi vth pm n 3) (ns_zt p)`;
       `&1`; `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - &2 * ns_kap`;
       `ns_Bexp j + &17 / &25 - ns_kap`; `ns_Bexp j + &1 / &2 - ns_kap`;
       `((ns_Bexp j + &1 / &2) - ns_kap) + &1`; `(ns_Bexp j + &1 / &2) + &17 / &100`]
      NS_PF_S2_YMEAN_ROW)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(USE_THEN "remc" MATCH_MP_TAC THEN ARITH_TAC) THEN
    TRY(USE_THEN "pc" MATCH_MP_TAC THEN ARITH_TAC) THEN
    TRY(ASM_REAL_ARITH_TAC) THENL
     [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `(ns_Bexp j - ns_kap) + &1 / &2` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [USE_THEN "dwc" MATCH_MP_TAC THEN ARITH_TAC; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `(ns_Bexp j - ns_kap) + &1 / &2` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [USE_THEN "dwc" MATCH_MP_TAC THEN ARITH_TAC; ASM_REAL_ARITH_TAC];
        FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_Mcls")) (concl th) &&
                                                can (find_term ((=) `pm':real^(3,2)finite_sum->real^1`)) (concl th))) THEN
        REWRITE_TAC[ns_Mcls; ETA_AX]];
      MAP_EVERY X_GEN_TAC [`n:num`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      USE_THEN "rows" (MP_TAC o C MP (CONJ (ASSUME `ns69g_n0 g <= n`)
                                         (ASSUME `(q:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)`)) o
                       SPECL [`n:num`; `q:real^(3,2)finite_sum`]) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[REAL_MUL_LID];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S2_DW_SPLIT THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      USE_THEN "cex" (MP_TAC o SPECL [`n:num`; `q:real^(3,2)finite_sum`; `2`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      USE_THEN "sgd" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
      REWRITE_TAC[ns_pf_s2_src; ns_pf_s2_ym; LIFT_DROP; DROP_NEG; real_div] THEN REAL_ARITH_TAC]]);;

print_string "NS_PF_S2_FO_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the new waves of Step 2 (the Prop 9.1 corrections of the    *)
(* uncut signed pulse at m = 1, read on all harmonics) and the assembly at  *)
(* a fixed geometry (NS_PF_S2_FIXED1 for states carrying the harmonic 1,    *)
(* NS_PF_S2_FIXED in general by NS_PF_S2_EXTEND).  The assembly follows     *)
(* NS_PF_S1_FIXED (ns_pf_step1.ml), with zero pulse source,                  *)
(* the old residual amplitudes kept, and the improved auxiliary averages.  *)
(* ========================================================================= *)

(* Step 2 at a fixed geometry, for states carrying the harmonic 1.          *)
let NS_PF_S2_FIXED1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) j (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\ 8 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pf_s1_p91 c g us /\ ns_pf_s1_f1 c g us /\ ns_pf_s1_f2 c g us /\
     ns_pf_s2_pg c g us /\ ns_pf_s2_l77 c g us /\
     ns_pf_cycle_good c g us w0 /\ &1 IN Hs /\
     ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5) (ns_Cexp j - ns_kap)
                       (ns_Cexp j - ns_kap) (ns_Cexp j - ns_kap) Hs wpot wpr Psi vth pm
     ==> ?Hs' wpot' wpr' Psi' vth' pm'.
            ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5 - ns_kap) (ns_Hexp j)
                              (ns_Cexp j + &17 / &100) (ns_Hexp j) Hs' wpot' wpr' Psi' vth' pm' /\
            ns_pf_core_gstep c g us (ns_Bexp j + &1 / &2 - ns_kap) (ns_Hexp j) (ns_Hexp j)
                             Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `j:num` NS_PF_S1_BEXP_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ &0 < ns69g_r0 g /\ &0 < us /\ 1 <= ns69g_n0 g /\ 6 <= ns69g_n0 g`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_slot_system] THEN
    DISCH_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_CORE_ENVELOPE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ns_Cexp j = ns_Bexp j + &1 / &2`]) THEN
  (* the explicit primary data *)
  UNDISCH_TAC `ns_pf_cycle_good c g us w0` THEN REWRITE_TAC[ns_pf_cycle_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `Cp:real` (X_CHOOSE_THEN `c1:real`
      (X_CHOOSE_THEN `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))))))) THEN
  (* the old state: regularity, the azimuthal mean class, the stress pair *)
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr Psi vth pm` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_GSTATE_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`ns_pf_cov_w0 c g th`;
                          `ns_Bexp j + &2 / &5`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                          `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_MEANC2_CLASS THEN
    MAP_EVERY EXISTS_TAC [`ns_pf_cov_w0 c g th`;
                          `ns_Bexp j + &2 / &5`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                          `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                          `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                 `ns_pf_cov_w0 c g th`;
                 `ns_Bexp j + &2 / &5`; `(ns_Bexp j + &1 / &2) - ns_kap`;
                 `(ns_Bexp j + &1 / &2) - ns_kap`; `(ns_Bexp j + &1 / &2) - ns_kap`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_S2_SG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgc") (CONJUNCTS_THEN2 (LABEL_TAC "sgy") (LABEL_TAC "sgd"))) THEN
  (* the clauses of the old state *)
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ns_pf_core_gstate] o check (fun th -> can (term_match [] `ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm`) (concl th))) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "axis") (CONJUNCTS_THEN2 (LABEL_TAC "wpot1") (CONJUNCTS_THEN2 (LABEL_TAC "wpr1")
   (CONJUNCTS_THEN2 (LABEL_TAC "cnj") (CONJUNCTS_THEN2 (LABEL_TAC "zero") (CONJUNCTS_THEN2 (LABEL_TAC "vamp")
   (CONJUNCTS_THEN2 (LABEL_TAC "Psi") (CONJUNCTS_THEN2 (LABEL_TAC "vth") (CONJUNCTS_THEN2 (LABEL_TAC "pm")
   (CONJUNCTS_THEN2 (LABEL_TAC "mc1") (CONJUNCTS_THEN2 (LABEL_TAC "mc3")
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `mu:real`)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
                       (CONJUNCTS_THEN2 (LABEL_TAC "fcl") (CONJUNCTS_THEN2 (LABEL_TAC "fcnj") (LABEL_TAC "Rold"))))
   (CONJUNCTS_THEN2 (LABEL_TAC "mr2") (CONJUNCTS_THEN2 (LABEL_TAC "mr3")
   (CONJUNCTS_THEN2 (LABEL_TAC "ym2") (CONJUNCTS_THEN2 (LABEL_TAC "ym3") (CONJUNCTS_THEN2 (LABEL_TAC "def")
   (CONJUNCTS_THEN2 (LABEL_TAC "mom") (LABEL_TAC "pres"))))))))))))))))))))))) THEN
  (* the signed pulse *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                 `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                 `(ns_Bexp j + &1 / &2) - ns_kap`;
                 `ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm`] NS_PF_S2_LSIG_CLASS) THEN
  ASM_REWRITE_TAC[REAL_ARITH `((ns_Bexp j + &1 / &2) - ns_kap) - &1 / &2 = ns_Bexp j - ns_kap`;
                  GSYM NS_PF_S2_SFAC_ETA; ETA_AX] THEN
  DISCH_THEN(LABEL_TAC "lcut") THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                 `ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm`] NS_PF_S2_SFAC_YINDEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_pf_s2_pg c g us` THEN REWRITE_TAC[ns_pf_s2_pg] THEN
  DISCH_THEN(MP_TAC o SPECL [`ns_Bexp j - ns_kap`; `Cp:real`; `c1:real`;
                             `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                             `ns_pf_s2_sfac c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "lcut" (MP_TAC o SPEC `1`) THEN REWRITE_TAC[ARITH] THEN
    SIMP_TAC[ns_wcls_cut];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`
    (X_CHOOSE_THEN `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "psit")))) THEN
  SUBGOAL_THEN
   `!lab i p. lab IN ns_labels c g
              ==> Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * t lab i p =
                  ns_pf_core_lsig c g th (ns_pf_s2_sg c g us Hs wpot wpr Psi vth pm) lab (&1) i p`
  (LABEL_TAC "lsig") THENL
   [REWRITE_TAC[NS_PF_S2_LSIG_FORM] THEN USE_THEN "psit" ACCEPT_TAC; ALL_TAC] THEN
  (* Proposition 9.1 at m = 1 with zero source: the pair *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_S1_P91_USE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ns_Bexp j - ns_kap`; `&1:int`;
                             `\lab:num#(int#int#int)#bool. \i:num. \q:real^(3,2)finite_sum. Cx(&0)`;
                             `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                             `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`]) THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&1:int = &0)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_s1_pair c g us (ns_Bexp j - ns_kap) (&1) (\lab i q. Cx(&0)) t pr f'` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_s1_pair]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j - ns_kap`;
                 `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S2_NP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "npc") (CONJUNCTS_THEN2 (LABEL_TAC "nprc")
    (CONJUNCTS_THEN2 (LABEL_TAC "vnp") (CONJUNCTS_THEN2 (LABEL_TAC "nfc") (CONJUNCTS_THEN2 (LABEL_TAC "nz")
    (CONJUNCTS_THEN2 (LABEL_TAC "npcnj") (CONJUNCTS_THEN2 (LABEL_TAC "nprcnj") (LABEL_TAC "nfcnj")))))))) THEN
  MP_TAC(SPEC `Hs:int->bool` NS_PF_S1_H12_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m:int. ~(m IN Hs) ==> ~(m IN {&1, --(&1)})` (LABEL_TAC "off1") THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  (* the wave clauses of the new state *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j - ns_kap`;
                 `ns_pf_cov_w0 c g th`; `Hs:int->bool`;
                 `ns_pf_s1_H12 Hs`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`; `ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr)`]
                NS_PF_S1_NEW_WAVE_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "npc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "vnp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      USE_THEN "off1" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN DISCH_TAC THEN
      USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN {&1, --(&1)})`) o SPEC `m:int`) THEN SIMP_TAC[]];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "wpot1'") (CONJUNCTS_THEN2 (LABEL_TAC "wpr1'")
      (CONJUNCTS_THEN2 (LABEL_TAC "cnj'") (CONJUNCTS_THEN2 (LABEL_TAC "zero'") (LABEL_TAC "vamp'"))))))))] THEN
  (* velocity amplitudes in the cut classes *)
  SUBGOAL_THEN
   `!m i. m IN Hs /\ 1 <= i /\ i <= 3
          ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
              ns_wcls_cut c g (ns_lenv c g us) (ns_Bexp j - ns_kap)
                (\lab. ns_vamp c g us (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) lab m i)`
  (LABEL_TAC "vcut") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_VAMP_CUT THENL
     [MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`];
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `ns_Bexp j - ns_kap + &1 / &2`]] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the new state is regular *)
  SUBGOAL_THEN
   `ns_st_regular c g us (Hs UNION ns_pf_s1_H12 Hs)
      (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
      (\lab m p. wpr lab m p + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p) Psi vth pm`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_REGULAR_FROM THEN
    MAP_EVERY EXISTS_TAC [`ns_aexp (ns69_h c) - &1 / &2`; `ns_aexp (ns69_h c)`; `&2 * ns_aexp (ns69_h c)`;
                          `&9 / &10`; `&9 / &10`; `&9 / &10`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* F1: mean x new waves *)
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) (&9 / &10 + &1)
      (\n p. lift(--drop(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) Psi) p))) /\
    ns_mcls c (ns69g_n0 g) (&9 / &10)
      (\n p. lift(drop(ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) Psi) p) +
                  drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) Psi p) / (fstcart p)$1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&9 / &10 + &1 = &19 / &10`] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THENL
     [EXISTS_TAC `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)`;
      EXISTS_TAC `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MEANC_ROWS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_3];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j - ns_kap`; `&9 / &10`; `&9 / &10`; `Hs:int->bool`;
                 `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`; `Psi:real^(3,2)finite_sum->real^1`;
                 `vth:real^(3,2)finite_sum->real^1`] NS_PF_S1_F1_APPLY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN USE_THEN "axis" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "fmc") (CONJUNCTS_THEN2 (LABEL_TAC "fmcnj") (LABEL_TAC "Rm")))) THEN
  (* F2: old x new and new x new *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `&1 / &2`; `ns_Bexp j - ns_kap`; `Hs:int->bool`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`] NS_PF_S1_F2_APPLY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1`] THEN USE_THEN "cnj" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_s1_H12] THEN
  DISCH_THEN(X_CHOOSE_THEN `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "foc") (CONJUNCTS_THEN2 (LABEL_TAC "focnj") (LABEL_TAC "Ro")))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j - ns_kap`; `ns_Bexp j - ns_kap`;
                 `Hs:int->bool`; `Hs:int->bool`;
                 `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`;
                 `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`] NS_PF_S1_F2_APPLY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_s1_H12] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "fsc") (CONJUNCTS_THEN2 (LABEL_TAC "fscnj") (LABEL_TAC "Rs")))) THEN
  (* the new residual amplitudes *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j + &2 / &5 - ns_kap`; `ns_Bexp j + &2 / &5`;
                 `ns_Bexp j - ns_kap + &1 / &2 - &3 * ns_kap`; `&1 / &2 + (ns_Bexp j - ns_kap) - ns_kap`;
                 `(ns_Bexp j - ns_kap) + (ns_Bexp j - ns_kap) - ns_kap`;
                 `(ns_Bexp j - ns_kap) + &9 / &10 - &1 / &2`; `Hs:int->bool`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `\m:int. (f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`;
                 `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S2_FN_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    REPEAT STRIP_TAC THEN TRY(USE_THEN "nfc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((k:int) IN {&1, --(&1)})`) o SPEC `k:int`) THEN SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "fNc")] THEN
  MP_TAC(ISPECL [`Hs:int->bool`; `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `\m:int. (f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`;
                 `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S2_FN_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fNcnj") THEN
  (* smoothness of the potentials on the label domains *)
  SUBGOAL_THEN
   `!lab m k. lab IN ns_labels c g /\ 1 <= k /\ k <= 3
              ==> smooth_map_on (ns_Edom c g lab)
                    ((wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k) /\
                  smooth_map_on (ns_Edom c g lab) (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m k)`
  (LABEL_TAC "sme") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_CASES_TAC `(m:int) IN Hs` THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `&1`;
                       `\lab:num#(int#int#int)#bool.
                          (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                       `lab:num#(int#int#int)#bool`] NS_PF_S1_CUT_SMOOTH_EDOM) THEN
        ASM_SIMP_TAC[];
        USE_THEN "zero" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
        SIMP_TAC[SMOOTH_MAP_ON_CONST]];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `ns_Bexp j - ns_kap + &1 / &2`;
                     `\lab:num#(int#int#int)#bool. ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m k`;
                     `lab:num#(int#int#int)#bool`] NS_PF_S1_CUT_SMOOTH_EDOM) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the mean clauses with the new pressure *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs UNION ns_pf_s1_H12 Hs`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`; `ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr)`;
                 `ns_Bexp j - ns_kap`] NS_PF_S1_MEAN_STEP) THEN
  REWRITE_TAC[REAL_ARITH `(ns_Bexp j - ns_kap) + &1 / &2 = (ns_Bexp j + &1 / &2) - ns_kap`;
              REAL_ARITH `((ns_Bexp j + &1 / &2) - ns_kap) - ns_kap = (ns_Bexp j + &1 / &2) - &2 * ns_kap`] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET_UNION] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    TRY(EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[IN_UNION] THEN ASM_MESON_TAC[] THEN NO_TAC) THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    USE_THEN "off1" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN DISCH_TAC THEN
    USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN {&1, --(&1)})`) o SPEC `m:int`) THEN
    USE_THEN "zero" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `pm':real^(3,2)finite_sum->real^1`
   (CONJUNCTS_THEN2 (LABEL_TAC "pax") (CONJUNCTS_THEN2 (LABEL_TAC "pmc") (CONJUNCTS_THEN2 (LABEL_TAC "dpm")
   (CONJUNCTS_THEN2 (LABEL_TAC "reg'") (CONJUNCTS_THEN2 (LABEL_TAC "mr2'") (CONJUNCTS_THEN2 (LABEL_TAC "mr3'")
   (CONJUNCTS_THEN2 (LABEL_TAC "ym2'") (CONJUNCTS_THEN2 (LABEL_TAC "ym3'") (CONJUNCTS_THEN2 (LABEL_TAC "gr'")
   (CONJUNCTS_THEN2 (LABEL_TAC "def'") (LABEL_TAC "pres'")))))))))))) THEN
  (* the remainder clause of the new state *)
  SUBGOAL_THEN `smooth_map_on (ns_creg c g) (pm':real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `&2 * ns_aexp (ns69_h c)`; `&9 / &10`;
                   `pm':real^(3,2)finite_sum->real^1`] NS_PF_CORE_MCLS_CREG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j - ns_kap`; `ns_Bexp j + &2 / &5`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `&1 / &2 + (ns_Bexp j - ns_kap) - ns_kap`;
                 `(ns_Bexp j - ns_kap) + (ns_Bexp j - ns_kap) - ns_kap`;
                 `(ns_Bexp j - ns_kap) + &9 / &10 - &1 / &2`; `pm':real^(3,2)finite_sum->real^1`] NS_PF_S2_R_NEW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
     [USE_THEN "zero" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN SIMP_TAC[];
      USE_THEN "zero" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_pf_s1_flat] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_STATE_RES_SMOOTH THEN ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN EXISTS_TAC `ns_Bexp j + &2 / &5` THEN ASM_SIMP_TAC[];
        USE_THEN "Rold" ACCEPT_TAC];
      MATCH_MP_TAC NS_PF_STATE_RES_SMOOTH THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "axis" (fun a -> USE_THEN "pax" (fun b -> MESON_TAC[a; b]));
        REPEAT STRIP_TAC THEN EXISTS_TAC `ns_Bexp j + &2 / &5 - ns_kap` THEN ASM_SIMP_TAC[]]];
    REWRITE_TAC[ns_pf_s1_flat] THEN STRIP_TAC] THEN
  (* the row identities of the new mean residuals (NS_PF_S1_MRES_CHANGE) *)
  SUBGOAL_THEN
   `!n. ns69g_n0 g <= n
        ==> smooth_map_on (ns_ldom (ns69_h c))
              (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1)) /\
            smooth_map_on (ns_ldom (ns69_h c))
              (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c))
                 (\q. (pm':real^(3,2)finite_sum->real^1) q - pm q))`
  (LABEL_TAC "vsm") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&9 / &10`;
                     `\n. ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1)`;
                     `n:num`] NS_PF_S1_MCLS_SMOOTH) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "pm" (MP_TAC o REWRITE_RULE[ns_Mcls]) THEN SIMP_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `(ns_Bexp j + &1 / &2) - &2 * ns_kap`;
                     `\n. ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c))
                                   (\q. (pm':real^(3,2)finite_sum->real^1) q - pm q)`;
                     `n:num`] NS_PF_S1_MCLS_SMOOTH) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "dpm" (MP_TAC o REWRITE_RULE[ns_Mcls]) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_st_mres c g us (Hs UNION ns_pf_s1_H12 Hs)
                (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
                (\lab m p. wpr lab m p + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p)
                Psi vth pm' n p$2 =
              ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 +
              drop(ns_cop_r (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 2) p) +
              &2 / (fstcart p)$1 * drop(ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 2 p) +
              drop(ns_cop_z (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 3 2) p) /\
              ns_st_mres c g us (Hs UNION ns_pf_s1_H12 Hs)
                (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
                (\lab m p. wpr lab m p + ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p)
                Psi vth pm' n p$3 =
              ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 +
              drop(ns_cop_r (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 3) p) +
              inv((fstcart p)$1) * drop(ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 1 3 p) +
              drop(ns_cop_z (ns69_h c) n
                     (\q. ns_pf_s1_dw c g us Hs wpot (ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)) n 3 3 q +
                          ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q) q) p)`
  (LABEL_TAC "rows") THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs UNION ns_pf_s1_H12 Hs`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t)`; `ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr)`;
                   `pm':real^(3,2)finite_sum->real^1`; `ns_Bexp j - ns_kap`; `n:num`; `p:real^(3,2)finite_sum`]
                  NS_PF_S1_MRES_CHANGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET_UNION] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
      TRY(REWRITE_TAC[IN_UNION] THEN ASM_MESON_TAC[] THEN NO_TAC) THEN
      X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      USE_THEN "off1" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN DISCH_TAC THEN
      USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN {&1, --(&1)})`) o SPEC `m:int`) THEN
      USE_THEN "zero" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the improved auxiliary averages *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `Cp:real`; `c1:real`;
                 `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                 `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `pm':real^(3,2)finite_sum->real^1`] NS_PF_S2_YMEAN) THEN
  REWRITE_TAC[NS_PF_S2_CEXP] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  REWRITE_TAC[ARITH] THEN DISCH_THEN(LABEL_TAC "ym3''") THEN DISCH_THEN(LABEL_TAC "ym2''") THEN
  (* the new state *)
  MAP_EVERY EXISTS_TAC
   [`Hs UNION ns_pf_s1_H12 Hs`;
    `\lab m i p. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p +
                 ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p`;
    `\lab m p. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p +
               ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p`;
    `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
    `pm':real^(3,2)finite_sum->real^1`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THENL
     [USE_THEN "axis" (fun a -> USE_THEN "pax" (fun b -> MESON_TAC[a; b]));
      MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
      EXISTS_TAC `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)` THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC NS_PF_S1_MEANC_SAME THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `\lab m p. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p +
                                       ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p`;
                            `pm:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
      EXISTS_TAC `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)` THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC NS_PF_S1_MEANC_SAME THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `\lab m p. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p +
                                       ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p`;
                            `pm:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `ns_pf_s2_fN Hs f (\m:int. f') fo fs fm` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!e k. ns_rmom e (\p. lift(ns_st_meanc c g us (Hs UNION ns_pf_s1_H12 Hs)
                                  (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us {&1, --(&1)} (\m:int. t) lab m i p)
                                  Psi vth n p$k)) y =
              ns_rmom e (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$k)) y`
      (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC NS_PF_S1_MEANC_SAME THEN
        MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                              `\lab m p. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p +
                                         ns_pf_s1_npr c g {&1, --(&1)} (\m:int. pr) lab m p`;
                              `pm:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] THEN
        ASM_REWRITE_TAC[];
        USE_THEN "mom" (MP_TAC o C MP (CONJ (ASSUME `ns69g_n0 g <= n`) (ASSUME `y IN ns_ztdom (ns69_h c)`)) o
                        SPECL [`n:num`; `y:real^2`]) THEN
        SIMP_TAC[]]];
    MATCH_MP_TAC NS_PF_S1_GSTEP THEN
    MAP_EVERY EXISTS_TAC [`(ns_Bexp j + &1 / &2) - &2 * ns_kap`; `ns_Bexp j - ns_kap`] THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    TRY(REPEAT STRIP_TAC THEN USE_THEN "npc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REPEAT STRIP_TAC THEN USE_THEN "nprc" MATCH_ACCEPT_TAC THEN NO_TAC) THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    USE_THEN "off1" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN DISCH_TAC THEN
    USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN {&1, --(&1)})`) o SPEC `m:int`) THEN SIMP_TAC[]]);;

print_string "NS_PF_S2_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: Step 2 for every state (the harmonics +1, -1 are added by   *)
(* NS_PF_S2_EXTEND) and NS_PF_STEP_2, eventually in the first                *)
(* band (first band >= 8, as in Step 1), over the eventualities of P9.1,    *)
(* F1, F2, the generic pulse core, Lemma 7.7, the integer phases and the    *)
(* lambda0 bounds.                                                           *)
(* ========================================================================= *)

let NS_PF_S2_FIXED = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) j (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\ 8 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pf_s1_p91 c g us /\ ns_pf_s1_f1 c g us /\ ns_pf_s1_f2 c g us /\
     ns_pf_s2_pg c g us /\ ns_pf_s2_l77 c g us /\
     ns_pf_cycle_good c g us w0 /\
     ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5) (ns_Cexp j - ns_kap)
                       (ns_Cexp j - ns_kap) (ns_Cexp j - ns_kap) Hs wpot wpr Psi vth pm
     ==> ?Hs' wpot' wpr' Psi' vth' pm'.
            ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5 - ns_kap) (ns_Hexp j)
                              (ns_Cexp j + &17 / &100) (ns_Hexp j) Hs' wpot' wpr' Psi' vth' pm' /\
            ns_pf_core_gstep c g us (ns_Bexp j + &1 / &2 - ns_kap) (ns_Hexp j) (ns_Hexp j)
                             Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                 `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                 `ns_pf_s2_hs Hs`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_S2_FIXED1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_pf_s2_hs; IN_UNION; IN_INSERT];
      MATCH_MP_TAC NS_PF_S2_EXTEND THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ns_pf_core_choose6 "1" THEN MAP_EVERY EXISTS_TAC (ns_pf_core_st6 "1") THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_pf_core_gstep c g us (ns_Bexp j + &1 / &2 - ns_kap) (ns_Hexp j) (ns_Hexp j)
                 (ns_pf_s2_hs Hs) wpot wpr Psi vth pm Hs1 wpot1 wpr1 Psi1 vth1 pm1` THEN
  REWRITE_TAC[ns_pf_core_gstep; ns_pf_s2_hs] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* The eventual forms of the generic pulse core and of Lemma 7.7.            *)
let NS_PF_S2_PG_EV = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pf_s2_pg c g' us)`,
  NS_PF_S1_EV_TAC NS_PF_S2_PULSE_GEN ns_pf_s2_pg);;

let NS_PF_S2_L77_EV = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pf_s2_l77 c g' us)`,
  NS_PF_S1_EV_TAC NS_LEMMA_7_7 ns_pf_s2_l77);;

(* ------------------------------------------------------------------------- *)
(* Step 2 of the correction cycle, eventually in the first band.             *)
(* ------------------------------------------------------------------------- *)

let NS_PF_STEP_2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
    ==> ns_eventually_g g (\g'. ns_pf_core_step2 c g' us)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns69_setup c g' us /\ ns_geo_mean c g' /\ 8 <= ns69g_n0 g')`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_eventually_g] THEN EXISTS_TAC `MAX 8 (ns69g_n0 g)` THEN
    REWRITE_TAC[NS_PF_CYCLE_MAX_LE; NS_PF_CYCLE_GEO_MEAN_WITH_N0; NS_PF_LABELS_WITH_N0] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SETUP_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_S1_P91_EV) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_S1_F1_EV) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_S1_F2_EV) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_S2_PG_EV) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_S2_L77_EV) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_CORE_KP_EVENTUALLY) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_CORE_LLAM0_EVENTUALLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_CYCLE_EVENTUALLY_MONO THEN
  EXISTS_TAC `\g'. ns_pf_s1_p91 c g' us /\ ns_pf_s1_f1 c g' us /\ ns_pf_s1_f2 c g' us /\
                   ns_pf_s2_pg c g' us /\ ns_pf_s2_l77 c g' us /\
                   (!lab. lab IN ns_labels c g'
                          ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g' us lab) /\
                              ~(ns_lp c g' us lab = &0)) /\
                   (!lab. lab IN ns_labels c g' ==> &0 < ns_llam0 c g' lab) /\
                   (ns69_setup c g' us /\ ns_geo_mean c g' /\ 8 <= ns69g_n0 g')` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g':ns69geo` THEN BETA_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_core_step2] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S2_FIXED THEN ASM_REWRITE_TAC[];
    NS_PF_S1_AND_TAC THEN NS_PF_S1_AND_TAC THEN NS_PF_S1_AND_TAC THEN NS_PF_S1_AND_TAC THEN
    NS_PF_S1_AND_TAC THEN NS_PF_S1_AND_TAC THEN NS_PF_S1_AND_TAC THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_S2_F3_LOADED\n";;

