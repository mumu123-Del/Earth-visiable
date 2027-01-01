(* ========================================================================= *)
(* Unit ns_pf_stagebounds: Lemma 9.8 of the paper (stage bounds of the      *)
(* Section 9 cycle) as NS_LEMMA_9_8; Lemma 9.7 is in                        *)
(* ns_pf_stagebounds_l97.ml.  Clause (i): increments (g1-g5); (ii): the     *)
(* velocity on X-windows (g7-g9); (iii): compact sets (g6); (iv): the       *)
(* residual (g10-g19: E_B flat, the graph bridge, the angular mean through  *)
(* its chart mean rows, Prop 8.1 and Prop 8.3 for the radial row, the cut   *)
(* wave field).  Of the unit ns_pf_phase only NS_PF_PHASE_LEMMA_7_1_STRONG  *)
(* is used, in NS_PF_SB_LENV_BOUND.                                         *)
(* ========================================================================= *)

needs "src/ns_pf_stagebounds_wave.ml";;
needs "src/ns_pf_phase.ml";;
needs "src/ns_pf_rot_equiv.ml";;
needs "src/ns_pf_state_res.ml";;
needs "src/ns_pf_radial_l82.ml";;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* Fragment g1: a uniform bound of the pulse envelopes over all labels:     *)
(* lenv <= 1 where the growth rate lambda0 is positive (the eventual bound  *)
(* of Lemma 7.1, transferred from the raised geometry), and a crude bound  *)
(* exp(Ls max|rate|) for the finitely many remaining labels.                 *)
(* ========================================================================= *)

let NS_PF_SB_WITHN0_LLAM0 = prove
 (`!(c:ns69ctx) (g:ns69geo) n1. ns_llam0 c (ns69g_with_n0 g n1) = ns_llam0 c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_llam0; ns_lF0; ns_lN; NS_PF_LABELS_WITH_N0]);;

let NS_PF_SB_LRATE_CONT_ANY = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab s. ns_lrate c g us lab real_continuous_on s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `ns_lrate c g us lab =
    (\v. ns_llam0 c g lab * inv(sqrt(&1 + (ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)) pow 2)) -
         (ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
          ns_lBs c g us lab pow 2) *
         (&1 + (ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)) pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_lrate; ns_lslope; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\v. ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)) real_continuous_on s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\v. &1 + (ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)) pow 2)
                real_continuous_on s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\v. sqrt(&1 + (ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)) pow 2)) =
      sqrt o (\v. &1 + (ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)) pow 2)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_SQRT];
    X_GEN_TAC `v:real` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC SQRT_POS_LT THEN
    MP_TAC(SPEC `ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC]);;

let NS_PF_SB_LENV_CRUDE = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab.
     &0 <= ns_Ls c g lab
     ==> ?B. !v. &0 <= v /\ v <= ns_Ls c g lab ==> ns_lenv c g us lab v <= B`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `L = ns_Ls c g lab` THEN
  MP_TAC(ISPECL [`\v. abs(ns_lrate c g us lab v)`; `real_interval[&0,L]`] REAL_CONTINUOUS_ATTAINS_SUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_COMPACT_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ABS THEN REWRITE_TAC[ETA_AX; NS_PF_SB_LRATE_CONT_ANY];
    ALL_TAC] THEN
  BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN `v0:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `B = abs(ns_lrate c g us lab v0)` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL [EXPAND_TAC "B" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. &0 <= a /\ a <= b /\ b <= L
          ==> abs(real_integral (real_interval[a,b]) (ns_lrate c g us lab)) <= B * L`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `B * (b - a)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_BOUND THEN EXISTS_TAC `ns_lrate c g us lab` THEN
      ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC[NS_PF_SB_LRATE_CONT_ANY];
        X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (is_forall o concl)) THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        EXPAND_TAC "B" THEN SIMP_TAC[]];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `exp(B * L)` THEN X_GEN_TAC `v:real` THEN STRIP_TAC THEN
  REWRITE_TAC[ns_lenv] THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`L / &2`; `v:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:real`; `L / &2`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

print_string "NS_PF_SB_G1A_LOADED\n";;

let NS_PF_SB_LS_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns69_fixed c /\ ns_slot_system c g /\ 4 <= ns_lband lab ==> &0 < ns_Ls c g lab`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_CBAND_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]]);;

let NS_PF_SB_LENV_BOUND = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ?P0. &1 <= P0 /\
              !lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
                      ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= P0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_LEMMA_7_1_STRONG) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `c1:real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + ns69g_n0 (g:ns69geo)`)) THEN
  REWRITE_TAC[LE_ADD] THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
    (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
      (X_CHOOSE_THEN `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`
        (LABEL_TAC "st" o CONJUNCT1)))) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c g ==> 4 <= ns_lband lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ns69g_n0 g <= ns_lband lab` THEN UNDISCH_TAC `4 <= ns69g_n0 g` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\lab B. !v. &0 <= v /\ v <= ns_Ls c g lab ==> ns_lenv c g us lab v <= B`;
    `{lab | lab IN ns_labels c g /\ ns_bQ (N + ns69g_n0 g) < ns_bQ (ns_lband lab)}`]
   NS_PF_SB_PH_FINITE_UNIFORM) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[NS_PF_LABELS_BQ_POS];
      REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `C:real` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_SB_LENV_CRUDE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      MATCH_MP_TAC NS_PF_SB_LS_POS THEN ASM_SIMP_TAC[]];
    BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN `B2:real` (LABEL_TAC "lo"))] THEN
  EXISTS_TAC `&1 + abs B2` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `v:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_LS_POS THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `N + ns69g_n0 g <= ns_lband lab` THENL
   [USE_THEN "st" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
    ANTS_TAC THENL [MATCH_MP_TAC NS_PF_SB_LABELS_WITHN0_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NS_PF_SB_WITHN0_LLAM0] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `v:real`]
           NS_PF_SB_LENV_LE1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    USE_THEN "lo" (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_BQ_STRICT THEN
      UNDISCH_TAC `~(N + ns69g_n0 g <= ns_lband lab)` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `v:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT];
      ASM_REAL_ARITH_TAC]]);;

print_string "NS_PF_SB_G1_LOADED\n";;

(* ========================================================================= *)
(* Fragment g2: linearity.  The physical wave fields are linear in the      *)
(* amplitude family (the harmonic set may grow, the old amplitudes vanish   *)
(* outside it), so the stage increments of the physical potential, direct  *)
(* field and pressure are a wave field of the amplitude increments plus a  *)
(* restricted mean increment.                                                *)
(* ========================================================================= *)

let NS_PF_SB_CSTATE_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> !m. ~(m IN Hs) ==> !lab i p. wpot lab m i p = Cx(&0) /\ wpr lab m p = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let NS_PF_SB_WAVE_TERM_SUB = prove
 (`!Phi (a:num->complex) b (x:real^3).
     ns_wave_term Phi (\i. a i - b i) x = ns_wave_term Phi a x - ns_wave_term Phi b x`,
  REWRITE_TAC[NS_PF_SB_WAVE_TERM_EQ; COMPLEX_SUB_RDISTRIB; RE_SUB; LIFT_DROP] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_SB_LABS_AT_FINITE = prove
 (`!(c:ns69ctx) (g:ns69geo) (w:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ drop(sndcart w) < &1
     ==> FINITE (ns_labs_at c g w y)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) w` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{lab | lab IN ns_labels c g /\ ns_qq (ns69_h c) w / &8 < ns_bQ (ns_lband lab)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_SB_WAVE_FIELD_SUB = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs' a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f' (w:real^(3,1)finite_sum).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ drop(sndcart w) < &1 /\
     FINITE Hs' /\ Hs SUBSET Hs' /\ (!lab m i p. ~(m IN Hs) ==> f lab m i p = Cx(&0))
     ==> ns_phys (ns69_h c) (ns_wave_field c g us Hs' a f') w -
         ns_phys (ns69_h c) (ns_wave_field c g us Hs a f) w =
         ns_phys (ns69_h c) (ns_wave_field c g us Hs' a (\lab m i p. f' lab m i p - f lab m i p)) w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_phys; ns_wave_field] THEN
  ABBREV_TAC `y = ns_yph (ns69_h c) (ns_mer (w:real^(3,1)finite_sum))` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `w:real^(3,1)finite_sum`; `y:real^2`] NS_PF_SB_LABS_AT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m w y)
                   (\i. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                          lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) w y)) (fstcart w)) =
    vsum Hs' (\m. ns_wave_term (ns_kmphase c g us lab m w y)
                    (\i. f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) w y)) (fstcart w))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:int` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN ASM_SIMP_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM NS_PF_SB_WAVE_TERM_SUB]);;

let NS_PF_SB_WAVE_PR_SUB = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) f' (w:real^(3,1)finite_sum).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ drop(sndcart w) < &1 /\
     FINITE Hs' /\ Hs SUBSET Hs' /\ (!lab m p. ~(m IN Hs) ==> f lab m p = Cx(&0))
     ==> ns_phys (ns69_h c) (ns_wave_pr c g us Hs' f') w -
         ns_phys (ns69_h c) (ns_wave_pr c g us Hs f) w =
         ns_phys (ns69_h c) (ns_wave_pr c g us Hs' (\lab m p. f' lab m p - f lab m p)) w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_phys; ns_wave_pr; GSYM LIFT_SUB; LIFT_EQ] THEN
  ABBREV_TAC `y = ns_yph (ns69_h c) (ns_mer (w:real^(3,1)finite_sum))` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `w:real^(3,1)finite_sum`; `y:real^2`] NS_PF_SB_LABS_AT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_SUB] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_SUB_LDISTRIB] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `sum Hs (\m. Re((f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
                     lab m (ns_lpt2 (ns69_h c) (ns_lband lab) w y) *
                   cexp(ii * Cx(ns_kmphase c g us lab m w y)))) =
    sum Hs' (\m. Re(f lab m (ns_lpt2 (ns69_h c) (ns_lband lab) w y) *
                   cexp(ii * Cx(ns_kmphase c g us lab m w y))))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:int` THEN STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO; RE_CX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_SUB] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_SUB_RDISTRIB; RE_SUB]);;

print_string "NS_PF_SB_G2A_LOADED\n";;

let NS_PF_SB_RESTRICT_SUB = prove
 (`!h (G:real^(3,2)finite_sum->real^N) G' (z:real^(3,1)finite_sum).
     ns_restrict h (\p. G' p - G p) z = ns_restrict h G' z - ns_restrict h G z`,
  REWRITE_TAC[ns_restrict]);;

let NS_PF_SB_PPOT_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'
    (z:real^(3,1)finite_sum).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\
     ns_cstate c g us w0 (SUC j) Hs' wpot' wpr' Psi' vth' pm' /\
     Hs SUBSET Hs' /\ drop(sndcart z) < &1
     ==> ns_st_ppot c g us Hs' wpot' Psi' z - ns_st_ppot c g us Hs wpot Psi z =
         ns_phys (ns69_h c) (ns_wave_field c g us Hs' (ns_aexp (ns69_h c) - &1 / &2)
                               (\lab m i p. wpot' lab m i p - wpot lab m i p)) z +
         drop(ns_restrict (ns69_h c) (\p. Psi' p - Psi p) z) % ns_eth (fstcart z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_PPOT_EQ] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs':int->bool`;
                `ns_aexp (ns69_h c) - &1 / &2`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `z:real^(3,1)finite_sum`] NS_PF_SB_WAVE_FIELD_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[NS_PF_SB_CSTATE_FACTS];
      ASM_MESON_TAC[NS_PF_SB_CSTATE_ZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_RESTRICT_SUB; DROP_SUB; VECTOR_SUB_RDISTRIB] THEN VECTOR_ARITH_TAC);;

let NS_PF_SB_DIR_DIFF = prove
 (`!(c:ns69ctx) vth vth' (z:real^(3,1)finite_sum).
     ns_st_dir c vth' z - ns_st_dir c vth z =
     drop(ns_restrict (ns69_h c) (\p. vth' p - vth p) z) % ns_eth (fstcart z)`,
  REWRITE_TAC[NS_PF_SB_DIR_EQ; NS_PF_SB_RESTRICT_SUB; DROP_SUB; VECTOR_SUB_RDISTRIB] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_SB_PPR_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'
    (z:real^(3,1)finite_sum).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\
     ns_cstate c g us w0 (SUC j) Hs' wpot' wpr' Psi' vth' pm' /\
     Hs SUBSET Hs' /\ drop(sndcart z) < &1
     ==> ns_st_ppr c g us Hs' wpr' pm' z - ns_st_ppr c g us Hs wpr pm z =
         ns_phys (ns69_h c) (ns_wave_pr c g us Hs' (\lab m p. wpr' lab m p - wpr lab m p)) z +
         ns_restrict (ns69_h c) (\p. pm' p - pm p) z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_PPR_EQ] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs':int->bool`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `z:real^(3,1)finite_sum`] NS_PF_SB_WAVE_PR_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[NS_PF_SB_CSTATE_FACTS];
      ASM_MESON_TAC[NS_PF_SB_CSTATE_ZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_RESTRICT_SUB] THEN VECTOR_ARITH_TAC);;

print_string "NS_PF_SB_G2_LOADED\n";;

(* ========================================================================= *)
(* Fragment g3: sums over the labels whose physical support contains the    *)
(* meridional point (at most a fixed number, all with Q ~ q, S <= 16 log^2)*)
(* and a uniform pair of constants over finitely many indices.              *)
(* ========================================================================= *)

let NS_PF_SB_KPHYS_Q = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_geo_base c g /\ drop(sndcart z) < &1 /\ ns_mer z IN ns_Kphys c g lab
     ==> ns_bQ (ns_lband lab) / &2 <= ns_qq (ns69_h c) z /\
         ns_qq (ns69_h c) z <= &2 * ns_bQ (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NS_PF_LABELS_KPHYS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `ns_chart (ns69_h c) (ns_lband lab) (ns_mer z)`] NS_PF_SB_KSTAR_QS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_SB_CHART_MER; VECTOR_3] THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_qs (ns69_h c) (ns_chart (ns69_h c) (ns_lband lab) (ns_mer z)) =
                ns_qq (ns69_h c) z / ns_bQ (ns_lband lab)` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QS_CHART THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`&1 / &2`; `ns_qq (ns69_h c) z`; `ns_bQ (ns_lband lab)`] REAL_LE_RDIV_EQ) THEN
  MP_TAC(SPECL [`ns_qq (ns69_h c) z`; `&2`; `ns_bQ (ns_lband lab)`] REAL_LE_LDIV_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_BS_QLOG4 = prove
 (`!n q. 4 <= n /\ &0 < q /\ q < &4 * ns_bQ n ==> ns_bS n <= &16 * (&1 + abs(log q)) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 pow n = &2 pow (n - 2) * &4` ASSUME_TAC THENL
   [SUBGOAL_THEN `n = (n - 2) + 2` (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [UNDISCH_TAC `4 <= n` THEN ARITH_TAC; REWRITE_TAC[REAL_POW_ADD; REAL_POW_2] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bQ (n - 2) = &4 * ns_bQ n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bQ] THEN ASM_REWRITE_TAC[REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n - 2`; `q:real`] NS_PF_SB_BS_QLOG) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &4 * y ==> y <= &4 * z ==> x <= &16 * z`) THEN
  REWRITE_TAC[ns_bS] THEN
  SUBGOAL_THEN `&(n - 2) = &n - &2` SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN UNDISCH_TAC `4 <= n` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 <= &n` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&4 * (&n - &2) pow 2 = (&2 * (&n - &2)) pow 2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_SZ_SUM = prove
 (`!(c:ns69ctx) (g:ns69geo) be b C.
     ns69_fixed c /\ ns_geo_base c g /\ &0 <= C
     ==> ?C'. &0 <= C' /\
              !z. z IN ns69_dom c g
                  ==> sum {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab}
                          (\lab. C * ns_beps (ns69_h c) (ns_lband lab) rpow be *
                                 ns_bS (ns_lband lab) pow b)
                      <= C' * ns_qlog (ns69_h c) z pow (2 * b) *
                         ns_qq (ns69_h c) z rpow (ns69_h c * be)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_LABELS_POINT_COUNT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `Cc:real`) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  EXISTS_TAC `abs Cc * C * &4 rpow (abs(ns69_h c * be)) * &16 pow b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[RPOW_POS_LE; REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `ns_mer (z:real^(3,1)finite_sum)`) THEN
  ABBREV_TAC `T0 = C * &4 rpow (abs(ns69_h c * be)) * &16 pow b *
                   ns_qlog (ns69_h c) z pow (2 * b) * ns_qq (ns69_h c) z rpow (ns69_h c * be)` THEN
  SUBGOAL_THEN `&0 <= T0` ASSUME_TAC THENL
   [EXPAND_TAC "T0" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_POW_LE; REAL_POS; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[ns_qlog] THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab}) * T0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`]
           NS_PF_SB_KPHYS_Q) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
    SUBGOAL_THEN `4 <= ns_lband lab` ASSUME_TAC THENL
     [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
      REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `ns69g_n0 g <= ns_lband lab` THEN UNDISCH_TAC `4 <= ns69g_n0 g` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_beps (ns69_h c) (ns_lband lab) rpow be <=
      &4 rpow (abs(ns69_h c * be)) * ns_qq (ns69_h c) z rpow (ns69_h c * be)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ns_beps] THEN ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC NS_PF_SB_BQ_VS_Q4 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_bS (ns_lband lab) pow b <= &16 pow b * ns_qlog (ns69_h c) z pow (2 * b)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      CONJ_TAC THENL [REWRITE_TAC[ns_bS; REAL_LE_POW_2]; ALL_TAC] THEN
      REWRITE_TAC[ns_qlog] THEN MATCH_MP_TAC NS_PF_SB_BS_QLOG4 THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "T0" THEN
    SUBGOAL_THEN
     `C * (&4 rpow abs(ns69_h c * be) * ns_qq (ns69_h c) z rpow (ns69_h c * be)) *
      (&16 pow b * ns_qlog (ns69_h c) z pow (2 * b)) =
      C * &4 rpow abs(ns69_h c * be) * &16 pow b * ns_qlog (ns69_h c) z pow (2 * b) *
      ns_qq (ns69_h c) z rpow (ns69_h c * be)` (SUBST1_TAC o SYM) THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; NS_PF_LABELS_BQ_POS; ns_beps; ns_bS; REAL_POW_LE;
             REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs Cc * C * &4 rpow (abs(ns69_h c * be)) * &16 pow b) *
                ns_qlog (ns69_h c) z pow (2 * b) * ns_qq (ns69_h c) z rpow (ns69_h c * be) =
                abs Cc * T0` SUBST1_TAC THENL
   [EXPAND_TAC "T0" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Cc:real` THEN ASM_REWRITE_TAC[REAL_ABS_LE]);;

let NS_PF_SB_FINITE_UNIFORM2 = prove
 (`!(P:A->real->num->bool) s.
     FINITE s /\ (!a C C' b b'. P a C b /\ C <= C' /\ b <= b' ==> P a C' b') /\
     (!a. a IN s ==> ?C b. P a C b)
     ==> ?C b. !a. a IN s ==> P a C b`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Cf:A->real`) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `bf:A->num`) THEN
  MP_TAC(SPEC `IMAGE (bf:A->num) s` num_FINITE) THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_THEN(X_CHOOSE_TAC `B:num`) THEN
  MP_TAC(ISPECL [`\a C. (P:A->real->num->bool) a C B`; `s:A->bool`] NS_PF_SB_PH_FINITE_UNIFORM) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `B:num`] THEN ASM_REWRITE_TAC[LE_REFL];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `(Cf:A->real) a` THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`(Cf:A->real) a`; `(bf:A->num) a`] THEN ASM_SIMP_TAC[REAL_LE_REFL]];
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN MAP_EVERY EXISTS_TAC [`C:real`; `B:num`] THEN
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_SB_G3_LOADED\n";;

(* ========================================================================= *)
(* Fragment g4: physical jets of the wave field (and wave pressure) of an  *)
(* amplitude family in the cut classes of the pulse envelope: the label-   *)
(* sum bound of NS_PF_SB_WAVE_PHYS turned into C log^b q^(h alpha - a - 10M)*)
(* (uniform constants over the finitely many harmonics and components).     *)
(* ========================================================================= *)

let NS_PF_SB_BS_GE1 = prove
 (`!n. 1 <= n ==> &1 <= ns_bS n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE]);;

(* Uniform cut-class jets over the harmonics and components.                 *)
let NS_PF_SB_WCUT_UNIFORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) M.
     ns69_setup c g us /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab m i))
     ==> ?C b. &0 <= C /\
               !lab m i. lab IN ns_labels c g /\ m IN Hs /\ 1 <= i /\ i <= 3
                         ==> ns_jet_bound M (ns_ldom (ns69_h c)) (f lab m i)
                               (C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                                ns_bS (ns_lband lab) pow b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `P0:real` STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_LENV_BOUND) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(mi:int#num) C b. &0 <= C /\
       !lab. lab IN ns_labels c g
             ==> ns_jet_bound M (ns_ldom (ns69_h c))
                   ((f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (FST mi) (SND mi))
                   (C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha * ns_bS (ns_lband lab) pow b)`;
    `(Hs:int->bool) CROSS (1..3)`] NS_PF_SB_FINITE_UNIFORM2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN BETA_TAC THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
       [`m:int`; `i:num`; `C:real`; `C':real`; `b:num`; `b':num`] THEN
      REWRITE_TAC[FST; SND] THEN
      STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_JET_BOUND_LE THEN
      EXISTS_TAC `C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha * ns_bS (ns_lband lab) pow b` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) (ns_lband lab) rpow alpha /\
                    &1 <= ns_bS (ns_lband lab)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[ns_beps] THEN
          SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; NS_PF_LABELS_BQ_POS];
          MATCH_MP_TAC NS_PF_SB_BS_GE1 THEN
          UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
          REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN STRIP_TAC THEN
          UNDISCH_TAC `ns69g_n0 g <= ns_lband lab` THEN UNDISCH_TAC `1 <= ns69g_n0 g` THEN ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO THEN
        ASM_REWRITE_TAC[]];
      GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REWRITE_TAC[IN_CROSS; IN_NUMSEG; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                     `P0:real`] NS_PF_SB_WCUT_JETS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> &0 < x`] THEN ASM_MESON_TAC[];
        DISCH_THEN(MP_TAC o SPEC `M:num`) THEN REWRITE_TAC[]]];
    ALL_TAC] THEN
  BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "u"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C`; `b:num`] THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT STRIP_TAC THEN
  USE_THEN "u" (MP_TAC o SPEC `(m:int,i:num)`) THEN
  REWRITE_TAC[IN_CROSS; IN_NUMSEG; FST; SND] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha * ns_bS (ns_lband lab) pow b` THEN
  ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SB_G4A_LOADED\n";;

let NS_PF_SB_WCUT_UNIFORM_PR = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha
    (f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) M.
     ns69_setup c g us /\ FINITE Hs /\
     (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab m))
     ==> ?C b. &0 <= C /\
               !lab m. lab IN ns_labels c g /\ m IN Hs
                       ==> ns_jet_bound M (ns_ldom (ns69_h c)) (f lab m)
                             (C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                              ns_bS (ns_lband lab) pow b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `alpha:real`;
                 `\lab m (i:num). (f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                 `M:num`] NS_PF_SB_WCUT_UNIFORM) THEN
  BETA_TAC THEN ASM_SIMP_TAC[ETA_AX] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`; `1`]) THEN
  ASM_REWRITE_TAC[ARITH]);;

let NS_PF_SB_WCUT_WAVE_PHYS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a alpha
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) M.
     ns69_setup c g us /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab m i))
     ==> ?C b. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= M /\ z IN ns69_dom c g
                     ==> norm(iterated_partial l (ns_phys (ns69_h c) (ns_wave_field c g us Hs a f)) z) <=
                         C * ns_qlog (ns69_h c) z pow b *
                         ns_qq (ns69_h c) z rpow (ns69_h c * alpha - a - &10 * &M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `alpha:real`;
                `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `M:num`]
         NS_PF_SB_WCUT_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Cu:real` (X_CHOOSE_THEN `bu:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `a:real`;
                `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `\lab. Cu * ns_beps (ns69_h c) (ns_lband lab) rpow alpha * ns_bS (ns_lband lab) pow bu`;
                `M:num`] NS_PF_SB_WAVE_PHYS) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                     `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                     `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
      ASM_SIMP_TAC[];
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      SIMP_TAC[RPOW_POS_LE; ns_beps; RPOW_POS_LE; REAL_LT_IMP_LE; NS_PF_LABELS_BQ_POS; REAL_POW_LE;
               ns_bS; REAL_LE_POW_2]];
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` (LABEL_TAC "wp")))] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `alpha:real`; `bu:num`; `Cu:real`] NS_PF_SB_SZ_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sz"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C1 * C2`; `b1 + 2 * bu`] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z /\ &1 <= ns_qlog (ns69_h c) z` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_SB_DOM];
      REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "wp" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "sz" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC `X = ns_qlog (ns69_h c) z pow b1 * ns_qq (ns69_h c) z rpow (--a - &10 * &M)` THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Sg = sum {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab}
                     (\lab. Cu * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                            ns_bS (ns_lband lab) pow bu)` THEN
  SUBGOAL_THEN `&0 <= Sg` ASSUME_TAC THENL
   [EXPAND_TAC "Sg" THEN MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[RPOW_POS_LE; ns_beps; REAL_LT_IMP_LE; NS_PF_LABELS_BQ_POS; REAL_POW_LE; ns_bS;
             REAL_LE_POW_2];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C1 * X * Sg` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * X * Sg` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `C1:real` (concl th) &&
                                               free_in `Sg:real` (concl th))) THEN
      EXPAND_TAC "X" THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs C1 * X * (C2 * ns_qlog (ns69_h c) z pow (2 * bu) * ns_qq (ns69_h c) z rpow (ns69_h c * alpha))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "X" THEN
  SUBGOAL_THEN `ns_qq (ns69_h c) z rpow (ns69_h c * alpha - a - &10 * &M) =
                ns_qq (ns69_h c) z rpow (--a - &10 * &M) * ns_qq (ns69_h c) z rpow (ns69_h c * alpha)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC);;

let NS_PF_SB_WCUT_WAVE_PR_PHYS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha
    (f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) M.
     ns69_setup c g us /\ FINITE Hs /\
     (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab m))
     ==> ?C b. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= M /\ z IN ns69_dom c g
                     ==> norm(iterated_partial l (ns_phys (ns69_h c) (ns_wave_pr c g us Hs f)) z) <=
                         C * ns_qlog (ns69_h c) z pow b *
                         ns_qq (ns69_h c) z rpow (ns69_h c * alpha - &2 * ns_aexp (ns69_h c) - &10 * &M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `alpha:real`;
                `f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `M:num`]
         NS_PF_SB_WCUT_UNIFORM_PR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Cu:real` (X_CHOOSE_THEN `bu:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `\lab. Cu * ns_beps (ns69_h c) (ns_lband lab) rpow alpha * ns_bS (ns_lband lab) pow bu`;
                `M:num`] NS_PF_SB_WAVE_PR_PHYS) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. (f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                     `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. (f:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                     `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
      ASM_SIMP_TAC[];
      GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      SIMP_TAC[RPOW_POS_LE; ns_beps; RPOW_POS_LE; REAL_LT_IMP_LE; NS_PF_LABELS_BQ_POS; REAL_POW_LE;
               ns_bS; REAL_LE_POW_2]];
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` (LABEL_TAC "wp")))] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `alpha:real`; `bu:num`; `Cu:real`] NS_PF_SB_SZ_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sz"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C1 * C2`; `b1 + 2 * bu`] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z /\ &1 <= ns_qlog (ns69_h c) z` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_SB_DOM];
      REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "wp" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "sz" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC `X = ns_qlog (ns69_h c) z pow b1 * ns_qq (ns69_h c) z rpow (--(&2 * ns_aexp (ns69_h c)) - &10 * &M)` THEN
  SUBGOAL_THEN `&0 <= X` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Sg = sum {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab}
                     (\lab. Cu * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                            ns_bS (ns_lband lab) pow bu)` THEN
  SUBGOAL_THEN `&0 <= Sg` ASSUME_TAC THENL
   [EXPAND_TAC "Sg" THEN MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[RPOW_POS_LE; ns_beps; REAL_LT_IMP_LE; NS_PF_LABELS_BQ_POS; REAL_POW_LE; ns_bS;
             REAL_LE_POW_2];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C1 * X * Sg` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * X * Sg` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `C1:real` (concl th) &&
                                               free_in `Sg:real` (concl th))) THEN
      EXPAND_TAC "X" THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs C1 * X * (C2 * ns_qlog (ns69_h c) z pow (2 * bu) * ns_qq (ns69_h c) z rpow (ns69_h c * alpha))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "X" THEN
  SUBGOAL_THEN `ns_qq (ns69_h c) z rpow (ns69_h c * alpha - &2 * ns_aexp (ns69_h c) - &10 * &M) =
                ns_qq (ns69_h c) z rpow (--(&2 * ns_aexp (ns69_h c)) - &10 * &M) * ns_qq (ns69_h c) z rpow (ns69_h c * alpha)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_G4_LOADED\n";;

(* ========================================================================= *)
(* Fragment g5: clause (i) of Lemma 9.8 for one stage: the increments of    *)
(* the physical potential, direct field and pressure have jets              *)
(* C log^b q^(g_(j+1) - ell_m), g_j = h j / 10.                             *)
(* ========================================================================= *)

let NS_PF_SB_DOM_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_dom c g = ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)`,
  REWRITE_TAC[ns69_dom; ns69_qbig]);;

let NS_PF_SB_SPLIT2 = prove
 (`!l s (Fn:real^M->real^N) F1 F2 x.
     open s /\ smooth_map_on s F1 /\ smooth_map_on s F2 /\
     (!y. y IN s ==> Fn y = F1 y + F2 y) /\ x IN s
     ==> norm(iterated_partial l Fn x) <=
         norm(iterated_partial l F1 x) + norm(iterated_partial l F2 x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `iterated_partial l (Fn:real^M->real^N) x = iterated_partial l (\y. F1 y + F2 y) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `F1:real^M->real^N`; `F2:real^M->real^N`]
         NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_SIMP_TAC[NORM_TRIANGLE]);;

let NS_PF_SB_QB_WEAKEN = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) C b b' e e'.
     ns69_fixed c /\ z IN ns69_dom c g /\ &0 <= C /\ b <= b' /\ e' <= e
     ==> C * ns_qlog (ns69_h c) z pow b * ns_qq (ns69_h c) z rpow e <=
         C * ns_qlog (ns69_h c) z pow b' * ns_qq (ns69_h c) z rpow e'`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\
                ns_qq (ns69_h c) z < ns_bQ (ns69g_n0 g) / &2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z <= &1 /\
                &1 <= ns_qlog (ns69_h c) z` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `ns69g_n0 g` NS_PF_SB_BQ_LE1) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[]]);;

let NS_PF_SB_INC_EXP = prove
 (`!h j M. &0 < h
     ==> ns_pgain h (SUC j) - ns_ell h M <= h * ns_Hexp j - &2 * ns_aexp h - &10 * &M`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pgain; ns_ell; ns_Hexp; ns_Cexp; ns_sig; ns_kap; ns_aexp; GSYM REAL_OF_NUM_SUC;
              GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN `&0 <= &M /\ &0 <= &M pow 2 /\ &0 <= &M pow 3 /\ &0 <= &M pow 4` MP_TAC THENL
   [REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
    REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_G5A_LOADED\n";;

let NS_PF_SB_QB_FINAL = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) x C b e B E.
     ns69_fixed c /\ z IN ns69_dom c g /\
     x <= C * ns_qlog (ns69_h c) z pow b * ns_qq (ns69_h c) z rpow e /\ b <= B /\ E <= e
     ==> x <= abs C * ns_qlog (ns69_h c) z pow B * ns_qq (ns69_h c) z rpow E`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z /\ &1 <= ns_qlog (ns69_h c) z` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_SB_DOM];
      REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * ns_qlog (ns69_h c) z pow b * ns_qq (ns69_h c) z rpow e` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C * ns_qlog (ns69_h c) z pow b * ns_qq (ns69_h c) z rpow e` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC]];
    MATCH_MP_TAC NS_PF_SB_QB_WEAKEN THEN EXISTS_TAC `g:ns69geo` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* Clause (i) of Lemma 9.8 for one stage.                                    *)
let NS_PF_SB_L98_INC = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm' l.
     ns69_cyclable c g us w0 /\
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\
     ns_cstate c g us w0 (SUC j) Hs' wpot' wpr' Psi' vth' pm' /\
     ns_cstep c g us j Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm' /\
     ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?C b. !z. z IN ns69_dom c g
           ==> norm(iterated_partial l
                      (\z. ns_st_ppot c g us Hs' wpot' Psi' z - ns_st_ppot c g us Hs wpot Psi z) z) +
               norm(iterated_partial l (\z. ns_st_dir c vth' z - ns_st_dir c vth z) z) +
               norm(iterated_partial l
                      (\z. ns_st_ppr c g us Hs' wpr' pm' z - ns_st_ppr c g us Hs wpr pm z) z)
               <= C * ns_qlog (ns69_h c) z pow b *
                  ns_qq (ns69_h c) z rpow
                    (ns_pgain (ns69_h c) (SUC j) - ns_ell (ns69_h c) (LENGTH l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS) THEN
  SUBGOAL_THEN `ns69_setup c g us` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_cyclable c g us w0` THEN SIMP_TAC[ns69_cyclable]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS o
              check (fun th -> not (free_in `SUC j` (concl th)) &&
                               can (term_match [] `ns_cstate c g us w0 j Hs wpot wpr Psi vth pm`)
                                   (concl th))) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS o
              check (fun th -> free_in `SUC j` (concl th) &&
                               can (term_match [] `ns_cstate c g us w0 j Hs wpot wpr Psi vth pm`)
                                   (concl th))) THEN
  STRIP_TAC THEN
  UNDISCH_TAC `ns_cstep c g us j Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'` THEN
  REWRITE_TAC[ns_cstep] THEN STRIP_TAC THEN
  ABBREV_TAC `M = LENGTH (l:num list)` THEN
  ABBREV_TAC `E = ns_pgain (ns69_h c) (SUC j) - ns_ell (ns69_h c) M` THEN
  SUBGOAL_THEN `E <= ns69_h c * ns_Hexp j - &2 * ns_aexp (ns69_h c) - &10 * &M` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC NS_PF_SB_INC_EXP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the five pieces *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs':int->bool`; `ns_aexp (ns69_h c) - &1 / &2`;
                `ns_Bexp j + &1 / &2 - ns_kap`;
                `\lab m i p. (wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p -
                             (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p`;
                `M:num`] NS_PF_SB_WCUT_WAVE_PHYS) THEN
  BETA_TAC THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` (LABEL_TAC "B1"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `ns_Hexp j`;
                `\p. (Psi':real^(3,2)finite_sum->real^1) p - (Psi:real^(3,2)finite_sum->real^1) p`;
                `M:num`] NS_PF_SB_MEAN_ETH_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[VECTOR_SUB_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` (LABEL_TAC "B2"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c)`; `ns_Hexp j`;
                `\p. (vth':real^(3,2)finite_sum->real^1) p - (vth:real^(3,2)finite_sum->real^1) p`;
                `M:num`] NS_PF_SB_MEAN_ETH_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[VECTOR_SUB_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (X_CHOOSE_THEN `b3:num` (LABEL_TAC "B3"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs':int->bool`; `ns_Bexp j + &1 / &2 - ns_kap`;
                `\lab m p. (wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p -
                           (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p`;
                `M:num`] NS_PF_SB_WCUT_WAVE_PR_PHYS) THEN
  BETA_TAC THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C4:real` (X_CHOOSE_THEN `b4:num` (LABEL_TAC "B4"))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&2 * ns_aexp (ns69_h c)`; `ns_Hexp j`;
                 `\p. (pm':real^(3,2)finite_sum->real^1) p - (pm:real^(3,2)finite_sum->real^1) p`;
                 `M:num`] NS_PF_SB_RESTRICT_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[VECTOR_SUB_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C5:real` (X_CHOOSE_THEN `b5:num` (LABEL_TAC "B5"))) THEN
  (* smoothness of the pieces on the domain *)
  SUBGOAL_THEN
   `open (ns69_dom c g) /\
    smooth_map_on (ns69_dom c g)
      (ns_phys (ns69_h c) (ns_wave_field c g us Hs' (ns_aexp (ns69_h c) - &1 / &2)
         (\lab m i p. (wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p -
                      (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p))) /\
    smooth_map_on (ns69_dom c g)
      (\z. drop(ns_restrict (ns69_h c)
                  (\p. (Psi':real^(3,2)finite_sum->real^1) p - (Psi:real^(3,2)finite_sum->real^1) p) z) %
           ns_eth (fstcart z)) /\
    smooth_map_on (ns69_dom c g)
      (ns_phys (ns69_h c) (ns_wave_pr c g us Hs'
         (\lab m p. (wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p -
                    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p))) /\
    smooth_map_on (ns69_dom c g)
      (ns_restrict (ns69_h c)
         (\p. (pm':real^(3,2)finite_sum->real^1) p - (pm:real^(3,2)finite_sum->real^1) p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_DOM_OPEN] THEN REWRITE_TAC[NS_PF_SB_DOM_EQ] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_WAVE_PHYS_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `ns_Bexp j + &1 / &2 - ns_kap`] THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_SB_MEAN_ETH_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `ns_Hexp j`] THEN
      ASM_SIMP_TAC[VECTOR_SUB_REFL; REAL_LE_REFL];
      MATCH_MP_TAC NS_PF_SB_WAVE_PR_PHYS_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `ns_Bexp j + &1 / &2 - ns_kap`] THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_SB_MEAN_RESTRICT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `&2 * ns_aexp (ns69_h c)`; `ns_Hexp j`] THEN
      ASM_SIMP_TAC[VECTOR_SUB_REFL; REAL_LE_REFL]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`abs C1 + abs C2 + abs C3 + abs C4 + abs C5`;
                       `(b1:num) + (b2:num) + (b3:num) + (b4:num) + (b5:num)`] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM NS_PF_SB_DOM_EQ]; ALL_TAC] THEN
  (* the exponent comparisons *)
  SUBGOAL_THEN
   `E <= ns69_h c * (ns_Bexp j + &1 / &2 - ns_kap) - (ns_aexp (ns69_h c) - &1 / &2) - &10 * &M /\
    E <= ns69_h c * ns_Hexp j - (ns_aexp (ns69_h c) - &1 / &2) - &5 * &M /\
    E <= ns69_h c * ns_Hexp j - ns_aexp (ns69_h c) - &5 * &M /\
    E <= ns69_h c * (ns_Bexp j + &1 / &2 - ns_kap) - &2 * ns_aexp (ns69_h c) - &10 * &M /\
    E <= ns69_h c * ns_Hexp j - &2 * ns_aexp (ns69_h c) - &4 * &M`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `E <= ns69_h c * ns_Hexp j - &2 * ns_aexp (ns69_h c) - &10 * &M` THEN
    REWRITE_TAC[ns_Bexp; ns_Hexp; ns_Cexp; ns_kap; ns_aexp] THEN
    MP_TAC(SPEC `M:num` REAL_POS) THEN UNDISCH_TAC `&0 < ns69_h c` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the five pointwise bounds *)
  USE_THEN "B1" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; DISCH_TAC] THEN
  USE_THEN "B2" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; DISCH_TAC] THEN
  USE_THEN "B3" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; DISCH_TAC] THEN
  USE_THEN "B4" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; DISCH_TAC] THEN
  USE_THEN "B5" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; DISCH_TAC] THEN
  ABBREV_TAC `B = (b1:num) + (b2:num) + (b3:num) + (b4:num) + (b5:num)` THEN
  SUBGOAL_THEN `(b1:num) <= B /\ (b2:num) <= B /\ (b3:num) <= B /\ (b4:num) <= B /\ (b5:num) <= B`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ARITH_TAC; ALL_TAC] THEN
  (* the decompositions *)
  SUBGOAL_THEN
   `norm(iterated_partial l
      (\z. ns_st_ppot c g us Hs' wpot' Psi' z - ns_st_ppot c g us Hs wpot Psi z) z) <=
    norm(iterated_partial l
      (ns_phys (ns69_h c) (ns_wave_field c g us Hs' (ns_aexp (ns69_h c) - &1 / &2)
         (\lab m i p. wpot' lab m i p - wpot lab m i p))) z) +
    norm(iterated_partial l
      (\z. drop(ns_restrict (ns69_h c) (\p. Psi' p - Psi p) z) % ns_eth (fstcart z)) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SPLIT2 THEN EXISTS_TAC `ns69_dom c g` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_PPOT_DIFF THEN
    MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                          `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`;
                          `wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `vth':real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_SB_DOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l
      (\z. ns_st_ppr c g us Hs' wpr' pm' z - ns_st_ppr c g us Hs wpr pm z) z) <=
    norm(iterated_partial l
      (ns_phys (ns69_h c) (ns_wave_pr c g us Hs' (\lab m p. wpr' lab m p - wpr lab m p))) z) +
    norm(iterated_partial l (ns_restrict (ns69_h c) (\p. pm' p - pm p)) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SPLIT2 THEN EXISTS_TAC `ns69_dom c g` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_PPR_DIFF THEN
    MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                          `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                          `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                          `wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                          `Psi':real^(3,2)finite_sum->real^1`; `vth':real^(3,2)finite_sum->real^1`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_SB_DOM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\z. ns_st_dir c vth' z - ns_st_dir c vth z) =
                (\z. drop(ns_restrict (ns69_h c) (\p. vth' p - vth p) z) % ns_eth (fstcart z))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_PF_SB_DIR_DIFF]; ALL_TAC] THEN
  (* weaken each bound to the common form *)
  MAP_EVERY (fun (t,ex) ->
    FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_PF_SB_QB_FINAL o
                  (fun th -> CONJ (ASSUME `ns69_fixed c`) (CONJ (ASSUME `z IN ns69_dom c g`) th)) o
                  (fun th -> CONJ th (CONJ (ASSUME (mk_comb(mk_comb(`(<=):num->num->bool`,t),`B:num`)))
                                           (ASSUME (mk_comb(mk_comb(`(<=):real->real->bool`,`E:real`),ex))))) o
                  check (fun th -> free_in ex (concl th))))
   [`b5:num`, `ns69_h c * ns_Hexp j - &2 * ns_aexp (ns69_h c) - &4 * &M`;
    `b4:num`, `ns69_h c * (ns_Bexp j + &1 / &2 - ns_kap) - &2 * ns_aexp (ns69_h c) - &10 * &M`;
    `b3:num`, `ns69_h c * ns_Hexp j - ns_aexp (ns69_h c) - &5 * &M`;
    `b2:num`, `ns69_h c * ns_Hexp j - (ns_aexp (ns69_h c) - &1 / &2) - &5 * &M`;
    `b1:num`, `ns69_h c * (ns_Bexp j + &1 / &2 - ns_kap) - (ns_aexp (ns69_h c) - &1 / &2) - &10 * &M`] THEN
  REPEAT DISCH_TAC THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SB_G5_LOADED\n";;

(* Clause (i) of Lemma 9.8 in the form of the statement NS_LEMMA_9_8.        *)
let NS_PF_SB_L98_CLAUSE1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 (Hs:num->int->bool)
    (wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:num->real^(3,2)finite_sum->real^1) (vth:num->real^(3,2)finite_sum->real^1)
    (pm:num->real^(3,2)finite_sum->real^1).
    ns69_cyclable c g us w0 /\
    (!j. ns_cstate c g us w0 j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j)) /\
    (!j. ns_cstep c g us j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j)
                  (Hs (SUC j)) (wpot (SUC j)) (wpr (SUC j)) (Psi (SUC j)) (vth (SUC j)) (pm (SUC j)))
    ==> (!j l. ALL (\i. 1 <= i /\ i <= 4) l
               ==> ?C b. !z. z IN ns69_dom c g
                     ==> norm(iterated_partial l
                                (\z. ns_st_ppot c g us (Hs (SUC j)) (wpot (SUC j)) (Psi (SUC j)) z -
                                     ns_st_ppot c g us (Hs j) (wpot j) (Psi j) z) z) +
                         norm(iterated_partial l
                                (\z. ns_st_dir c (vth (SUC j)) z - ns_st_dir c (vth j) z) z) +
                         norm(iterated_partial l
                                (\z. ns_st_ppr c g us (Hs (SUC j)) (wpr (SUC j)) (pm (SUC j)) z -
                                     ns_st_ppr c g us (Hs j) (wpr j) (pm j) z) z)
                         <= C * ns_qlog (ns69_h c) z pow b *
                            ns_qq (ns69_h c) z rpow
                              (ns_pgain (ns69_h c) (SUC j) - ns_ell (ns69_h c) (LENGTH l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_SB_L98_INC THEN EXISTS_TAC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment g6: clause (iii) of Lemma 9.8: on compact x-sets with q in a    *)
(* compact range the state fields have bounded jets (base: the compact     *)
(* clause of the base field; waves and means: the physical jet bounds,     *)
(* bounded for q in [c1, c2]).                                               *)
(* ========================================================================= *)

let NS_PF_SB_QB_COMPACT = prove
 (`!h (z:real^(3,1)finite_sum) C b e c1 c2.
     &0 < c1 /\ c1 <= ns_qq h z /\ ns_qq h z <= c2 /\ &0 <= C
     ==> C * ns_qlog h z pow b * ns_qq h z rpow e <=
         C * (&1 + abs(log c1) + abs(log c2)) pow b * (c1 rpow e + c2 rpow e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[ns_qlog] THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `log c1 <= log(ns_qq h z) /\ log(ns_qq h z) <= log c2` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 <= c1 rpow e /\ &0 <= c2 rpow e` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `&0 <= e` THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= b /\ &0 <= a ==> x <= a + b`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x <= a /\ &0 <= b ==> x <= a + b`) THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[GSYM REAL_INV_INV] THEN
      GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV) [GSYM RPOW_NEG] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]]]);;

let NS_PF_SB_SPLIT3 = prove
 (`!l s (Fn:real^M->real^N) F1 F2 F3 x.
     open s /\ smooth_map_on s F1 /\ smooth_map_on s F2 /\ smooth_map_on s F3 /\
     (!y. y IN s ==> Fn y = F1 y + F2 y + F3 y) /\ x IN s
     ==> norm(iterated_partial l Fn x) <=
         norm(iterated_partial l F1 x) + norm(iterated_partial l F2 x) +
         norm(iterated_partial l F3 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `Fn:real^M->real^N`; `F1:real^M->real^N`;
                 `\y. (F2:real^M->real^N) y + F3 y`; `x:real^M`] NS_PF_SB_SPLIT2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `\y. (F2:real^M->real^N) y + F3 y`;
                 `F2:real^M->real^N`; `F3:real^M->real^N`; `x:real^M`] NS_PF_SB_SPLIT2) THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_G6A_LOADED\n";;

let NS_PF_SB_QB_COMPACT_ABS = prove
 (`!h (z:real^(3,1)finite_sum) C b e c1 c2.
     &0 < c1 /\ c1 <= ns_qq h z /\ ns_qq h z <= c2
     ==> C * ns_qlog h z pow b * ns_qq h z rpow e <=
         abs C * (&1 + abs(log c1) + abs(log c2)) pow b * (c1 rpow e + c2 rpow e)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs C * ns_qlog h z pow b * ns_qq h z rpow e` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_qlog] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_SB_QB_COMPACT THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let NS_PF_SB_KB_POS = prove
 (`!C L b c1 c2 e. &0 < c1 /\ &0 < c2 /\ &0 <= L
     ==> &0 <= abs C * L pow b * (c1 rpow e + c2 rpow e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC);;

(* Clause (iii) for one state.                                                *)
let NS_PF_SB_L98_COMPACT = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm K0 c1 c2 l.
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\
     compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < ns69_qbig g /\ ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?M. !z. z IN ns69_dom c g /\ fstcart z IN K0 /\
                 c1 <= ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z <= c2
                 ==> norm(iterated_partial l (ns_st_ppot c g us Hs wpot Psi) z) <= M /\
                     norm(iterated_partial l (ns_st_dir c vth) z) <= M /\
                     norm(iterated_partial l (ns_st_ppr c g us Hs wpr pm) z) <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS) THEN
  SUBGOAL_THEN `ns69_setup c g us` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_cyclable c g us w0` THEN SIMP_TAC[ns69_cyclable]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]
         NS_PF_SB_BASE_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `MB:real` (LABEL_TAC "base")) THEN
  ABBREV_TAC `M = LENGTH (l:num list)` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_aexp (ns69_h c) - &1 / &2`;
                `&1`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `M:num`] NS_PF_SB_WCUT_WAVE_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` (LABEL_TAC "B1"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`;
                `Psi:real^(3,2)finite_sum->real^1`; `M:num`] NS_PF_SB_MEAN_ETH_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` (LABEL_TAC "B2"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c)`; `&9 / &10`;
                `vth:real^(3,2)finite_sum->real^1`; `M:num`] NS_PF_SB_MEAN_ETH_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (X_CHOOSE_THEN `b3:num` (LABEL_TAC "B3"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `&1`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `M:num`] NS_PF_SB_WCUT_WAVE_PR_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C4:real` (X_CHOOSE_THEN `b4:num` (LABEL_TAC "B4"))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&2 * ns_aexp (ns69_h c)`; `&9 / &10`;
                 `pm:real^(3,2)finite_sum->real^1`; `M:num`] NS_PF_SB_RESTRICT_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C5:real` (X_CHOOSE_THEN `b5:num` (LABEL_TAC "B5"))) THEN
  ABBREV_TAC `Lg = &1 + abs(log c1) + abs(log c2)` THEN
  SUBGOAL_THEN `&0 <= Lg /\ &0 < c2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Lg" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `e1 = ns69_h c * &1 - (ns_aexp (ns69_h c) - &1 / &2) - &10 * &M` THEN
  ABBREV_TAC `e2 = ns69_h c * &9 / &10 - (ns_aexp (ns69_h c) - &1 / &2) - &5 * &M` THEN
  ABBREV_TAC `e3 = ns69_h c * &9 / &10 - ns_aexp (ns69_h c) - &5 * &M` THEN
  ABBREV_TAC `e4 = ns69_h c * &1 - &2 * ns_aexp (ns69_h c) - &10 * &M` THEN
  ABBREV_TAC `e5 = ns69_h c * &9 / &10 - &2 * ns_aexp (ns69_h c) - &4 * &M` THEN
  EXISTS_TAC `abs MB + abs C1 * Lg pow b1 * (c1 rpow e1 + c2 rpow e1) +
              abs C2 * Lg pow b2 * (c1 rpow e2 + c2 rpow e2) +
              abs C3 * Lg pow b3 * (c1 rpow e3 + c2 rpow e3) +
              abs C4 * Lg pow b4 * (c1 rpow e4 + c2 rpow e4) +
              abs C5 * Lg pow b5 * (c1 rpow e5 + c2 rpow e5)` THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM NS_PF_SB_DOM_EQ]; ALL_TAC] THEN
  USE_THEN "base" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!x C b e. x <= C * ns_qlog (ns69_h c) z pow b * ns_qq (ns69_h c) z rpow e
                          ==> x <= abs C * Lg pow b * (c1 rpow e + c2 rpow e)` (LABEL_TAC "cmp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `C * ns_qlog (ns69_h c) z pow b * ns_qq (ns69_h c) z rpow e` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Lg" THEN MATCH_MP_TAC NS_PF_SB_QB_COMPACT_ABS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun lb ->
     USE_THEN lb (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
     USE_THEN "cmp" (fun cmp -> DISCH_THEN(ASSUME_TAC o MATCH_MP cmp)))
   ["B1"; "B2"; "B3"; "B4"; "B5"] THEN
  SUBGOAL_THEN
   `&0 <= abs C1 * Lg pow b1 * (c1 rpow e1 + c2 rpow e1) /\
    &0 <= abs C2 * Lg pow b2 * (c1 rpow e2 + c2 rpow e2) /\
    &0 <= abs C3 * Lg pow b3 * (c1 rpow e3 + c2 rpow e3) /\
    &0 <= abs C4 * Lg pow b4 * (c1 rpow e4 + c2 rpow e4) /\
    &0 <= abs C5 * Lg pow b5 * (c1 rpow e5 + c2 rpow e5)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_KB_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `open (ns69_dom c g) /\
                smooth_map_on (ns69_dom c g) (ns69_AB c) /\ smooth_map_on (ns69_dom c g) (ns69_BB c) /\
                smooth_map_on (ns69_dom c g) (ns69_pB c)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_DOM_OPEN] THEN REWRITE_TAC[ns69_dom] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_SB_T1_DOM_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns69_dom c g)
      (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) wpot)) /\
    smooth_map_on (ns69_dom c g) (\z. drop(ns_restrict (ns69_h c) Psi z) % ns_eth (fstcart z)) /\
    smooth_map_on (ns69_dom c g) (\z. drop(ns_restrict (ns69_h c) vth z) % ns_eth (fstcart z)) /\
    smooth_map_on (ns69_dom c g) (ns_phys (ns69_h c) (ns_wave_pr c g us Hs wpr)) /\
    smooth_map_on (ns69_dom c g) (ns_restrict (ns69_h c) (pm:real^(3,2)finite_sum->real^1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_SB_DOM_EQ] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_WAVE_PHYS_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC NS_PF_SB_MEAN_ETH_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`] THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      MATCH_MP_TAC NS_PF_SB_MEAN_ETH_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c)`; `&9 / &10`] THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      MATCH_MP_TAC NS_PF_SB_WAVE_PR_PHYS_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC NS_PF_SB_MEAN_RESTRICT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `&2 * ns_aexp (ns69_h c)`; `&9 / &10`] THEN
      ASM_SIMP_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l (ns_st_ppot c g us Hs wpot Psi) z) <=
    norm(iterated_partial l (ns69_AB c) z) +
    norm(iterated_partial l
       (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) wpot)) z) +
    norm(iterated_partial l (\z. drop(ns_restrict (ns69_h c) Psi z) % ns_eth (fstcart z)) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SPLIT3 THEN EXISTS_TAC `ns69_dom c g` THEN
    ASM_REWRITE_TAC[NS_PF_SB_PPOT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l (ns_st_dir c vth) z) <=
    norm(iterated_partial l (ns69_BB c) z) +
    norm(iterated_partial l (\z. drop(ns_restrict (ns69_h c) vth z) % ns_eth (fstcart z)) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SPLIT2 THEN EXISTS_TAC `ns69_dom c g` THEN
    ASM_REWRITE_TAC[NS_PF_SB_DIR_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l (ns_st_ppr c g us Hs wpr pm) z) <=
    norm(iterated_partial l (ns69_pB c) z) +
    norm(iterated_partial l (ns_restrict (ns69_h c) (pm:real^(3,2)finite_sum->real^1)) z) +
    norm(iterated_partial l (ns_phys (ns69_h c) (ns_wave_pr c g us Hs wpr)) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SPLIT3 THEN EXISTS_TAC `ns69_dom c g` THEN
    ASM_REWRITE_TAC[NS_PF_SB_PPR_EQ];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SB_G6_LOADED\n";;

(* Clause (iii) of Lemma 9.8 in the form of the statement NS_LEMMA_9_8.      *)
let NS_PF_SB_L98_CLAUSE3 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 (Hs:num->int->bool)
    (wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:num->real^(3,2)finite_sum->real^1) (vth:num->real^(3,2)finite_sum->real^1)
    (pm:num->real^(3,2)finite_sum->real^1).
    ns69_cyclable c g us w0 /\
    (!j. ns_cstate c g us w0 j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j))
    ==> (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < ns69_qbig g /\
                        ALL (\i. 1 <= i /\ i <= 4) l
                        ==> ?M. !z. z IN ns69_dom c g /\ fstcart z IN K0 /\
                                    c1 <= ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z <= c2
                                    ==> norm(iterated_partial l
                                               (ns_st_ppot c g us (Hs j) (wpot j) (Psi j)) z) <= M /\
                                        norm(iterated_partial l (ns_st_dir c (vth j)) z) <= M /\
                                        norm(iterated_partial l
                                               (ns_st_ppr c g us (Hs j) (wpr j) (pm j)) z) <= M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_SB_L98_COMPACT THEN
  MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`] THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_G6_LOADED\n";;

(* ========================================================================= *)
(* Fragment g7: pointwise jets of a curl (one more derivative of the        *)
(* potential), and jets of vector fields from the jets of their components.*)
(* ========================================================================= *)

let NS_PF_SB_CURL_PT = prove
 (`!l s (A:real^(3,1)finite_sum->real^3) z.
     open s /\ smooth_map_on s A /\ z IN s
     ==> norm(iterated_partial l (ns_curl A) z) <=
         norm(iterated_partial (APPEND l [1]) A z) + norm(iterated_partial (APPEND l [2]) A z) +
         norm(iterated_partial (APPEND l [3]) A z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_CURL_EQ; NS_JET_ITERATED_PARTIAL_SNOC] THEN
  MP_TAC NS_PF_SB_CURL_LIN THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. smooth_map_on s (partial_derivative i (A:real^(3,1)finite_sum->real^3))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(Lk:real^3->real^3) i. linear Lk
       ==> smooth_map_on s (\z. Lk(partial_derivative i (A:real^(3,1)finite_sum->real^3) z)) /\
           iterated_partial l (\z. Lk(partial_derivative i A z)) z =
           Lk(iterated_partial l (partial_derivative i A) z)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\z. (Lk:real^3->real^3)(partial_derivative i (A:real^(3,1)finite_sum->real^3) z)) =
                    Lk o partial_derivative i A` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:num list`; `s:real^(3,1)finite_sum->bool`;
                     `partial_derivative i (A:real^(3,1)finite_sum->real^3)`; `Lk:real^3->real^3`]
             NS_PF_SB_ITER_LINEAR_IMAGE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^(3,1)finite_sum->bool`;
                 `\z. ns_pf_sb_k1 (partial_derivative 1 (A:real^(3,1)finite_sum->real^3) z)`;
                 `\z. ns_pf_sb_k2 (partial_derivative 2 (A:real^(3,1)finite_sum->real^3) z) +
                      ns_pf_sb_k3 (partial_derivative 3 A z)`] NS_JET_ITERATED_PARTIAL_ADD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^(3,1)finite_sum->bool`;
                 `\z. ns_pf_sb_k2 (partial_derivative 2 (A:real^(3,1)finite_sum->real^3) z)`;
                 `\z. ns_pf_sb_k3 (partial_derivative 3 (A:real^(3,1)finite_sum->real^3) z)`]
         NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:real^3) <= x /\ norm(b:real^3) <= y /\ norm(c:real^3) <= w ==> norm(a + b + c) <= x + y + w`) THEN
  ASM_MESON_TAC[REAL_MUL_LID]);;

print_string "NS_PF_SB_G7A_LOADED\n";;

(* ========================================================================= *)
(* Fragment g8: the base velocity on X-windows.  In the band chart of a     *)
(* point, u_B = Q^(-A) (b1 e_r + b2 e_theta + b3 e_z) with b = the base     *)
(* chart field at the chart point (rotation equivariance,                   *)
(* ns_pf_rot_equiv.ml); the chart field has jets bounded uniformly in all  *)
(* bands, so u_B has jets C q^(-A - 6m) on every window X1 <= X <= X2.      *)
(* ========================================================================= *)

let NS_PF_SB_JET_FROM_COMP3 = prove
 (`!m s (f:real^M->real^3) A1 A2 A3.
     open s /\ smooth_map_on s f /\
     ns_jet_bound m s (\x. lift(f x$1)) A1 /\ ns_jet_bound m s (\x. lift(f x$2)) A2 /\
     ns_jet_bound m s (\x. lift(f x$3)) A3
     ==> ns_jet_bound m s f (A1 + A2 + A3)`,
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. iterated_partial l (\x. lift((f:real^M->real^3) x$k)) x =
                    lift(iterated_partial l f x$k)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_SB_PH_ITERATED_PARTIAL_COMPONENT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum(1..dimindex(:3)) (\i. abs(iterated_partial l (f:real^M->real^3) x$i))` THEN
  REWRITE_TAC[NORM_LE_L1; DIMINDEX_3; SUM_3] THEN
  MAP_EVERY (fun k -> FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `x:real^M`] o
                                      check (fun th -> free_in k (concl th) && is_forall(concl th))))
   [`A1:real`; `A2:real`; `A3:real`] THEN
  ASM_REWRITE_TAC[NORM_LIFT] THEN REAL_ARITH_TAC);;

let NS_PF_SB_BCHART_ALL_JETS = prove
 (`!(c:ns69ctx) r1 r2 ze t1 c1 c2 m.
     ns69_fixed c /\ &0 < r1 /\ r1 < r2 /\ &0 < c1 /\ c1 < c2
     ==> ?A. &0 <= A /\
             !n. smooth_map_on (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (ns_bchart c n) /\
                 ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (ns_bchart c n) A`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `Wr = ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2` THEN
  SUBGOAL_THEN `open (Wr:real^3->bool) /\ (!x:real^3. x IN Wr ==> r1 < x$1 /\ x$1 < r2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Wr" THEN ASM_SIMP_TAC[NS_PF_SB_WREG_OPEN] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                  `x:real^3`] NS_PF_SB_WREG_POS) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`; `m:num`]
         NS_PF_SB_FG_ALL_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Afg:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`; `m:num`]
         NS_PF_SB_BB_ALL_JETS_EPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Ab:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_jet_bound m (Wr:real^3->bool) (\x:real^3. lift(x$1)) (r2 + &1)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_jet_bound] THEN MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^3`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `l:num list = []` THENL
     [ASM_REWRITE_TAC[iterated_partial; NORM_LIFT] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&1` THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(ISPECL [`\x:real^3. lift(x$1)`; `&1`; `l:num list`; `x:real^3`] NS_PF_SB_LINEAR_JETS) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[ETA_AX]] THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID; NORM_LIFT] THEN CONJ_TAC THENL
     [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
      GEN_TAC THEN SIMP_TAC[COMPONENT_LE_NORM; DIMINDEX_3; ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (Wr:real^3->bool) (\x:real^3. lift(x$1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `abs Ab + &2 pow m * (r2 + &1) * Afg + Afg` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 <= y ==> &0 <= abs a + x + y`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                `m:num`] NS_PF_SB_BCHART_BAND_JETS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(X_CHOOSE_THEN `Ac:real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_JET_FROM_COMP3 THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `Ab * ns_beps (ns69_h c) n` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM ns_bb] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= abs a ==> x <= abs a`) THEN
    TRANS_TAC REAL_LE_TRANS `Ab * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[ns_beps] THEN
      MATCH_MP_TAC RPOW_1_LE THEN SIMP_TAC[NS_PF_LABELS_BQ_POS; REAL_LT_IMP_LE; NS_PF_SB_BQ_LE1] THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
    EXISTS_TAC `\x:real^3. drop(lift(x$1)) % (lift o ns_bF c n) x` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < (x:real^3)$1` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[o_THM; ns_bF; LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ] THEN
      UNDISCH_TAC `&0 < (x:real^3)$1` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `&2 pow m * (r2 + &1) * Afg` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN ASM_SIMP_TAC[NS_PF_SB_BF_SMOOTH] THEN
      EXPAND_TAC "Wr" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:real^3` THEN
      DISCH_TAC THEN
      MP_TAC(SPECL [`ns69_h c`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                    `x:real^3`] NS_PF_SB_WREG_POS) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MP_TAC(SPEC `Ab:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN EXISTS_TAC `lift o ns_bG c n` THEN
    ASM_REWRITE_TAC[o_THM; ns_bG] THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `Afg:real` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(REAL_ARITH `&0 <= abs Ab`) THEN
    SUBGOAL_THEN `&0 <= &2 pow m * (r2 + &1) * Afg` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

print_string "NS_PF_SB_G8A_LOADED\n";;

let NS_PF_SB_UB_ROT_REP = prove
 (`!(c:ns69ctx) n (w:real^(3,1)finite_sum).
     ns69_fixed c /\ drop(sndcart w) < &1 /\ &0 < ns_rr2 w
     ==> ns69_uB c w =
         ns_bQ n rpow (--(ns_aexp (ns69_h c))) %
         (drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer w))$1)) % ns_er (fstcart w) +
          drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer w))$2)) % ns_eth (fstcart w) +
          drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer w))$3)) % basis 3)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r = sqrt(ns_rr2 (w:real^(3,1)finite_sum))` THEN
  SUBGOAL_THEN `&0 < r /\ r pow 2 = fstcart(w:real^(3,1)finite_sum)$1 pow 2 + fstcart w$2 pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM ns_rr2] THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `x0 = ns_chart (ns69_h c) n (ns_mer (w:real^(3,1)finite_sum))` THEN
  SUBGOAL_THEN `ns_pf_sb_ppt (ns69_h c) n x0 =
                pastecart (vector[r; &0; fstcart(w:real^(3,1)finite_sum)$3]:real^3) (sndcart w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN REWRITE_TAC[ns_pf_sb_ppt] THEN
    REWRITE_TAC[GEN_ALL(CONJUNCT2(CONJUNCT2(SPEC_ALL NS_PF_LABELS_UNCHART)))] THEN
    EXPAND_TAC "r" THEN REWRITE_TAC[ns_mer; VECTOR_3; LIFT_DROP];
    ALL_TAC] THEN
  ABBREV_TAC `cc = fstcart(w:real^(3,1)finite_sum)$1 / r` THEN
  ABBREV_TAC `ss = fstcart(w:real^(3,1)finite_sum)$2 / r` THEN
  SUBGOAL_THEN `cc pow 2 + ss pow 2 = &1` ASSUME_TAC THENL
   [EXPAND_TAC "cc" THEN EXPAND_TAC "ss" THEN
    UNDISCH_TAC `r pow 2 = fstcart(w:real^(3,1)finite_sum)$1 pow 2 + fstcart w$2 pow 2` THEN
    UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_rot cc ss (ns_pf_sb_ppt (ns69_h c) n x0) = w` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
    EXPAND_TAC "cc" THEN EXPAND_TAC "ss" THEN UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns69_uB c w = ns_rot3 cc ss (ns69_uB c (ns_pf_sb_ppt (ns69_h c) n x0))` SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC NS_PF_MR_UB_EQUIV THEN ASM_REWRITE_TAC[SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns69_uB c (ns_pf_sb_ppt (ns69_h c) n x0) =
                ns_bQ n rpow (--(ns_aexp (ns69_h c))) % ns_bchart c n x0` SUBST1_TAC THENL
   [REWRITE_TAC[NS_PF_SB_BCHART_EQ; VECTOR_MUL_ASSOC] THEN
    SUBGOAL_THEN `ns_bQ n rpow --ns_aexp (ns69_h c) * ns_bQ n rpow ns_aexp (ns69_h c) = &1`
      (fun th -> REWRITE_TAC[th; VECTOR_MUL_LID]) THEN
    REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_MUL_LINV THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; ns_rot3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; ns_er; ns_eth] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  ASM_REWRITE_TAC[GSYM ns_rr2] THEN EXPAND_TAC "cc" THEN EXPAND_TAC "ss" THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_G8B_LOADED\n";;

(* Chart functions of the base chart field components on lifted chart regions. *)
let NS_PF_SB_BCHART_LIFT_JETS = prove
 (`!(c:ns69ctx) (W:real^3->bool) m Ab.
     open W /\ &0 <= Ab /\
     (!n. smooth_map_on W (ns_bchart c n) /\ ns_jet_bound m W (ns_bchart c n) Ab)
     ==> ?Cv. &0 <= Cv /\
              !n k. smooth_map_on {p:real^(3,2)finite_sum | fstcart p IN W}
                      (\p. Cx(ns_bchart c n (fstcart p)$k)) /\
                    ns_jet_bound m {p:real^(3,2)finite_sum | fstcart p IN W}
                      (\p. Cx(ns_bchart c n (fstcart p)$k)) Cv`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:num` NS_PF_SB_JET_FSTCART) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Cf * Ab` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `k:num`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o check (is_forall o concl) o
                check (fun th -> free_in `ns_bchart c` (concl th))) THEN
  SUBGOAL_THEN `smooth_map_on W (\x:real^3. lift(ns_bchart c n x$k)) /\
                ns_jet_bound m W (\x:real^3. lift(ns_bchart c n x$k)) Ab` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC NS_PF_SB_PH_JET_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {p:real^(3,2)finite_sum | fstcart p IN W}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {p:real^(3,2)finite_sum | fstcart p IN W}
                  (\p. lift(ns_bchart c n (fstcart p)$k))` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_bchart c n (fstcart p)$k)) =
                  (\x:real^3. lift(ns_bchart c n x$k)) o fstcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `W:real^3->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. Cx(ns_bchart c n (fstcart p)$k)) =
                (\p. (\v:real^1. Cx(drop v)) (lift(ns_bchart c n (fstcart p)$k)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `linear (\v:real^1. Cx(drop v)) /\ (!v:real^1. norm(Cx(drop v)) <= &1 * norm v)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_NORM_CX; REAL_MUL_LID] THEN
    REWRITE_TAC[COMPLEX_CMUL; GSYM NORM_LIFT; LIFT_DROP; REAL_LE_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(\p:real^(3,2)finite_sum. (\v:real^1. Cx(drop v)) (lift(ns_bchart c n (fstcart p)$k))) =
                  (\v:real^1. Cx(drop v)) o (\p. lift(ns_bchart c n (fstcart p)$k))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `{p:real^(3,2)finite_sum | fstcart p IN W}`;
                 `\p:real^(3,2)finite_sum. lift(ns_bchart c n (fstcart p)$k)`;
                 `\v:real^1. Cx(drop v)`; `Cf * Ab`; `&1`] NS_PF_SB_JET_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`W:real^3->bool`; `\x:real^3. lift(ns_bchart c n x$k)`; `Ab:real`] o
                check (is_forall o concl) o check (fun th -> free_in `Cf:real` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REAL_MUL_LID]);;

print_string "NS_PF_SB_G8C_LOADED\n";;

(* Jets of the base velocity on the band windows, uniformly in the bands.     *)
let NS_PF_SB_UB_BAND_JETS = prove
 (`!(c:ns69ctx) R1 R2 m.
     ns69_fixed c /\ &0 < R1 /\ R1 < R2
     ==> ?C0. &0 <= C0 /\
              !n. 4 <= n
                  ==> smooth_map_on (ns_pf_sb_bnbhd (ns69_h c) n R1 R2) (ns69_uB c) /\
                      ns_jet_bound m (ns_pf_sb_bnbhd (ns69_h c) n R1 R2) (ns69_uB c)
                        (C0 * ns_bQ n rpow (--(ns_aexp (ns69_h c)) - &6 * &m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt R1 / &2 /\ sqrt R1 / &2 < sqrt R2 + &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < sqrt R1 /\ sqrt R1 < sqrt R2` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_MONO_LT] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `W = ns_pf_phase_wreg (ns69_h c) (sqrt R1 / &2) (sqrt R2 + &1) (&2) (&4) (&1 / &4) (&4)` THEN
  SUBGOAL_THEN `open (W:real^3->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_PF_SB_WREG_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `sqrt R1 / &2`; `sqrt R2 + &1`; `&2`; `&4`; `&1 / &4`; `&4`; `m:num`]
         NS_PF_SB_BCHART_ALL_JETS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ab:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `W:real^3->bool`; `m:num`; `Ab:real`] NS_PF_SB_BCHART_LIFT_JETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cv:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cv"))) THEN
  MP_TAC(SPECL [`ns69_h c`; `R1:real`; `R2:real`; `m:num`] NS_PF_SB_TERMPHYS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CT:real` (X_CHOOSE_THEN `J:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tp"))))) THEN
  MP_TAC(SPECL [`ns69_h c`; `R1:real`; `R2:real`; `m:num`] NS_PF_SB_FRAME_PHYS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CF:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fr"))) THEN
  EXISTS_TAC `&3 * CT * Cv * (CF + &1)` THEN CONJ_TAC THENL [NS_PF_SB_NN_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `R1:real`; `R2:real`] NS_PF_SB_BNBHD) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bQ n rpow (--(&m))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_BQ_NEGPOW THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  (* the three frame terms *)
  SUBGOAL_THEN
   `!k (Fr:real^(3,1)finite_sum->real^3).
      smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} Fr /\
      ns_jet_bound m (ns_pf_sb_bnbhd (ns69_h c) n R1 R2) Fr ((CF + &1) * ns_bQ n rpow (--(&m)))
      ==> smooth_map_on (ns_pf_sb_bnbhd (ns69_h c) n R1 R2)
            (\z. drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer z))$k)) % Fr z) /\
          ns_jet_bound m (ns_pf_sb_bnbhd (ns69_h c) n R1 R2)
            (\z. drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer z))$k)) % Fr z)
            (CT * Cv * (CF + &1) * ns_bQ n rpow (--(&6 * &m)))`
  (LABEL_TAC "term") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "tp" (MP_TAC o SPECL [`n:num`; `\p:real^(3,2)finite_sum. Cx(ns_bchart c n (fstcart p)$k)`;
                                   `Cv:real`; `{p:real^(3,2)finite_sum | fstcart p IN W}`; `&0`;
                                   `Fr:real^(3,1)finite_sum->real^3`; `CF + &1`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM ns_jet_bound; INTEGER_CLOSED] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cv" (STRIP_ASSUME_TAC o SPECL [`n:num`; `k:num`]) THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[NS_PF_SB_OPEN_FST_PRE];
        X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
        REWRITE_TAC[IN_ELIM_THM; ns_lpt; FSTCART_PASTECART] THEN EXPAND_TAC "W" THEN
        MATCH_MP_TAC NS_PF_SB_BNBHD_WREG THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_RID; RE_CX; REAL_ABS_NUM;
                REAL_MUL_LZERO; REAL_ADD_RID; REAL_POW_ONE; REAL_MUL_LID; ns_lpt; FSTCART_PASTECART] THEN
    REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(Fr:real^(3,1)finite_sum->real^3).
      (Fr = (\z. ns_er (fstcart z)) \/ Fr = (\z. ns_eth (fstcart z)) \/ Fr = (\z. basis 3))
      ==> smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} Fr /\
          ns_jet_bound m (ns_pf_sb_bnbhd (ns69_h c) n R1 R2) Fr ((CF + &1) * ns_bQ n rpow (--(&m)))`
  (LABEL_TAC "frc") THENL
   [GEN_TAC THEN USE_THEN "fr" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[NS_PF_SB_ER_SMOOTH; NS_PF_SB_ETH_SMOOTH; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THENL
     [EXISTS_TAC `CF * ns_bQ n rpow (--(&m))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `CF * ns_bQ n rpow (--(&m))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `norm(basis 3:real^3)` THEN REWRITE_TAC[NS_PF_SB_JET_CONST] THEN
      SIMP_TAC[NORM_BASIS; DIMINDEX_3; ARITH] THEN MATCH_MP_TAC NS_PF_SB_ONE_LE_MUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY (fun (k,fr) ->
     USE_THEN "frc" (MP_TAC o SPEC fr) THEN REWRITE_TAC[] THEN DISCH_TAC THEN
     USE_THEN "term" (MP_TAC o BETA_RULE o SPECL [k; fr]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
   [`1`, `\z:real^(3,1)finite_sum. ns_er (fstcart z)`;
    `2`, `\z:real^(3,1)finite_sum. ns_eth (fstcart z)`;
    `3`, `\z:real^(3,1)finite_sum. basis 3:real^3`] THEN
  (* the representation on the window *)
  SUBGOAL_THEN
   `!w. w IN ns_pf_sb_bnbhd (ns69_h c) n R1 R2
        ==> ns_bQ n rpow (--(ns_aexp (ns69_h c))) %
            ((\z. drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer z))$1)) % ns_er (fstcart z)) w +
             (\z. drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer z))$2)) % ns_eth (fstcart z)) w +
             (\z. drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer z))$3)) % basis 3) w) =
            ns69_uB c w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^(3,1)finite_sum` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_UB_ROT_REP THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `w IN ns_pf_sb_bnbhd (ns69_h c) n R1 R2` THEN
    SIMP_TAC[ns_pf_sb_bnbhd; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `U = ns_pf_sb_bnbhd (ns69_h c) n R1 R2` THEN
  ABBREV_TAC `T1 = \z:real^(3,1)finite_sum.
                  drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer z))$1)) % ns_er (fstcart z)` THEN
  ABBREV_TAC `T2 = \z:real^(3,1)finite_sum.
                  drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer z))$2)) % ns_eth (fstcart z)` THEN
  ABBREV_TAC `T3 = \z:real^(3,1)finite_sum.
                  drop(lift(ns_bchart c n (ns_chart (ns69_h c) n (ns_mer z))$3)) % basis 3:real^3` THEN
  ABBREV_TAC `B = CT * Cv * (CF + &1) * ns_bQ n rpow (--(&6 * &m))` THEN
  MP_TAC(ISPECL [`m:num`; `U:real^(3,1)finite_sum->bool`; `T1:real^(3,1)finite_sum->real^3`;
                 `T2:real^(3,1)finite_sum->real^3`; `T3:real^(3,1)finite_sum->real^3`; `B:real`]
         NS_PF_SB_JET_ADD3) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `U:real^(3,1)finite_sum->bool`;
                 `\z. (T1:real^(3,1)finite_sum->real^3) z + T2 z + T3 z`; `&3 * B`;
                 `ns_bQ n rpow (--(ns_aexp (ns69_h c)))`] NS_PF_SB_JET_RSCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on U
                  (\z. ns_bQ n rpow (--(ns_aexp (ns69_h c))) %
                       ((T1:real^(3,1)finite_sum->real^3) z + T2 z + T3 z))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\z. ns_bQ n rpow (--(ns_aexp (ns69_h c))) %
                    ((T1:real^(3,1)finite_sum->real^3) z + T2 z + T3 z)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC `\z. ns_bQ n rpow (--(ns_aexp (ns69_h c))) %
                  ((T1:real^(3,1)finite_sum->real^3) z + T2 z + T3 z)` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `abs(ns_bQ n rpow (--(ns_aexp (ns69_h c)))) * &3 * B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(ns_bQ n rpow (--(ns_aexp (ns69_h c)))) = ns_bQ n rpow (--(ns_aexp (ns69_h c))) /\
                ns_bQ n rpow (--(ns_aexp (ns69_h c)) - &6 * &m) =
                ns_bQ n rpow (--(ns_aexp (ns69_h c))) * ns_bQ n rpow (--(&6 * &m))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN REAL_ARITH_TAC;
      SIMP_TAC[GSYM RPOW_ADD; NS_PF_LABELS_BQ_POS] THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXPAND_TAC "B" THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_G8_LOADED\n";;

(* The base velocity on an X-window: jets C q^(-A - 6m).                      *)
let NS_PF_SB_UB_WINDOW = prove
 (`!(c:ns69ctx) n0 X1 X2 m.
     ns69_fixed c /\ 4 <= n0 /\ &0 < X1 /\ X1 <= X2
     ==> ?C. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m /\
                   z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2) /\
                   X1 <= ns_XX (ns69_h c) z /\ ns_XX (ns69_h c) z <= X2
                   ==> norm(iterated_partial l (ns69_uB c) z) <=
                       C * ns_qq (ns69_h c) z rpow (--(ns_aexp (ns69_h c)) - &6 * &m)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `X1 / &2`; `&4 * X2 + &1`; `m:num`] NS_PF_SB_UB_BAND_JETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bj"))) THEN
  EXISTS_TAC `C0 * (&1 + &2 rpow (--(ns_aexp (ns69_h c)) - &6 * &m))` THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\
                ns_qq (ns69_h c) z < ns_bQ n0 / &2` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2)` THEN
    SIMP_TAC[ns_local_domain; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `n0:num`; `z:real^(3,1)finite_sum`] NS_PF_SB_COVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `4 <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `n0 <= n:num` THEN UNDISCH_TAC `4 <= n0` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `z IN ns_pf_sb_bnbhd (ns69_h c) n (X1 / &2) (&4 * X2 + &1)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_sb_bnbhd; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `X1 * (&2 * ns_qq (ns69_h c) z) <= ns_rr2 z /\
                  ns_rr2 z <= X2 * (&2 * ns_qq (ns69_h c) z)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `X1 <= ns_XX (ns69_h c) z` THEN UNDISCH_TAC `ns_XX (ns69_h c) z <= X2` THEN
      REWRITE_TAC[ns_XX] THEN
      MP_TAC(SPECL [`X1:real`; `ns_rr2 (z:real^(3,1)finite_sum)`; `&2 * ns_qq (ns69_h c) z`]
             REAL_LE_RDIV_EQ) THEN
      MP_TAC(SPECL [`ns_rr2 (z:real^(3,1)finite_sum)`; `X2:real`; `&2 * ns_qq (ns69_h c) z`]
             REAL_LE_LDIV_EQ) THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < q ==> &0 < &2 * q`] THEN REPEAT DISCH_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `X1 * ns_bQ n <= X1 * (&2 * ns_qq (ns69_h c) z) /\
                  X2 * (&2 * ns_qq (ns69_h c) z) <= X2 * (&2 * ns_bQ n) /\
                  &0 < X1 * ns_bQ n` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "bj" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`] o
                REWRITE_RULE[ns_jet_bound] o check (fun th -> free_in `C0:real` (concl th))) THEN
  ASM_REWRITE_TAC[NS_PF_SB_DIMINDEX_31] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_SB_BQ_VS_Q THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_G8_LOADED\n";;

(* ========================================================================= *)
(* Fragment g9: clause (ii) of Lemma 9.8: the velocity of a state on an     *)
(* X-window, u = u_B + curl(wave potential) + curl(Psi e_theta) + v e_theta,*)
(* with jets C log^b q^(-K_m), K_m = 2A + 10 m + 10.                        *)
(* ========================================================================= *)

let NS_PF_SB_CURL_ADD = prove
 (`!(A:real^(3,1)finite_sum->real^3) B z.
     A differentiable at z /\ B differentiable at z
     ==> ns_curl (\w. A w + B w) z = ns_curl A z + ns_curl B z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curl] THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_SB_SPLIT4 = prove
 (`!l s (Fn:real^M->real^N) F1 F2 F3 F4 x.
     open s /\ smooth_map_on s F1 /\ smooth_map_on s F2 /\ smooth_map_on s F3 /\
     smooth_map_on s F4 /\
     (!y. y IN s ==> Fn y = F1 y + F2 y + F3 y + F4 y) /\ x IN s
     ==> norm(iterated_partial l Fn x) <=
         norm(iterated_partial l F1 x) + norm(iterated_partial l F2 x) +
         norm(iterated_partial l F3 x) + norm(iterated_partial l F4 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `Fn:real^M->real^N`; `F1:real^M->real^N`;
                 `\y. (F2:real^M->real^N) y + F3 y + F4 y`; `x:real^M`] NS_PF_SB_SPLIT2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
                               TRY CONJ_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `\y. (F2:real^M->real^N) y + F3 y + F4 y`;
                 `F2:real^M->real^N`; `F3:real^M->real^N`; `F4:real^M->real^N`; `x:real^M`]
         NS_PF_SB_SPLIT3) THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

print_string "NS_PF_SB_G9A_LOADED\n";;

let NS_PF_SB_ALL_SNOC = prove
 (`!l i. ALL (\i. 1 <= i /\ i <= 4) l /\ 1 <= i /\ i <= 3
         ==> ALL (\i. 1 <= i /\ i <= 4) (APPEND l [i]) /\ LENGTH (APPEND l [i]) = SUC(LENGTH l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]);;

(* Clause (ii) for one state.                                                 *)
let NS_PF_SB_L98_VEL = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm X1 X2 l.
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\ &0 < X1 /\
     ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?C b. !z. z IN ns69_dom c g /\ X1 <= ns_XX (ns69_h c) z /\ ns_XX (ns69_h c) z <= X2
                   ==> norm(iterated_partial l (ns_st_pvel c g us Hs wpot Psi vth) z) <=
                       C * ns_qlog (ns69_h c) z pow b *
                       ns_qq (ns69_h c) z rpow
                         (--(&2 * ns_aexp (ns69_h c) + &10 * &(LENGTH l) + &10))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `X2 < X1` THENL
   [MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS) THEN
  SUBGOAL_THEN `ns69_setup c g us` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_cyclable c g us w0` THEN SIMP_TAC[ns69_cyclable]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS) THEN
  ABBREV_TAC `M = LENGTH (l:num list)` THEN
  ABBREV_TAC `E = --(&2 * ns_aexp (ns69_h c) + &10 * &M + &10)` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `X1:real`; `X2:real`; `M:num`] NS_PF_SB_UB_WINDOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CU:real` (LABEL_TAC "BU")) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_aexp (ns69_h c) - &1 / &2`;
                `&1`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `SUC M`] NS_PF_SB_WCUT_WAVE_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` (LABEL_TAC "B1"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`;
                `Psi:real^(3,2)finite_sum->real^1`; `SUC M`] NS_PF_SB_MEAN_ETH_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` (LABEL_TAC "B2"))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c)`; `&9 / &10`;
                `vth:real^(3,2)finite_sum->real^1`; `M:num`] NS_PF_SB_MEAN_ETH_PHYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (X_CHOOSE_THEN `b3:num` (LABEL_TAC "B3"))) THEN
  ABBREV_TAC `Wv = ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) wpot)` THEN
  ABBREV_TAC `Mp = \z:real^(3,1)finite_sum. drop(ns_restrict (ns69_h c) Psi z) % ns_eth (fstcart z)` THEN
  ABBREV_TAC `Mv = \z:real^(3,1)finite_sum. drop(ns_restrict (ns69_h c) vth z) % ns_eth (fstcart z)` THEN
  SUBGOAL_THEN `open (ns69_dom c g) /\
                smooth_map_on (ns69_dom c g) (Wv:real^(3,1)finite_sum->real^3) /\
                smooth_map_on (ns69_dom c g) (Mp:real^(3,1)finite_sum->real^3) /\
                smooth_map_on (ns69_dom c g) (Mv:real^(3,1)finite_sum->real^3) /\
                smooth_map_on (ns69_dom c g) (ns69_AB c) /\ smooth_map_on (ns69_dom c g) (ns69_BB c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_DOM_OPEN] THEN
    EXPAND_TAC "Wv" THEN EXPAND_TAC "Mp" THEN EXPAND_TAC "Mv" THEN
    REWRITE_TAC[NS_PF_SB_DOM_EQ] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_WAVE_PHYS_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC NS_PF_SB_MEAN_ETH_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`] THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      MATCH_MP_TAC NS_PF_SB_MEAN_ETH_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c)`; `&9 / &10`] THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      MATCH_MP_TAC NS_PF_SB_T1_DOM_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_SB_T1_DOM_SMOOTH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns69_dom c g) (ns69_uB c) /\
                smooth_map_on (ns69_dom c g) (ns_curl Wv) /\
                smooth_map_on (ns69_dom c g) (ns_curl Mp)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL] THEN REWRITE_TAC[ns69_uB] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`abs CU + &3 * abs C1 + &3 * abs C2 + abs C3`; `b1 + b2 + b3:num`] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM NS_PF_SB_DOM_EQ]; ALL_TAC] THEN
  (* the decomposition *)
  SUBGOAL_THEN
   `norm(iterated_partial l (ns_st_pvel c g us Hs wpot Psi vth) z) <=
    norm(iterated_partial l (ns69_uB c) z) + norm(iterated_partial l (ns_curl Wv) z) +
    norm(iterated_partial l (ns_curl Mp) z) +
    norm(iterated_partial l (Mv:real^(3,1)finite_sum->real^3) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SPLIT4 THEN EXISTS_TAC `ns69_dom c g` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `y:real^(3,1)finite_sum`] NS_PF_SB_L97_VEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `ns_st_ppot c g us Hs wpot Psi = (\z. ns69_AB c z + Wv z + Mp z)` SUBST1_TAC THENL
     [REWRITE_TAC[NS_PF_SB_PPOT_EQ] THEN EXPAND_TAC "Wv" THEN EXPAND_TAC "Mp" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!F0:real^(3,1)finite_sum->real^3. smooth_map_on (ns69_dom c g) F0 ==> F0 differentiable at y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns69_dom c g` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ns69_AB c`; `\w:real^(3,1)finite_sum. (Wv:real^(3,1)finite_sum->real^3) w + Mp w`;
                   `y:real^(3,1)finite_sum`] NS_PF_SB_CURL_ADD) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`Wv:real^(3,1)finite_sum->real^3`; `Mp:real^(3,1)finite_sum->real^3`;
                   `y:real^(3,1)finite_sum`] NS_PF_SB_CURL_ADD) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NS_PF_SB_DIR_EQ; ns69_uB] THEN EXPAND_TAC "Mv" THEN REWRITE_TAC[] THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = b1 + b2 + b3:num` THEN
  SUBGOAL_THEN `0 <= B /\ b1 <= B /\ b2 <= B /\ b3 <= B` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `E <= --(ns_aexp (ns69_h c)) - &6 * &M /\ E <= ns69_h c * &1 - (ns_aexp (ns69_h c) - &1 / &2) - &10 * &(SUC M) /\ E <= ns69_h c * &9 / &10 - (ns_aexp (ns69_h c) - &1 / &2) - &5 * &(SUC M) /\ E <= ns69_h c * &9 / &10 - ns_aexp (ns69_h c) - &5 * &M` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[ns_aexp; GSYM REAL_OF_NUM_SUC] THEN
    MP_TAC(SPEC `M:num` REAL_POS) THEN UNDISCH_TAC `&0 < ns69_h c` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l (ns_curl (Wv:real^(3,1)finite_sum->real^3)) z) <=
    norm(iterated_partial (APPEND l [1]) Wv z) + norm(iterated_partial (APPEND l [2]) Wv z) +
    norm(iterated_partial (APPEND l [3]) Wv z)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_CURL_PT THEN EXISTS_TAC `ns69_dom c g` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l (ns_curl (Mp:real^(3,1)finite_sum->real^3)) z) <=
    norm(iterated_partial (APPEND l [1]) Mp z) + norm(iterated_partial (APPEND l [2]) Mp z) +
    norm(iterated_partial (APPEND l [3]) Mp z)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_CURL_PT THEN EXISTS_TAC `ns69_dom c g` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(iterated_partial l (ns69_uB c) z) <=
                abs CU * ns_qlog (ns69_h c) z pow B * ns_qq (ns69_h c) z rpow E` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `0`; `--(ns_aexp (ns69_h c)) - &6 * &M`] THEN ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    USE_THEN "BU" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(iterated_partial (APPEND l [1]) (Wv:real^(3,1)finite_sum->real^3) z) <=
                abs C1 * ns_qlog (ns69_h c) z pow B * ns_qq (ns69_h c) z rpow E` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `b1:num`; `ns69_h c * &1 - (ns_aexp (ns69_h c) - &1 / &2) - &10 * &(SUC M)`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l:num list`; `1`] NS_PF_SB_ALL_SNOC) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; STRIP_TAC] THEN
    USE_THEN "B1" (MP_TAC o SPECL [`APPEND l [1]`; `z:real^(3,1)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(iterated_partial (APPEND l [2]) (Wv:real^(3,1)finite_sum->real^3) z) <=
                abs C1 * ns_qlog (ns69_h c) z pow B * ns_qq (ns69_h c) z rpow E` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `b1:num`; `ns69_h c * &1 - (ns_aexp (ns69_h c) - &1 / &2) - &10 * &(SUC M)`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l:num list`; `2`] NS_PF_SB_ALL_SNOC) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; STRIP_TAC] THEN
    USE_THEN "B1" (MP_TAC o SPECL [`APPEND l [2]`; `z:real^(3,1)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(iterated_partial (APPEND l [3]) (Wv:real^(3,1)finite_sum->real^3) z) <=
                abs C1 * ns_qlog (ns69_h c) z pow B * ns_qq (ns69_h c) z rpow E` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `b1:num`; `ns69_h c * &1 - (ns_aexp (ns69_h c) - &1 / &2) - &10 * &(SUC M)`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l:num list`; `3`] NS_PF_SB_ALL_SNOC) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; STRIP_TAC] THEN
    USE_THEN "B1" (MP_TAC o SPECL [`APPEND l [3]`; `z:real^(3,1)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(iterated_partial (APPEND l [1]) (Mp:real^(3,1)finite_sum->real^3) z) <=
                abs C2 * ns_qlog (ns69_h c) z pow B * ns_qq (ns69_h c) z rpow E` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `b2:num`; `ns69_h c * &9 / &10 - (ns_aexp (ns69_h c) - &1 / &2) - &5 * &(SUC M)`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l:num list`; `1`] NS_PF_SB_ALL_SNOC) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; STRIP_TAC] THEN
    USE_THEN "B2" (MP_TAC o SPECL [`APPEND l [1]`; `z:real^(3,1)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(iterated_partial (APPEND l [2]) (Mp:real^(3,1)finite_sum->real^3) z) <=
                abs C2 * ns_qlog (ns69_h c) z pow B * ns_qq (ns69_h c) z rpow E` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `b2:num`; `ns69_h c * &9 / &10 - (ns_aexp (ns69_h c) - &1 / &2) - &5 * &(SUC M)`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l:num list`; `2`] NS_PF_SB_ALL_SNOC) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; STRIP_TAC] THEN
    USE_THEN "B2" (MP_TAC o SPECL [`APPEND l [2]`; `z:real^(3,1)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(iterated_partial (APPEND l [3]) (Mp:real^(3,1)finite_sum->real^3) z) <=
                abs C2 * ns_qlog (ns69_h c) z pow B * ns_qq (ns69_h c) z rpow E` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `b2:num`; `ns69_h c * &9 / &10 - (ns_aexp (ns69_h c) - &1 / &2) - &5 * &(SUC M)`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l:num list`; `3`] NS_PF_SB_ALL_SNOC) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC; STRIP_TAC] THEN
    USE_THEN "B2" (MP_TAC o SPECL [`APPEND l [3]`; `z:real^(3,1)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(iterated_partial l (Mv:real^(3,1)finite_sum->real^3) z) <=
                abs C3 * ns_qlog (ns69_h c) z pow B * ns_qq (ns69_h c) z rpow E` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `b3:num`; `ns69_h c * &9 / &10 - ns_aexp (ns69_h c) - &5 * &M`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "B3" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SB_G9_LOADED\n";;

(* Clause (ii) of Lemma 9.8 in the form of the statement NS_LEMMA_9_8.       *)
let NS_PF_SB_L98_CLAUSE2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 (Hs:num->int->bool)
    (wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:num->real^(3,2)finite_sum->real^1) (vth:num->real^(3,2)finite_sum->real^1)
    (pm:num->real^(3,2)finite_sum->real^1).
    ns69_cyclable c g us w0 /\
    (!j. ns_cstate c g us w0 j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j))
    ==> (!j X1 X2. &0 < X1
                   ==> ?K. !l. ALL (\i. 1 <= i /\ i <= 4) l
                               ==> ?C b. !z. z IN ns69_dom c g /\
                                             X1 <= ns_XX (ns69_h c) z /\ ns_XX (ns69_h c) z <= X2
                                     ==> norm(iterated_partial l
                                                (ns_st_pvel c g us (Hs j) (wpot j) (Psi j) (vth j)) z)
                                         <= C * ns_qlog (ns69_h c) z pow b *
                                            ns_qq (ns69_h c) z rpow (--(K (LENGTH l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `\m. &2 * ns_aexp (ns69_h c) + &10 * &m + &10` THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC NS_PF_SB_L98_VEL THEN
  MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                        `(wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) j`;
                        `(pm:num->real^(3,2)finite_sum->real^1) j`] THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_G9_LOADED\n";;

(* ========================================================================= *)
(* Fragment g10: the base residual error E_B is flat on the domain: O(q^N)  *)
(* for every N (its flat clause for q <= q1 on X <= Xb, the compact clause  *)
(* for q1 <= q <= qbig on X <= Xb, and E_B = 0 for X >= Xb).                *)
(* ========================================================================= *)

let NS_PF_SB_EB_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_EB c) /\
         (!l Xmax M. ALL (\i. 1 <= i /\ i <= 4) l
              ==> ?C q1. &0 < q1 /\
                     !z. drop(sndcart z) < &1 /\ ns_XX (ns69_h c) z <= Xmax /\ ns_qq (ns69_h c) z <= q1
                         ==> norm(iterated_partial l (ns69_EB c) z) <= C * ns_qq (ns69_h c) z pow M) /\
         (!z. drop(sndcart z) < &1 /\ ns69_Xb c <= ns_XX (ns69_h c) z ==> ns69_EB c z = vec 0) /\
         (!K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ ALL (\i. 1 <= i /\ i <= 4) l
              ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                          c1 <= ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z <= c2
                          ==> norm(iterated_partial l (ns69_EB c) z) <= M)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] o
    check (fun th -> try (let v,_ = dest_forall(concl th) in fst(dest_var v) = "K0") with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

print_string "NS_PF_SB_G10A_LOADED\n";;

(* ========================================================================= *)
(* Fragment g11: the physical angular mean of a lifted field is the         *)
(* cylindrical recomposition of its chart mean: for r > 0,                  *)
(* phys(amean V) z = cyl2cart(x)(Q_n^(-b) cmean_n^b V (lpt z)).  The orbit  *)
(* of the rotations through z is the polar circle started at the angle of  *)
(* z, and a periodic offset of the angle does not change the mean.          *)
(* ========================================================================= *)

let NS_PF_SB_PERIODIC_OFFSET = prove
 (`!(f:real^1->real^N) c.
     f continuous_on (:real^1) /\ (!s. f(lift(&2 * pi) + s) = f s) /\
     &0 <= drop c /\ drop c <= &2 * pi
     ==> integral (interval[lift(&0),lift(&2 * pi)]) (\s. f(c + s)) =
         integral (interval[lift(&0),lift(&2 * pi)]) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a b. (f:real^1->real^N) integrable_on interval[a,b]` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_TRANSLATION; GSYM INTERVAL_TRANSLATION; LIFT_NUM; VECTOR_ADD_RID] THEN
  MP_TAC(ISPECL [`f:real^1->real^N`; `c:real^1`; `c + lift(&2 * pi)`; `lift(&2 * pi)`]
         INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN
  ANTS_TAC THENL [MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(\s. (f:real^1->real^N)(lift(&2 * pi) + s)) = f` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `integral (interval[lift(&2 * pi),c + lift(&2 * pi)]) (f:real^1->real^N) =
                integral (interval[vec 0,c]) f` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:real^1->real^N`; `interval[vec 0:real^1,c]`; `lift(&2 * pi)`]
           INTEGRAL_TRANSLATION) THEN
    ASM_REWRITE_TAC[GSYM INTERVAL_TRANSLATION; VECTOR_ADD_RID; ETA_AX] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_ADD_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^1->real^N`; `vec 0:real^1`; `lift(&2 * pi)`; `c:real^1`]
         INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[DROP_VEC; LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  VECTOR_ARITH_TAC);;

let NS_PF_SB_ANGLE_POL = prove
 (`!z:real^(3,1)finite_sum.
     &0 < ns_rr2 z
     ==> &0 <= ns_angle z /\ ns_angle z < &2 * pi /\
         ns_pfpol_pol(pastecart (ns_mer z) (lift(ns_angle z))) = z`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `complex(fstcart(z:real^(3,1)finite_sum)$1,fstcart z$2)` ARG) THEN
  REWRITE_TAC[GSYM ns_angle] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$1 = sqrt(ns_rr2 z) * cos(ns_angle z) /\
                fstcart z$2 = sqrt(ns_rr2 z) * sin(ns_angle z)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(AP_TERM `Re` th) THEN MP_TAC(AP_TERM `Im` th)) THEN
    REWRITE_TAC[RE; IM; RE_MUL_CX; IM_MUL_CX; RE_CEXP; IM_CEXP; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX;
                REAL_NEG_0; REAL_EXP_0; REAL_MUL_LID; complex_norm; ns_rr2] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfpol_pol; ns_mer; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[PASTECART_INJ; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_SB_ROT_POL = prove
 (`!(m:real^3) th s.
     ns_rot (cos(drop s)) (sin(drop s)) (ns_pfpol_pol(pastecart m (lift th))) =
     ns_pfpol_pol(pastecart m (lift(th + drop s)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_rot; ns_pfpol_pol; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP;
              COS_ADD; SIN_ADD] THEN
  REWRITE_TAC[PASTECART_INJ; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

let NS_PF_SB_CYL_SHIFT2PI = prove
 (`!(u:real^(3,1)finite_sum->real^3) (m:real^3) s.
     ns_pfpol_cyl u (pastecart m (lift(&2 * pi) + s)) = ns_pfpol_cyl u (pastecart m s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pfpol_cyl; ns_pfpol_pol; ns_pfpol_er; ns_pfpol_eth; FSTCART_PASTECART;
              SNDCART_PASTECART; DROP_ADD; LIFT_DROP;
              REAL_ARITH `&2 * pi + x = x + &2 * pi`; SIN_PERIODIC; COS_PERIODIC]);;

let NS_PF_SB_POLCIRCLE_LD = prove
 (`!h qb (z:real^(3,1)finite_sum) s.
     z IN ns_local_domain h qb ==> ns_pfpol_pol(pastecart (ns_mer z) s) IN ns_local_domain h qb`,
  REWRITE_TAC[ns_local_domain; IN_ELIM_THM; ns_qq; NS_PF_POLAR_POL_COMPONENTS; ns_mer; VECTOR_3;
              FSTCART_PASTECART]);;

let NS_PF_SB_POLCIRCLE_OFF = prove
 (`!h qb (z:real^(3,1)finite_sum) s.
     z IN {w | w IN ns_local_domain h qb /\ &0 < ns_rr2 w}
     ==> ns_pfpol_pol(pastecart (ns_mer z) s) IN {w | w IN ns_local_domain h qb /\ &0 < ns_rr2 w}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_SB_POLCIRCLE_LD; NS_PF_POLAR_POL_RR2; FSTCART_PASTECART; ns_mer; VECTOR_3] THEN
  ASM_SIMP_TAC[SQRT_POW_2; NS_PF_SB_RR2_POS]);;

let NS_PF_SB_POLCIRCLE_CONT = prove
 (`!h qb (V:real^(3,1)finite_sum->real^2->real^3) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on {w | w IN ns_local_domain h qb /\ &0 < ns_rr2 w} (ns_phys h V) /\
     z IN ns_local_domain h qb /\ &0 < ns_rr2 z
     ==> (\s. ns_pfpol_cyl (ns_phys h V) (pastecart (ns_mer z) s)) continuous_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^(3,1)finite_sum | w IN ns_local_domain h qb /\ &0 < ns_rr2 w}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_OFFAXIS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`{w:real^(3,1)finite_sum | w IN ns_local_domain h qb /\ &0 < ns_rr2 w}`;
                 `ns_phys h (V:real^(3,1)finite_sum->real^2->real^3)`]
         NS_PF_POLAR_CYL_VEC_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\s. ns_pfpol_cyl (ns_phys h (V:real^(3,1)finite_sum->real^2->real^3))
                       (pastecart (ns_mer z) s)) =
                ns_pfpol_cyl (ns_phys h V) o (\s:real^1. pastecart (ns_mer z) s)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `s:real^1` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(SPECL [`h:real`; `qb:real`; `z:real^(3,1)finite_sum`; `s:real^1`] NS_PF_SB_POLCIRCLE_OFF) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let NS_PF_SB_AMEAN_POLAR = prove
 (`!h (V:real^(3,1)finite_sum->real^2->real^3) (z:real^(3,1)finite_sum).
     &0 < ns_rr2 z /\
     (\s. ns_pfpol_cyl (ns_phys h V) (pastecart (ns_mer z) s)) continuous_on (:real^1)
     ==> ns_phys h (ns_amean V) z =
         ns_cyl2cart (fstcart z) (ns_pfpol_avg (ns_pfpol_cyl (ns_phys h V)) (ns_mer z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_ANGLE_POL) THEN
  SUBGOAL_THEN `&0 < (ns_mer (z:real^(3,1)finite_sum))$1 /\ ns_angle z <= &2 * pi`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_mer; VECTOR_3] THEN ASM_SIMP_TAC[SQRT_POS_LT; REAL_LT_IMP_LE]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ns_phys] THEN REWRITE_TAC[ns_amean; ns_pfpol_avg] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `integral (interval[lift(&0),lift(&2 * pi)])
      (\s. ns_pfpol_cyl (ns_phys h (V:real^(3,1)finite_sum->real^2->real^3))
             (pastecart (ns_mer z) (lift(ns_angle z) + s)))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real^1` THEN
    SUBGOAL_THEN `lift(ns_angle z) + s = lift(ns_angle (z:real^(3,1)finite_sum) + drop s)` SUBST1_TAC THENL
     [REWRITE_TAC[LIFT_ADD; LIFT_DROP]; ALL_TAC] THEN
    SUBGOAL_THEN `ns_rot (cos(drop s)) (sin(drop s)) z =
                  ns_pfpol_pol(pastecart (ns_mer z) (lift(ns_angle (z:real^(3,1)finite_sum) + drop s)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM NS_PF_SB_ROT_POL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_pfpol_cyl; ns_cylc; ns_phys; SNDCART_PASTECART; LIFT_DROP] THEN
    ASM_SIMP_TAC[NS_PF_POLAR_ER_POL; NS_PF_POLAR_MER_POL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. ns_pfpol_cyl (ns_phys h (V:real^(3,1)finite_sum->real^2->real^3))
                        (pastecart (ns_mer z) s)`;
                 `lift(ns_angle (z:real^(3,1)finite_sum))`] NS_PF_SB_PERIODIC_OFFSET) THEN
  ASM_REWRITE_TAC[LIFT_DROP; NS_PF_SB_CYL_SHIFT2PI]);;

let NS_PF_SB_AMEAN_CMEAN = prove
 (`!h qb n b (V:real^(3,1)finite_sum->real^2->real^3) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on {w | w IN ns_local_domain h qb /\ &0 < ns_rr2 w} (ns_phys h V) /\
     z IN ns_local_domain h qb /\ &0 < ns_rr2 z
     ==> ns_phys h (ns_amean V) z =
         ns_cyl2cart (fstcart z) (ns_bQ n rpow (--b) % ns_cmean h n b V (ns_lpt h n z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `qb:real`; `V:real^(3,1)finite_sum->real^2->real^3`; `z:real^(3,1)finite_sum`]
         NS_PF_SB_POLCIRCLE_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `V:real^(3,1)finite_sum->real^2->real^3`; `z:real^(3,1)finite_sum`]
         NS_PF_SB_AMEAN_POLAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `b:real`; `V:real^(3,1)finite_sum->real^2->real^3`; `vec 0:real^2`;
                 `ns_chart h n (ns_mer (z:real^(3,1)finite_sum))`] NS_PF_POLAR_CMEAN_GR) THEN
  REWRITE_TAC[NS_PF_SB_UNCHART_CHART; VECTOR_ADD_RID; ETA_AX] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ns_mer; VECTOR_3] THEN ASM_SIMP_TAC[SQRT_POS_LT];
      MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfpol_gr h n (vec 0) (ns_chart h n (ns_mer z)) = ns_lpt h n (z:real^(3,1)finite_sum)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pfpol_gr; ns_lpt; ns_hph; VECTOR_ADD_RID]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN `&0 < ns_bQ n rpow b` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_LABELS_BQ_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_NEG; REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID]);;

print_string "NS_PF_SB_G11_LOADED\n";;

(* ========================================================================= *)
(* Fragment g12: a state of the cycle is regular (ns_st_regular), so the     *)
(* state lemmas (residual smoothness, Prop 8.1 rows) apply.  The block       *)
(* NS_PF_SB_CC_SM_LINEAR .. NS_PF_SB_CC_MCLS_CREG (chart transfer: a mean    *)
(* class of views makes the global field smooth and torus-periodic on the    *)
(* chart region) is copied, renamed, from ns_pf_cycle_core.ml                *)
(* (NS_PF_CORE_SM_LINEAR .. NS_PF_CORE_MCLS_CREG, fragment f6), which is not *)
(* loaded here.                                                              *)
(* ========================================================================= *)

(* Linear maps are smooth on open sets.                                      *)
let NS_PF_SB_CC_SM_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. x`; `f:real^M->real^N`] SMOOTH_MAP_ON_LINEAR_O) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]);;

(* The band-n chart map of the lifted global space, inverse to the view.    *)
let NS_PF_SB_CC_CHARTMAP_SMOOTH = prove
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
  MATCH_MP_TAC NS_PF_SB_CC_SM_LINEAR THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LINEAR_PASTECART THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL] THEN
    REPEAT STRIP_TAC THEN CONV_TAC REAL_RING;
    SUBGOAL_THEN `(\P:real^(3,2)finite_sum. ns_Jpow k (sndcart P)) = ns_Jpow k o sndcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_SNDCART; NS_PF_CLASSES_JPOW_LINEAR]]);;

let NS_PF_SB_CC_VIEW_CHARTMAP = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) P.
     ns_view h n a G (pastecart (ns_chart h n (fstcart P)) (ns_Jpow (ns_clev h n) (sndcart P))) =
     ns_bQ n rpow a % G P`,
  REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_LABELS_UNCHART;
              NS_PF_SB_JIPOW_JPOW; PASTECART_FST_SND]);;

let NS_PF_SB_CC_FROM_VIEW = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) P.
     G P = inv(ns_bQ n rpow a) %
           ns_view h n a G (pastecart (ns_chart h n (fstcart P)) (ns_Jpow (ns_clev h n) (sndcart P)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_SB_CC_VIEW_CHARTMAP; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN `inv(ns_bQ n rpow a) * ns_bQ n rpow a = &1` (fun th -> REWRITE_TAC[th; VECTOR_MUL_LID]) THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  SIMP_TAC[RPOW_POS_LT; NS_PF_LABELS_BQ_POS]);;

(* Every point of the chart region union lies in some band chart, n >= n0. *)
let NS_PF_SB_CC_CREG_COVER = prove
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

let NS_PF_SB_CC_CHARTMAP_OPEN = prove
 (`!h n k (S:real^(3,2)finite_sum->bool).
     open S ==> open {P:real^(3,2)finite_sum | pastecart (ns_chart h n (fstcart P)) (ns_Jpow k (sndcart P)) IN S}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:real^(3,2)finite_sum` THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `k:num`; `(:real^(3,2)finite_sum)`] NS_PF_SB_CC_CHARTMAP_SMOOTH) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

(* The band-n chart region of the lifted global space.                      *)
let ns_pf_sb_ccU = new_definition
 `ns_pf_sb_ccU (c:ns69ctx) n =
    {P:real^(3,2)finite_sum | pastecart (ns_chart (ns69_h c) n (fstcart P))
                                        (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P)) IN ns_ldom (ns69_h c)}`;;

let NS_PF_SB_CC_U_OPEN = prove
 (`!(c:ns69ctx) n. ns69_fixed c ==> open(ns_pf_sb_ccU c n)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_pf_sb_ccU] THEN MATCH_MP_TAC NS_PF_SB_CC_CHARTMAP_OPEN THEN
  MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]);;

(* Chart transfer: a mean class of views of one global field makes the      *)
(* field smooth and torus-periodic on the chart region.                      *)
let NS_PF_SB_CC_MCLS_CREG = prove
 (`!(c:ns69ctx) (g:ns69geo) a alpha (G:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ ns_Mcls c (ns69g_n0 g) a alpha G
     ==> smooth_map_on (ns_creg c g) G /\
         (!p k. p IN ns_creg c g /\ ns_zvec k ==> G (ns_tshift k p) = G p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Mcls; ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "views") (K ALL_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_creg c g SUBSET UNIONS {ns_pf_sb_ccU c n | ns69g_n0 g <= n}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN X_GEN_TAC `P:real^(3,2)finite_sum` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `P:real^(3,2)finite_sum`] NS_PF_SB_CC_CREG_COVER) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_pf_sb_ccU; IN_ELIM_THM; ns_ldom; FSTCART_PASTECART];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `UNIONS {ns_pf_sb_ccU c n | ns69g_n0 g <= n}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[NS_PF_SB_CC_U_OPEN];
      ALL_TAC] THEN
    X_GEN_TAC `P:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ns_pf_sb_ccU c n` THEN
    EXISTS_TAC `\P:real^(3,2)finite_sum. inv(ns_bQ n rpow a) %
                  ns_view (ns69_h c) n a (G:real^(3,2)finite_sum->real^N)
                          (pastecart (ns_chart (ns69_h c) n (fstcart P))
                                     (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P)))` THEN
    ASM_SIMP_TAC[NS_PF_SB_CC_U_OPEN] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN X_GEN_TAC `Q:real^(3,2)finite_sum` THEN
      DISCH_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_SB_CC_U_OPEN] THEN
      MP_TAC(ISPECL [`ns_pf_sb_ccU c n`; `ns_ldom (ns69_h c)`;
                     `\P:real^(3,2)finite_sum. pastecart (ns_chart (ns69_h c) n (fstcart P))
                                                         (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P))`;
                     `ns_view (ns69_h c) n a (G:real^(3,2)finite_sum->real^N)`] SMOOTH_MAP_ON_COMPOSE_OPEN) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_SB_CC_U_OPEN] THEN
      ASM_SIMP_TAC[NS_PF_SB_CC_CHARTMAP_SMOOTH; NS_PF_SB_CC_U_OPEN] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_pf_sb_ccU; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[GSYM NS_PF_SB_CC_FROM_VIEW]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `P:real^(3,2)finite_sum`] NS_PF_SB_CC_CREG_COVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[SPECL [`ns69_h c`; `n:num`; `a:real`] NS_PF_SB_CC_FROM_VIEW] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MP_TAC(ISPEC `ns_clev (ns69_h c) n` NS_PF_CLASSES_JPOW_LINEAR) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP LINEAR_ADD th]) THEN
  USE_THEN "views" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MP (ASSUME `ns69g_n0 g <= n`) o SPEC `n:num`) THEN
  DISCH_THEN(MP_TAC o SPECL [`pastecart (ns_chart (ns69_h c) n (fstcart (P:real^(3,2)finite_sum)))
                                        (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P))`;
                             `ns_Jpow (ns_clev (ns69_h c) n) k`]) THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; SIMP_TAC[]]);;

(* A state of the cycle is regular (only lenv >= 0 is needed to lower the   *)
(* exponent of the cut wave classes).                                        *)
let NS_PF_SB_CSTATE_REGULAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> ns_st_regular c g us Hs wpot wpr Psi vth pm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN REWRITE_TAC[ns_st_regular] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_WCLS_CUT_ALPHA THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[NS_PF_STATE_LENV_POS] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_WCLS_CUT_ALPHA THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[NS_PF_STATE_LENV_POS] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_CC_MCLS_CREG THEN ASM_MESON_TAC[]]);;

print_string "NS_PF_SB_G12_LOADED\n";;

(* ========================================================================= *)
(* Fragment g13: the base error E_B is flat on the domain, O(q^N) for every *)
(* N: E_B = 0 for X > Xb (open set), its flat clause for q <= q1 and        *)
(* X <= Xb + 1, its compact clause for q1 <= q <= qbig, X <= Xb + 1 (there   *)
(* |x|^2 = 2 q X + x3^2 is bounded, since x3^2 < 1 for q <= 1).             *)
(* ========================================================================= *)

let NS_PF_SB_X3_SQ_LT1 = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 /\ ns_qq h z <= &1
     ==> fstcart z$3 pow 2 < &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`; `&1 - drop(sndcart(z:real^(3,1)finite_sum))`]
         NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[GSYM ns_qq] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z rpow (&2 * h)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_qq h z <= ns_qq h z rpow (&2 * h)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `&2 * h`; `ns_qq h z`] RPOW_MONO_INV) THEN
    ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 * ns_qq h z rpow (&2 * h) <=
                fstcart(z:real^(3,1)finite_sum)$3 pow 2 * ns_qq h z rpow (&2 * h)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_SB_DOM_NORM_BOUND = prove
 (`!(c:ns69ctx) (g:ns69geo) X (z:real^(3,1)finite_sum).
     ns69_fixed c /\ &0 <= X /\ z IN ns69_dom c g /\ ns_XX (ns69_h c) z <= X
     ==> fstcart z IN cball(vec 0:real^3,X + &2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_SB_DOM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_qq (ns69_h c) z <= &1 / &2` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns69g_n0 g` NS_PF_SB_BQ_LE1) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$3 pow 2 < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_X3_SQ_LT1 THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_rr2 (z:real^(3,1)finite_sum) <= X` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_rr2 (z:real^(3,1)finite_sum) = ns_XX (ns69_h c) z * (&2 * ns_qq (ns69_h c) z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ns_XX] THEN UNDISCH_TAC `&0 < ns_qq (ns69_h c) z` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `X * (&2 * ns_qq (ns69_h c) z)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `X + &1 <= (X + &2) pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN MP_TAC(SPEC `X:real` REAL_LE_SQUARE) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_CBALL_0; NORM_LE_SQUARE; DOT_3] THEN
  UNDISCH_TAC `ns_rr2 (z:real^(3,1)finite_sum) <= X` THEN REWRITE_TAC[ns_rr2] THEN
  UNDISCH_TAC `fstcart(z:real^(3,1)finite_sum)$3 pow 2 < &1` THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_SB_EB_DOM = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c
     ==> smooth_map_on (ns69_dom c g) (ns69_EB c) /\
         (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                ==> ?C. !z. z IN ns69_dom c g
                            ==> norm(iterated_partial l (ns69_EB c) z) <= C * ns_qq (ns69_h c) z pow N)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPEC `c:ns69ctx` NS_PF_SB_EB_FACTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "flat")
              (CONJUNCTS_THEN2 (LABEL_TAC "zero") (LABEL_TAC "cpt")))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns69_dom] THEN MATCH_MP_TAC NS_PF_SB_T1_DOM_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REMOVE_THEN "flat" (MP_TAC o SPECL [`l:num list`; `ns69_Xb c + &1`; `N:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `q1:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?c1. &0 < c1 /\ c1 <= ns_bQ (ns69g_n0 g) / &2 /\ c1 <= q1` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min q1 (ns_bQ (ns69g_n0 g) / &2)` THEN
    MP_TAC(SPEC `ns69g_n0 g` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "cpt" (MP_TAC o SPECL [`cball(vec 0:real^3,(ns69_Xb c + &1) + &2)`; `c1:real`;
                                  `ns_bQ (ns69g_n0 g) / &2`; `l:num list`]) THEN
  ASM_REWRITE_TAC[COMPACT_CBALL] THEN DISCH_THEN(X_CHOOSE_TAC `M0:real`) THEN
  EXISTS_TAC `abs C1 + abs M0 / c1 pow N` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\ ns_qq (ns69_h c) z < ns_bQ (ns69g_n0 g) / &2`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs C1 * ns_qq (ns69_h c) z pow N /\ &0 <= abs M0 / c1 pow N * ns_qq (ns69_h c) z pow N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_POW_LE; REAL_LT_IMP_LE; REAL_LE_DIV];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  ASM_CASES_TAC `ns69_Xb c + &1 < ns_XX (ns69_h c) z` THENL
   [MP_TAC(ISPECL [`l:num list`;
                    `{w:real^(3,1)finite_sum | w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
                                               ns69_Xb c < ns_XX (ns69_h c) w}`;
                    `ns69_EB c`; `z:real^(3,1)finite_sum`] NS_PF_SB_ITER_ZERO_OPEN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_OPEN_DOM_XGT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `w:real^(3,1)finite_sum` THEN REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
        STRIP_TAC THEN USE_THEN "zero" MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_qq (ns69_h c) z <= q1` THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * ns_qq (ns69_h c) z pow N` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
                                                     can (find_term ((=) `C1:real`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= z ==> x <= y + z`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_ABS_LE; REAL_POW_LE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `M0:real` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
                                                   can (find_term ((=) `M0:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_DOM_NORM_BOUND THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `x <= z /\ &0 <= y ==> x <= y + z`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < c1 pow N /\ c1 pow N <= ns_qq (ns69_h c) z pow N` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `abs M0 / c1 pow N * c1 pow N` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE]]]);;

print_string "NS_PF_SB_G13_LOADED\n";;

(* ========================================================================= *)
(* Fragment g14: the physical residual of a cycle state on the domain is    *)
(* E_B plus the physical lifted state residual (graph bridge off the axis; *)
(* near the axis the state is the base and the lifted residual vanishes).   *)
(* ========================================================================= *)

let NS_PF_SB_CSTATE_SETUP = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> ns69_setup c g us /\ ns69_fixed c /\ ns_geo_mean c g /\
         4 <= ns69g_n0 g /\ 1 <= ns69g_n0 g /\
         ns_st_regular c g us Hs wpot wpr Psi vth pm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS) THEN
  SUBGOAL_THEN `ns69_setup c g us /\ ns_geo_mean c g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_cyclable c g us w0` THEN SIMP_TAC[ns69_cyclable]; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_CSTATE_REGULAR THEN
  MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_SB_RES_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm (z:real^(3,1)finite_sum).
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\ z IN ns69_dom c g
     ==> ns_residual (&1) (ns_st_pvel c g us Hs wpot Psi vth) (ns_st_ppr c g us Hs wpr pm) z =
         ns69_EB c z + ns_phys (ns69_h c) (ns_st_res c g us Hs wpot wpr Psi vth pm) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`] NS_PF_SB_CSTATE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS) THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\ ns_qq (ns69_h c) z < ns_bQ (ns69g_n0 g) / &2`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  ASM_CASES_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`] NS_PF_STATE_VEL_PR_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_st_vel c g us Hs wpot Psi vth`; `ns_st_pr c g us Hs wpr pm`;
                   `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}`;
                   `z:real^(3,1)finite_sum`] NS_PF_GRAPH_BRIDGE_RESIDUAL_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_STATE_OPEN_FSTD THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_D];
        REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; ns_pfst_D; ns_pfst_qb; ns_local_domain] THEN
        ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `ns69g_n0 g` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[ns_st_pvel; ns_st_ppr] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ns_phys; ns_st_res] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_rr2 (z:real^(3,1)finite_sum) = &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_phys (ns69_h c) (ns_st_res c g us Hs wpot wpr Psi vth pm) z = vec 0` SUBST1_TAC THENL
   [REWRITE_TAC[ns_phys] THEN MATCH_MP_TAC NS_PF_STATE_RES_NEAR_AXIS THEN
    MAP_EVERY EXISTS_TAC [`ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`; `ns_aexp (ns69_h c)`; `&9 / &10`;
                          `&2 * ns_aexp (ns69_h c)`; `&9 / &10`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[NS_PF_SB_XX_AXIS]];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ADD_RID] THEN
  SUBGOAL_THEN
   `!w:real^(3,1)finite_sum. w IN ns69_dom c g /\ ns_XX (ns69_h c) w < ns69_Xa c
      ==> ns_st_ppot c g us Hs wpot Psi w = ns69_AB c w /\ ns_st_dir c vth w = ns69_BB c w /\
          ns_st_ppr c g us Hs wpr pm w = ns69_pB c w`
  (LABEL_TAC "base") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `w:real^(3,1)finite_sum`] NS_PF_SB_L97_BASE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `ns_st_pvel c g us Hs wpot Psi vth`; `ns_st_ppr c g us Hs wpr pm`;
                 `ns69_uB c`; `ns69_pB c`;
                 `{y:real^(3,1)finite_sum | y IN ns69_dom c g /\ ns_XX (ns69_h c) y < ns69_Xa c}`;
                 `z:real^(3,1)finite_sum`] NS_RESIDUAL_LOCAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_OPEN_DOMX THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_ELIM_THM; NS_PF_SB_XX_AXIS];
      X_GEN_TAC `y:real^(3,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                      `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                      `Hs:int->bool`;
                      `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                      `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                      `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                      `pm:real^(3,2)finite_sum->real^1`; `y:real^(3,1)finite_sum`] NS_PF_SB_L97_VEL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns69_uB] THEN
        BINOP_TAC THENL
         [MATCH_MP_TAC NS_CURL_LOCAL THEN
          EXISTS_TAC `{y:real^(3,1)finite_sum | y IN ns69_dom c g /\ ns_XX (ns69_h c) y < ns69_Xa c}` THEN
          ASM_SIMP_TAC[NS_PF_SB_OPEN_DOMX; IN_ELIM_THM] THEN
          X_GEN_TAC `w:real^(3,1)finite_sum` THEN STRIP_TAC THEN
          USE_THEN "base" (MP_TAC o SPEC `w:real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[];
          USE_THEN "base" (MP_TAC o SPEC `y:real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[]];
        USE_THEN "base" (MP_TAC o SPEC `y:real^(3,1)finite_sum`) THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(CONJUNCT2(MATCH_MP NS_PF_STATE_BASE_AXIS_FACTS (ASSUME `ns69_fixed c`))) THEN
  DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THEN REWRITE_TAC[ns_rr2];
    SIMP_TAC[]]);;

print_string "NS_PF_SB_G14_LOADED\n";;

(* ========================================================================= *)
(* Fragment g15: cylindrical rows of the physical angular mean of a lifted *)
(* field V vanishing near the axis: phys(amean V) = m1 e_r + m2 e_theta +    *)
(* m3 e_z on the local domain, the rows m_k are smooth and vanish near the  *)
(* axis, so do the frame products, and off the axis the rows are the chart  *)
(* mean rows: m_k = Q_n^(-b) cmean_n^b(V)(lpt z)_k.                          *)
(* ========================================================================= *)

let ns_pf_sb_mrow = new_definition
 `ns_pf_sb_mrow h (V:real^(3,1)finite_sum->real^2->real^3) k (z:real^(3,1)finite_sum) =
    if ns_rr2 z = &0 then vec 0 else lift(ns_cylc (fstcart z) (ns_phys h (ns_amean V) z)$k)`;;

(* Copied, renamed, from NS_PF_CORE_CYLC_CYL2CART (ns_pf_cycle_core).        *)
let NS_PF_SB_CYLC_CYL2CART = prove
 (`!(x:real^3) (v:real^3). &0 < x$1 pow 2 + x$2 pow 2 ==> ns_cylc x (ns_cyl2cart x v) = v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(sqrt((x:real^3)$1 pow 2 + x$2 pow 2)) pow 2 * (x$1 pow 2 + x$2 pow 2) = &1` MP_TAC THENL
   [REWRITE_TAC[REAL_POW_INV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cylc; ns_cyl2cart; ns_er; ns_eth; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              DOT_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN CONV_TAC REAL_RING);;

let NS_PF_SB_CYLC_ZERO = prove
 (`!x:real^3. ns_cylc x (vec 0) = vec 0`,
  REWRITE_TAC[ns_cylc; DOT_LZERO; VEC_COMPONENT; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]);;

let NS_PF_SB_AMEAN_ZERO_NEAR = prove
 (`!h qb Xa (V:real^(3,1)finite_sum->real^2->real^3) (z:real^(3,1)finite_sum).
     (!w y. w IN ns_local_domain h qb /\ ns_XX h w < Xa ==> V w y = vec 0) /\
     z IN ns_local_domain h qb /\ ns_XX h z < Xa
     ==> ns_phys h (ns_amean V) z = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_phys; ns_amean] THEN
  SUBGOAL_THEN
   `!s:real^1. ns_cylc (fstcart (ns_rot (cos(drop s)) (sin(drop s)) z))
                 ((V:real^(3,1)finite_sum->real^2->real^3) (ns_rot (cos(drop s)) (sin(drop s)) z)
                    (ns_yph h (ns_mer z))) = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real^1` THEN
    SUBGOAL_THEN `(V:real^(3,1)finite_sum->real^2->real^3) (ns_rot (cos(drop s)) (sin(drop s)) z)
                    (ns_yph h (ns_mer z)) = vec 0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_STATE_AM_LD_ROT] THEN
      REWRITE_TAC[ns_XX] THEN
      ASM_SIMP_TAC[NS_PF_STATE_RR2_ROT; NS_PF_STATE_ROT_CIRCLE; NS_PF_STATE_AM_QQ_ROT] THEN
      ASM_REWRITE_TAC[GSYM ns_XX];
      REWRITE_TAC[NS_PF_SB_CYLC_ZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INTEGRAL_0; VECTOR_MUL_RZERO; ns_cyl2cart; VEC_COMPONENT; VECTOR_MUL_LZERO;
                  VECTOR_ADD_LID]);;

let NS_PF_SB_MROW_ZERO = prove
 (`!h qb Xa (V:real^(3,1)finite_sum->real^2->real^3) k (z:real^(3,1)finite_sum).
     (!w y. w IN ns_local_domain h qb /\ ns_XX h w < Xa ==> V w y = vec 0) /\
     z IN ns_local_domain h qb /\ ns_XX h z < Xa
     ==> ns_pf_sb_mrow h V k z = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_sb_mrow] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3)) z = vec 0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_AMEAN_ZERO_NEAR THEN
    MAP_EVERY EXISTS_TAC [`qb:real`; `Xa:real`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[NS_PF_SB_CYLC_ZERO; VEC_COMPONENT; LIFT_NUM]]);;

let NS_PF_SB_MROW_FACTS = prove
 (`!h qb Xa (V:real^(3,1)finite_sum->real^2->real^3).
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\
     smooth_map_on (ns_local_domain h qb) (ns_phys h V) /\
     (!w y. w IN ns_local_domain h qb /\ ns_XX h w < Xa ==> V w y = vec 0)
     ==> (!z. z IN ns_local_domain h qb
              ==> ns_phys h (ns_amean V) z =
                  drop(ns_pf_sb_mrow h V 1 z) % ns_er (fstcart z) +
                  drop(ns_pf_sb_mrow h V 2 z) % ns_eth (fstcart z) +
                  drop(ns_pf_sb_mrow h V 3 z) % basis 3) /\
         (!k. smooth_map_on (ns_local_domain h qb) (ns_pf_sb_mrow h V k)) /\
         smooth_map_on (ns_local_domain h qb) (\z. drop(ns_pf_sb_mrow h V 1 z) % ns_er (fstcart z)) /\
         smooth_map_on (ns_local_domain h qb) (\z. drop(ns_pf_sb_mrow h V 2 z) % ns_eth (fstcart z)) /\
         smooth_map_on (ns_local_domain h qb) (\z. drop(ns_pf_sb_mrow h V 3 z) % (basis 3:real^3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ &0 < ns_rr2 z} /\
                open (ns_local_domain h qb)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_OFFAXIS; NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_local_domain h qb) (ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3)))`
  ASSUME_TAC THENL [MATCH_MP_TAC NS_PF_STATE_AM_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ &0 < ns_rr2 z}
                  (ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_local_domain h qb` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on {z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ &0 < ns_rr2 z}
      (\z. ns_cylc (fstcart z) (ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3)) z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_cylc] THEN MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      REWRITE_TAC[NS_PF_SB_ER_SMOOTH] THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      REWRITE_TAC[NS_PF_SB_ETH_SMOOTH] THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. smooth_map_on {z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ &0 < ns_rr2 z}
                      (ns_pf_sb_mrow h (V:real^(3,1)finite_sum->real^2->real^3) k)` (LABEL_TAC "offsm") THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\z:real^(3,1)finite_sum. lift(ns_cylc (fstcart z)
                  (ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3)) z)$k)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; ns_pf_sb_mrow] THEN SIMP_TAC[REAL_LT_IMP_NZ];
      MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ &0 < ns_rr2 z}`;
                     `\z:real^(3,1)finite_sum. ns_cylc (fstcart z)
                        (ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3)) z)`;
                     `k:num`] SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. smooth_map_on (ns_local_domain h qb)
                      (ns_pf_sb_mrow h (V:real^(3,1)finite_sum->real^2->real^3) k)` (LABEL_TAC "sm") THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_SB_AXIS_GLUE THEN EXISTS_TAC `Xa:real` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "offsm" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_MROW_ZERO THEN
    MAP_EVERY EXISTS_TAC [`qb:real`; `Xa:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k (Fr:real^(3,1)finite_sum->real^3).
                  smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} Fr
                  ==> smooth_map_on (ns_local_domain h qb)
                        (\z. drop(ns_pf_sb_mrow h (V:real^(3,1)finite_sum->real^2->real^3) k z) % Fr z)`
  (LABEL_TAC "prod") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_AXIS_GLUE THEN EXISTS_TAC `Xa:real` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
      USE_THEN "offsm" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ns_pf_sb_mrow h (V:real^(3,1)finite_sum->real^2->real^3) k z = vec 0` SUBST1_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_MROW_ZERO THEN MAP_EVERY EXISTS_TAC [`qb:real`; `Xa:real`] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    ASM_CASES_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THENL
     [SUBGOAL_THEN `ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3)) z = vec 0` SUBST1_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_AMEAN_ZERO_NEAR THEN MAP_EVERY EXISTS_TAC [`qb:real`; `Xa:real`] THEN
        ASM_SIMP_TAC[NS_PF_SB_XX_AXIS];
        ASM_REWRITE_TAC[ns_pf_sb_mrow; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_LID]];
      ASM_REWRITE_TAC[ns_pf_sb_mrow; LIFT_DROP] THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM ns_cyl2cart] THEN
      MATCH_MP_TAC NS_PF_STATE_AM_CYL2CART_CYLC THEN
      MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN
      UNDISCH_TAC `~(ns_rr2 (z:real^(3,1)finite_sum) = &0)` THEN REWRITE_TAC[ns_rr2] THEN REAL_ARITH_TAC];
    ASM_REWRITE_TAC[];
    USE_THEN "prod" MATCH_MP_TAC THEN REWRITE_TAC[NS_PF_SB_ER_SMOOTH];
    USE_THEN "prod" MATCH_MP_TAC THEN REWRITE_TAC[NS_PF_SB_ETH_SMOOTH];
    USE_THEN "prod" MATCH_MP_TAC THEN REWRITE_TAC[SMOOTH_MAP_ON_CONST]]);;

(* Off the axis, in the band charts, the rows are the chart mean rows.       *)
let NS_PF_SB_MROW_CHART = prove
 (`!h qb n b (V:real^(3,1)finite_sum->real^2->real^3) k (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on {w | w IN ns_local_domain h qb /\ &0 < ns_rr2 w} (ns_phys h V) /\
     z IN ns_local_domain h qb /\ &0 < ns_rr2 z
     ==> ns_pf_sb_mrow h V k z = ns_bQ n rpow (--b) % lift(ns_cmean h n b V (ns_lpt h n z)$k)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_pf_sb_mrow; REAL_LT_IMP_NZ] THEN
  MP_TAC(SPECL [`h:real`; `qb:real`; `n:num`; `b:real`; `V:real^(3,1)finite_sum->real^2->real^3`;
                `z:real^(3,1)finite_sum`] NS_PF_SB_AMEAN_CMEAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 < fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM ns_rr2]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_SB_CYLC_CYL2CART; VECTOR_MUL_COMPONENT; LIFT_CMUL]);;

print_string "NS_PF_SB_G15_LOADED\n";;

(* ========================================================================= *)
(* Fragment g16: rho(x) P(Z,T) is in the mean class M_alpha when P is in    *)
(* the moment class S_alpha (rho is supported in the middle of the shell,  *)
(* where the shell weight is bounded below; P o zt has the jets of P).      *)
(* ========================================================================= *)

let NS_PF_SB_INV_LOG2_MONO = prove
 (`!k u v. &0 <= k /\ &1 < u /\ u <= v ==> k / log v pow 2 <= k / log u pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log u /\ log u <= log v` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_PF_SB_SHELLW_MID = prove
 (`!(c:ns69ctx) Xl Xr.
     ns69_fixed c /\ ns69_Xa c < Xl /\ Xl <= Xr /\ Xr < ns69_Xb c
     ==> ?w0. &0 < w0 /\
              !p:real^(3,2)finite_sum.
                 Xl <= ns_Xc (ns69_h c) (fstcart p) /\ ns_Xc (ns69_h c) (fstcart p) <= Xr
                 ==> w0 <= ns_shellw c p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  EXISTS_TAC `exp(--(ns69_aa c / log(Xl / ns69_Xa c) pow 2) - ns69_ab c / log(ns69_Xb c / Xr) pow 2)` THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  REWRITE_TAC[ns_shellw; ns_flatw] THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= x' /\ y <= y' ==> --x' - y' <= --x - y`) THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_SB_INV_LOG2_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < Xr /\ &0 < ns_Xc (ns69_h c) (fstcart(p:real^(3,2)finite_sum))` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]]);;

let NS_PF_SB_ZT_LINEAR = prove
 (`linear (\p:real^(3,2)finite_sum. ns_zt p) /\
   (!v:real^(3,2)finite_sum. norm(ns_zt v) <= &1 * norm v)`,
  CONJ_TAC THENL
   [REWRITE_TAC[ns_zt] THEN
    SUBGOAL_THEN `(\p:real^(3,2)finite_sum. vector[fstcart p$2; fstcart p$3]:real^2) =
                  (\x:real^3. vector[x$2; x$3]:real^2) o fstcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_FSTCART; NS_PF_CLASSES_LINEAR_ZT];
    GEN_TAC THEN REWRITE_TAC[REAL_MUL_LID; ns_zt] THEN
    TRANS_TAC REAL_LE_TRANS `norm(fstcart(v:real^(3,2)finite_sum))` THEN REWRITE_TAC[NORM_FSTCART] THEN
    REWRITE_TAC[NORM_LE; DOT_2; DOT_3; VECTOR_2] THEN
    MP_TAC(SPEC `fstcart(v:real^(3,2)finite_sum)$1` REAL_LE_SQUARE) THEN REAL_ARITH_TAC]);;

let NS_PF_SB_SCLS_ZT_JETS = prove
 (`!(c:ns69ctx) n0 alpha (P:num->real^2->real^N).
     ns69_fixed c /\ 1 <= n0 /\ ns_scls (ns69_h c) n0 alpha P
     ==> (!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. P n (ns_zt p))) /\
         (!m. ?C b. &0 <= C /\
               !n. n0 <= n
                   ==> ns_jet_bound m (ns_ldom (ns69_h c)) (\p. P n (ns_zt p))
                         (C * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_MDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ztdom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_OPEN_ZTDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (\p:real^(3,2)finite_sum. ns_zt p)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_CC_SM_LINEAR THEN ASM_REWRITE_TAC[NS_PF_SB_ZT_LINEAR]; ALL_TAC] THEN
  UNDISCH_TAC `ns_scls (ns69_h c) n0 alpha (P:num->real^2->real^N)` THEN
  REWRITE_TAC[ns_scls] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. (P:num->real^2->real^N) n (ns_zt p))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p. (P:num->real^2->real^N) n (ns_zt p)) = P n o (\p:real^(3,2)finite_sum. ns_zt p)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ztdom (ns69_h c)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; NS_PF_RADIAL_LDOM_ZTDOM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`\n:num. if n0 <= n then ns_ztdom (ns69_h c) else {}`; `ns_beps (ns69_h c)`; `ns_bS`;
                 `\n:num. \y:real^2. &1`; `\n:num. \y:real^2. &1`; `alpha:real`;
                 `P:num->real^2->real^N`] NS_PF_CLASSES_WB_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; REAL_MUL_RID; REAL_POS] THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_PF_SB_BS_GE1 THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) o SPEC `m:num`) THEN
  MP_TAC(INST_TYPE [`:(3,2)finite_sum`,`:M`; `:2`,`:K`] (SPEC `m:num` NS_PF_SB_PH_JET_COMPOSE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`C1 * C * &2 pow m`; `b:num`] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n rpow alpha /\ &0 <= ns_bS n pow b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`ns_ldom (ns69_h c)`; `ns_ztdom (ns69_h c)`; `\p:real^(3,2)finite_sum. ns_zt p`;
     `(P:num->real^2->real^N) n`; `C * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b`; `&1`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_LDOM_ZTDOM; REAL_POS] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `n:num`; `ns_zt (x:real^(3,2)finite_sum)`] o
        check (fun th -> is_forall(concl th) && can (find_term ((=) `C:real`)) (concl th))) THEN
      ASM_SIMP_TAC[NS_PF_RADIAL_LDOM_ZTDOM; DIMINDEX_2; REAL_MUL_RID] THEN
      ANTS_TAC THENL [UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:2)) l` THEN REWRITE_TAC[DIMINDEX_2];
                      SIMP_TAC[]];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN
      ASM_REWRITE_TAC[NS_PF_SB_ZT_LINEAR; REAL_POS];
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `C1 * (C * ns_beps (ns69_h c) n rpow alpha * ns_bS n pow b) * (&1 + &1) pow m` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  REWRITE_TAC[REAL_ARITH `&1 + &1 = &2`] THEN REAL_ARITH_TAC);;

let NS_PF_SB_WEIGHT_ARITH = prove
 (`!C e s t w w0 b.
     &0 <= C /\ &0 <= e /\ &0 <= s /\ s <= t /\ &0 < w0 /\ w0 <= w
     ==> C * e * s pow b <= (C / w0) * e * t pow b * w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `C * e * s pow b = (C / w0) * e * s pow b * w0` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < w0` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; REAL_POW_LE2]);;

let NS_PF_SB_VEC1_CMUL = prove
 (`!a (v:real^1). (a * drop v) % vec 1 = a % v`,
  REWRITE_TAC[CART_EQ; DIMINDEX_1; FORALL_1; VECTOR_MUL_COMPONENT; VEC_COMPONENT; drop] THEN
  REAL_ARITH_TAC);;

(* The class of rho P.                                                        *)
let NS_PF_SB_RHO_SCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) n0 alpha (P:num->real^2->real^1).
     ns69_fixed c /\ ns_geo_mean c g /\ 1 <= n0 /\ ns_scls (ns69_h c) n0 alpha P
     ==> ns_mcls c n0 alpha (\n q. (ns_rhoc c g (fstcart q) * drop(P n (ns_zt q))) % (vec 1:real^1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_M) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n0:num`] NS_PF_CLASSES_MDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`; `P:num->real^2->real^1`] NS_PF_SB_SCLS_ZT_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "smP") (LABEL_TAC "jets")) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69_m1 c`; `ns69_m2 c`] NS_PF_SB_SHELLW_MID) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(X_CHOOSE_THEN `w0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n0:num`] NS_PF_RADIAL_RHO_WB) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
    `\n:num. if n0 <= n
             then {p:real^(3,2)finite_sum | p IN ns_cshell c /\ ns69_m1 c <= ns_Xc (ns69_h c) (fstcart p) /\
                                            ns_Xc (ns69_h c) (fstcart p) <= ns69_m2 c}
             else {}`;
    `{p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ ns_Xc (ns69_h c) (fstcart p) < ns69_m1 c} UNION
     {p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ ns69_m2 c < ns_Xc (ns69_h c) (fstcart p)}`;
    `\p:real^(3,2)finite_sum. lift(ns_rhoc c g (fstcart p))`;
    `\n (p:real^(3,2)finite_sum). (P:num->real^2->real^1) n (ns_zt p)`] NS_PF_RADIAL_WB_CUTPROD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC OPEN_UNION THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_XBAND];
      GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY];
      MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
       [MP_TAC(SPEC `c:ns69ctx` NS_PF_RADIAL_CSHELL_LDOM) THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNION; DE_MORGAN_THM; REAL_NOT_LE] THEN REAL_ARITH_TAC;
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
      STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
      MATCH_MP_TAC NS_PF_RADIAL_RHO_ZERO THEN ASM_REWRITE_TAC[] THEN
      (CONJ_TAC THENL
        [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
         REWRITE_TAC[ns_ldom; IN_ELIM_THM];
         ASM_REAL_ARITH_TAC]);
      ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN USE_THEN "smP" (ACCEPT_TAC o C MATCH_MP (ASSUME `n0:num <= n`));
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_CLASSES_WB_OF_UNIFORM THEN X_GEN_TAC `m:num` THEN
      USE_THEN "jets" (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) o SPEC `m:num`) THEN
      MAP_EVERY EXISTS_TAC [`C / w0`; `b:num`] THEN
      MAP_EVERY X_GEN_TAC [`l:num list`; `n:num`; `p:real^(3,2)finite_sum`] THEN BETA_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `n0:num <= n`) o
        check (fun th -> is_forall(concl th) && can (find_term ((=) `C:real`)) (concl th))) THEN
      REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
      MATCH_MP_TAC NS_PF_SB_WEIGHT_ARITH THEN ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LE THEN ASM_MESON_TAC[REAL_LT_IMP_LE];
        REWRITE_TAC[ns_bS; REAL_LE_POW_2];
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[ns_bS; REAL_LE_POW_2]]];
    REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC] THEN
  REWRITE_TAC[NS_PF_SB_VEC1_CMUL; ns_mcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `(\q:real^(3,2)finite_sum. ns_rhoc c g (fstcart q) % (P:num->real^2->real^1) n (ns_zt q)) =
                    (\q. drop((\p. lift(ns_rhoc c g (fstcart p))) q) % (\p. P n (ns_zt p)) q)`
      SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
        USE_THEN "smP" (ACCEPT_TAC o C MATCH_MP (ASSUME `n0:num <= n`))];
      REWRITE_TAC[ns_zt; NS_PF_RADIAL_FST_TSHIFT];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_rhoc c g (fstcart(p:real^(3,2)finite_sum)) = &0`
        (fun th -> REWRITE_TAC[th; VECTOR_MUL_LZERO]) THEN
      MATCH_MP_TAC NS_PF_RADIAL_RHO_ZERO THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_cshell c)` THEN
      UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
      REWRITE_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN
      SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_SB_G16_LOADED\n";;

(* ========================================================================= *)
(* Fragment g17: the radial row of the mean residual of a cycle state is in *)
(* the class M_(C_J): by Prop 8.1 it is cop_r(view pm) - g_r, the pressure  *)
(* clause makes view pm = pmean(g_r), and Prop 8.3 gives cop_r(pmean g_r) - *)
(* g_r = -rho P - A_0(...), with A_0 flat and P = rmom_0 g_r the first      *)
(* defect, in S_(C_J).                                                       *)
(* ========================================================================= *)

let NS_PF_SB_COP_R_LOCAL = prove
 (`!h n (f:real^(3,2)finite_sum->real^N) f' s p.
     open s /\ p IN s /\ (!q. q IN s ==> f q = f' q)
     ==> ns_cop_r h n f p = ns_cop_r h n f' p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cop_r; ns_tdir] THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^(3,2)finite_sum->real^N) p = partial_derivative i f' p`
    (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_SB_SCLS_COMPONENT = prove
 (`!h n0 alpha (G:num->real^2->real^N) k.
     &0 < h /\ h < &1 / &2 /\ ns_scls h n0 alpha G /\ 1 <= k /\ k <= dimindex(:N)
     ==> ns_scls h n0 alpha (\n y. lift(G n y$k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls; ns_wbound] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ztdom h)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_OPEN_ZTDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:real^2`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= z ==> x <= z`) THEN
  MP_TAC(ISPECL [`l:num list`; `ns_ztdom h`; `(G:num->real^2->real^N) n`; `\v:real^N. lift(v$k)`]
         NS_PF_SB_ITER_LINEAR_IMAGE) THEN
  ASM_SIMP_TAC[LINEAR_LIFT_COMPONENT] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real^2`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NORM_LIFT; COMPONENT_LE_NORM]);;

(* Clauses of a cycle state used for its residual.                          *)
let NS_PF_SB_CSTATE_RES = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
         (?f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
            (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                   ==> ns_wcls_cut c g (ns_lenv c g us) (ns_Bexp j) (\lab. f lab m i)) /\
            (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
            (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                   ==> ?C. !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                               ==> norm(iterated_partial l
                                          (ns_phys (ns69_h c)
                                             (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z y -
                                                    ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm) z y -
                                                    ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y))
                                          z)
                                   <= C * ns_qq (ns69_h c) z pow N)) /\
         ns_mcls c (ns69g_n0 g) (ns_Cexp j)
           (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) /\
         ns_mcls c (ns69g_n0 g) (ns_Cexp j)
           (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) /\
         ns_scls (ns69_h c) (ns69g_n0 g) (ns_Cexp j) (ns_st_defects c g us Hs wpot wpr Psi vth) /\
         (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm p =
                    ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n) p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_SB_ROW1_IDENTITY = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm n (p:real^(3,2)finite_sum).
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$1) =
         ns_cop_r (ns69_h c) n (ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n)) p -
         ns_st_gr c g us Hs wpot wpr Psi vth n p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`] NS_PF_SB_CSTATE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_RES) THEN
  SUBGOAL_THEN
   `ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm) p =
    ns_cop_r (ns69_h c) n (ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n)) p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_COP_R_LOCAL THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_STATE_P81_R) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
         NS_PF_STATE_PROP_8_1_RADIAL) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(fun th -> SUBST_ALL_TAC(MATCH_MP (REAL_ARITH `x = --e ==> e = --x`) th)) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[GSYM DROP_EQ; DROP_SUB; LIFT_DROP] THEN REAL_ARITH_TAC);;

let NS_PF_SB_ROW1_MCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> ns_mcls c (ns69g_n0 g) (ns_Cexp j)
           (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`] NS_PF_SB_CSTATE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_RES) THEN
  MP_TAC(CONJUNCT1 NS_PROP_8_3) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu:real`;
                             `ns_st_gr c g us Hs wpot wpr Psi vth`]) THEN
  ASM_REWRITE_TAC[ns_flatcls] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_scls (ns69_h c) (ns69g_n0 g) (ns_Cexp j)
                  (\n y. lift(ns_rmom 0 (ns_st_gr c g us Hs wpot wpr Psi vth n) y))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`; `ns69g_n0 g`; `ns_Cexp j`; `ns_st_defects c g us Hs wpot wpr Psi vth`; `1`]
           NS_PF_SB_SCLS_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_3; ARITH] THEN
    REWRITE_TAC[ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[VECTOR_3];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns69g_n0 g`; `ns_Cexp j`;
                 `\n y. lift(ns_rmom 0 (ns_st_gr c g us Hs wpot wpr Psi vth n) y)`] NS_PF_SB_RHO_SCLS) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
  EXISTS_TAC `\n p. --((ns_rhoc c g (fstcart p) *
                       ns_rmom 0 (ns_st_gr c g us Hs wpot wpr Psi vth n) (ns_zt p)) % vec 1) -
                    ns_Ae c g n 0
                      (\q. ns_st_gr c g us Hs wpot wpr Psi vth n q -
                           (ns_rhoc c g (fstcart q) *
                            ns_rmom 0 (ns_st_gr c g us Hs wpot wpr Psi vth n) (ns_zt q)) % vec 1) p` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_MCLS_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_MCLS_NEG THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ETA_AX]];
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
           NS_PF_SB_ROW1_IDENTITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[VECTOR_MUL_LNEG]]);;

print_string "NS_PF_SB_G17_LOADED\n";;

(* ========================================================================= *)
(* Fragment g18: physical jets of the angular mean of the state residual:  *)
(* each cylindrical row is a chart mean row of class M_(C_J) (Prop 9.4 (R) *)
(* rows 2, 3; row 1 by g17), so by the mean transfer and the frame products *)
(* phys(amean res) has jets C log^b q^(h C_J - (2A + 1/2) - 5m).             *)
(* ========================================================================= *)

let NS_PF_SB_ROW_FRAME = prove
 (`!(c:ns69ctx) n0 (V:real^(3,1)finite_sum->real^2->real^3) k alpha a (Fr:real^(3,1)finite_sum->real^3).
     ns69_fixed c /\ 4 <= n0 /\
     smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ n0 / &2)) (ns_phys (ns69_h c) V) /\
     smooth_map_on {w | w IN ns_local_domain (ns69_h c) (&4 * ns_bQ n0) /\ &0 < ns_rr2 w}
                   (ns_phys (ns69_h c) V) /\
     (!w y. w IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2) /\ ns_XX (ns69_h c) w < ns69_Xa c
            ==> V w y = vec 0) /\
     ns_mcls c n0 alpha (\n p. lift(ns_cmean (ns69_h c) n a V p$k)) /\
     smooth_map_on {z | &0 < ns_rr2 z} Fr /\
     (!M. ?Cf. &0 <= Cf /\
               !n. ns_jet_bound M (ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1)) Fr
                     (Cf * ns_bQ n rpow (--(&M))))
     ==> !M. ?C b. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= M /\
                         z IN ns_local_domain (ns69_h c) (ns_bQ n0 / &2)
                         ==> norm(iterated_partial l
                                    (\z. drop(ns_pf_sb_mrow (ns69_h c) V k z) % Fr z) z) <=
                             C * ns_qlog (ns69_h c) z pow b *
                             ns_qq (ns69_h c) z rpow (ns69_h c * alpha - a - &5 * &M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `M:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN
   `!n z. n0 <= n /\ drop(sndcart z) < &1 /\ &0 < ns_rr2 z /\
          ns_bQ n / &4 < ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z < &4 * ns_bQ n
          ==> ns_pf_sb_mrow (ns69_h c) V k z =
              ns_bQ n rpow (--a) % lift(ns_cmean (ns69_h c) n a V (ns_lpt (ns69_h c) n z)$k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_MROW_CHART THEN
    EXISTS_TAC `&4 * ns_bQ n0` THEN ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
    MP_TAC(SPECL [`n0:num`; `n:num`] NS_PF_STATE_BQ_MONO) THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. drop(sndcart z) < &1 /\ ns_rr2 z = &0 ==> ns_pf_sb_mrow (ns69_h c) V k z = vec 0`
  ASSUME_TAC THENL [SIMP_TAC[ns_pf_sb_mrow]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`;
                 `\n p. lift(ns_cmean (ns69_h c) n a (V:real^(3,1)finite_sum->real^2->real^3) p$k)`;
                 `ns_pf_sb_mrow (ns69_h c) (V:real^(3,1)finite_sum->real^2->real^3) k`; `M:num`]
         NS_PF_SB_MEAN_PHYS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_TAC `b0:num`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Cf:real` STRIP_ASSUME_TAC o SPEC `M:num` o
    check (fun th -> is_forall(concl th) && can (find_term ((=) `Fr:real^(3,1)finite_sum->real^3`)) (concl th))) THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_bQ n0 / &2`; `ns69_Xa c`; `V:real^(3,1)finite_sum->real^2->real^3`]
         NS_PF_SB_MROW_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `ns_pf_sb_mrow (ns69_h c) (V:real^(3,1)finite_sum->real^2->real^3) k`;
                 `Fr:real^(3,1)finite_sum->real^3`; `ns69_h c * alpha - a - &4 * &M`;
                 `M:num`; `C0:real`; `b0:num`; `Cf:real`] NS_PF_SB_FRAME_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_MROW_ZERO THEN
      MAP_EVERY EXISTS_TAC [`ns_bQ n0 / &2`; `ns69_Xa c`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_SB_MEAN_VANISH THEN
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`;
                            `\n p. lift(ns_cmean (ns69_h c) n a (V:real^(3,1)finite_sum->real^2->real^3) p$k)`] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&2 pow M * C0 * Cf`; `b0:num`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_h c * alpha - a - &5 * &M = (ns69_h c * alpha - a - &4 * &M) - &M` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_SB_FRAME_BASIS3 = prove
 (`!h R1 R2 M. ?Cf. &0 <= Cf /\
     !n. ns_jet_bound M (ns_pf_sb_bnbhd h n R1 R2) (\z:real^(3,1)finite_sum. basis 3:real^3)
           (Cf * ns_bQ n rpow (--(&M)))`,
  REPEAT GEN_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_POS; REAL_MUL_LID] THEN GEN_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `norm(basis 3:real^3)` THEN
  REWRITE_TAC[NS_PF_SB_JET_CONST] THEN
  SIMP_TAC[NORM_BASIS; DIMINDEX_3; ARITH] THEN MATCH_MP_TAC NS_PF_SB_BQ_NEG_GE1 THEN
  REWRITE_TAC[REAL_POS]);;

let NS_PF_SB_FRAMES_JETS = prove
 (`!(c:ns69ctx). ns69_fixed c
     ==> (!M. ?Cf. &0 <= Cf /\
                   !n. ns_jet_bound M (ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1))
                         (\z. ns_er (fstcart z)) (Cf * ns_bQ n rpow (--(&M)))) /\
         (!M. ?Cf. &0 <= Cf /\
                   !n. ns_jet_bound M (ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1))
                         (\z. ns_eth (fstcart z)) (Cf * ns_bQ n rpow (--(&M)))) /\
         (!M. ?Cf. &0 <= Cf /\
                   !n. ns_jet_bound M (ns_pf_sb_bnbhd (ns69_h c) n (ns69_Xa c / &2) (&2 * ns69_Xb c + &1))
                         (\z:real^(3,1)finite_sum. basis 3:real^3) (Cf * ns_bQ n rpow (--(&M))))`,
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[NS_PF_SB_FRAME_BASIS3] THEN CONJ_TAC THEN X_GEN_TAC `M:num` THEN
  MP_TAC(SPECL [`ns69_h c`; `ns69_Xa c / &2`; `&2 * ns69_Xb c + &1`; `M:num`] NS_PF_SB_FRAME_PHYS) THEN
  (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

let NS_PF_SB_MEAN_RES_BOUND = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> smooth_map_on (ns69_dom c g)
           (ns_phys (ns69_h c) (ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm))) /\
         !M. ?C b. !l z. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= M /\ z IN ns69_dom c g
               ==> norm(iterated_partial l
                          (ns_phys (ns69_h c) (ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm))) z) <=
                   C * ns_qlog (ns69_h c) z pow b *
                   ns_qq (ns69_h c) z rpow
                     (ns69_h c * ns_Cexp j - (&2 * ns_aexp (ns69_h c) + &1 / &2) - &5 * &M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`] NS_PF_SB_CSTATE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_RES) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`] NS_PF_SB_ROW1_MCLS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
      (ns_phys (ns69_h c) (ns_st_res c g us Hs wpot wpr Psi vth pm))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_PHYS_RES_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`; `ns_aexp (ns69_h c)`; `&9 / &10`;
                          `&2 * ns_aexp (ns69_h c)`; `&9 / &10`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on {w | w IN ns_local_domain (ns69_h c) (&4 * ns_bQ (ns69g_n0 g)) /\ &0 < ns_rr2 w}
      (ns_phys (ns69_h c) (ns_st_res c g us Hs wpot wpr Psi vth pm))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_PHYS_ON_LIFT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}` THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_pfst_D; ns_pfst_qb] THEN MESON_TAC[];
      MATCH_MP_TAC NS_PF_STATE_RES_LIFT_SMOOTH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w y. w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\ ns_XX (ns69_h c) w < ns69_Xa c
          ==> ns_st_res c g us Hs wpot wpr Psi vth pm w y = vec 0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_RES_NEAR_AXIS THEN
    MAP_EVERY EXISTS_TAC [`ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`; `ns_aexp (ns69_h c)`; `&9 / &10`;
                          `&2 * ns_aexp (ns69_h c)`; `&9 / &10`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_bQ (ns69g_n0 g) / &2`; `ns69_Xa c`;
                 `ns_st_res c g us Hs wpot wpr Psi vth pm`] NS_PF_SB_MROW_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `c:ns69ctx` NS_PF_SB_FRAMES_JETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fr1") (CONJUNCTS_THEN2 (LABEL_TAC "fr2") (LABEL_TAC "fr3"))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_st_mres]) THEN
  REWRITE_TAC[ns69_dom; ns69_qbig] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_AM_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `M:num` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_st_res c g us Hs wpot wpr Psi vth pm`; `1`; `ns_Cexp j`;
                 `&2 * ns_aexp (ns69_h c) + &1 / &2`; `\z:real^(3,1)finite_sum. ns_er (fstcart z)`]
         NS_PF_SB_ROW_FRAME) THEN
  ASM_REWRITE_TAC[NS_PF_SB_ER_SMOOTH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_TAC `b1:num`) o SPEC `M:num`) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_st_res c g us Hs wpot wpr Psi vth pm`; `2`; `ns_Cexp j`;
                 `&2 * ns_aexp (ns69_h c) + &1 / &2`; `\z:real^(3,1)finite_sum. ns_eth (fstcart z)`]
         NS_PF_SB_ROW_FRAME) THEN
  ASM_REWRITE_TAC[NS_PF_SB_ETH_SMOOTH] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `b2:num`) o SPEC `M:num`) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_st_res c g us Hs wpot wpr Psi vth pm`; `3`; `ns_Cexp j`;
                 `&2 * ns_aexp (ns69_h c) + &1 / &2`; `\z:real^(3,1)finite_sum. basis 3:real^3`]
         NS_PF_SB_ROW_FRAME) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (X_CHOOSE_TAC `b3:num`) o SPEC `M:num`) THEN
  MAP_EVERY EXISTS_TAC [`abs C1 + abs C2 + abs C3`; `b1 + b2 + b3:num`] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN ns69_dom c g` ASSUME_TAC THENL [ASM_REWRITE_TAC[ns69_dom; ns69_qbig]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)`;
                 `ns_phys (ns69_h c) (ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm))`;
                 `\z. drop(ns_pf_sb_mrow (ns69_h c) (ns_st_res c g us Hs wpot wpr Psi vth pm) 1 z) %
                      ns_er (fstcart z)`;
                 `\z. drop(ns_pf_sb_mrow (ns69_h c) (ns_st_res c g us Hs wpot wpr Psi vth pm) 2 z) %
                      ns_eth (fstcart z)`;
                 `\z. drop(ns_pf_sb_mrow (ns69_h c) (ns_st_res c g us Hs wpot wpr Psi vth pm) 3 z) %
                      (basis 3:real^3)`;
                 `z:real^(3,1)finite_sum`] NS_PF_SB_SPLIT3) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= x /\ b <= y /\ c <= w ==> n <= a + b + c ==> n <= (x + y + w)`) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN EXISTS_TAC `g:ns69geo` THENL
   [EXISTS_TAC `b1:num`; EXISTS_TAC `b2:num`; EXISTS_TAC `b3:num`] THEN
  EXISTS_TAC `ns69_h c * ns_Cexp j - (&2 * ns_aexp (ns69_h c) + &1 / &2) - &5 * &M` THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN ARITH_TAC);;

print_string "NS_PF_SB_G18_LOADED\n";;

(* ========================================================================= *)
(* Fragment g19: clause (iv) of Lemma 9.8: on the domain the residual of a  *)
(* cycle state is E_B (flat) + the flat remainder of (R) + the mean part   *)
(* (rows in M_(C_J)) + the cut wave field of (R) (class B_J), so its jets   *)
(* are C log^b q^(rho_J - K_m) + C' q^N with K_m = 2 + 10 m.               *)
(* ========================================================================= *)

let NS_PF_SB_RES_EXP = prove
 (`!h J M. &0 < h /\ h < &1 / &3
     ==> ns_pres h J - (&2 + &10 * &M) <= h * ns_Cexp J - (&2 * ns_aexp h + &1 / &2) - &5 * &M /\
         ns_pres h J - (&2 + &10 * &M) <= h * ns_Bexp J - (&2 * ns_aexp h + &1 / &2) - &10 * &M`,
  REWRITE_TAC[ns_pres; ns_Cexp; ns_Bexp; ns_aexp; REAL_ADD_LDISTRIB] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `M:num` REAL_POS) THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_QN_ABS = prove
 (`!x C q (N:num). &0 <= q /\ x <= C * q pow N ==> x <= abs C * q pow N`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `C * q pow N` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_ABS_LE; REAL_POW_LE]);;

(* Clause (iv) for one state.                                                *)
let NS_PF_SB_L98_RES = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 J Hs wpot wpr Psi vth pm l.
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 J Hs wpot wpr Psi vth pm /\
     ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?C b. !N. ?C'. !z. z IN ns69_dom c g
           ==> norm(iterated_partial l
                      (\z. ns_residual (&1) (ns_st_pvel c g us Hs wpot Psi vth)
                                            (ns_st_ppr c g us Hs wpr pm) z) z)
               <= C * ns_qlog (ns69_h c) z pow b *
                  ns_qq (ns69_h c) z rpow (ns_pres (ns69_h c) J - (&2 + &10 * &(LENGTH l))) +
                  C' * ns_qq (ns69_h c) z pow N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `J:num`;
                `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`] NS_PF_SB_CSTATE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_RES) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `J:num`;
                `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`] NS_PF_SB_MEAN_RES_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `CM:real` (X_CHOOSE_TAC `bM:num`) o SPEC `LENGTH(l:num list)`)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                 `ns_Bexp J`; `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `LENGTH(l:num list)`] NS_PF_SB_WCUT_WAVE_PHYS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `CW:real` (X_CHOOSE_TAC `bW:num`)) THEN
  MAP_EVERY EXISTS_TAC [`abs CM + abs CW`; `bM + bW:num`] THEN X_GEN_TAC `N:num` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_SB_EB_DOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`l:num list`; `N:num`])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `CE:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `N:num`] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_amean")) (concl th) &&
                     can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_wave_field")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `CF:real`) THEN
  EXISTS_TAC `abs CE + abs CF` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM ns69_qbig; GSYM ns69_dom]; ALL_TAC] THEN
  MP_TAC(ISPECL
    [`l:num list`; `ns69_dom c g`;
     `\z. ns_residual (&1) (ns_st_pvel c g us Hs wpot Psi vth) (ns_st_ppr c g us Hs wpr pm) z`;
     `ns69_EB c`;
     `ns_phys (ns69_h c)
        (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z y -
               ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm) z y -
               ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y)`;
     `ns_phys (ns69_h c) (ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm))`;
     `ns_phys (ns69_h c) (ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f)`;
     `z:real^(3,1)finite_sum`] NS_PF_SB_SPLIT4) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_DOM_OPEN] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ns69_dom; ns69_qbig] THEN MATCH_MP_TAC NS_PF_STATE_RES_SMOOTH THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `ns_Bexp J` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[ns69_dom] THEN MATCH_MP_TAC NS_PF_SB_WAVE_PHYS_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `ns_Bexp J`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                    `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `J:num`;
                    `Hs:int->bool`;
                    `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                    `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                    `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                    `pm:real^(3,2)finite_sum->real^1`; `y:real^(3,1)finite_sum`] NS_PF_SB_RES_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_phys] THEN VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(REAL_ARITH `e1 <= C /\ f1 <= D /\ m1 <= A /\ w1 <= B
                           ==> n <= e1 + f1 + m1 + w1 ==> n <= (A + B) + (C + D)`) THEN
  MP_TAC(SPECL [`ns69_h c`; `J:num`; `LENGTH(l:num list)`] NS_PF_SB_RES_EXP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QN_ABS THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC NS_PF_SB_QN_ABS THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN MAP_EVERY EXISTS_TAC [`g:ns69geo`; `bM:num`] THEN
    EXISTS_TAC `ns69_h c * ns_Cexp J - (&2 * ns_aexp (ns69_h c) + &1 / &2) - &5 * &(LENGTH(l:num list))` THEN
    ASM_SIMP_TAC[LE_REFL] THEN ARITH_TAC;
    MATCH_MP_TAC NS_PF_SB_QB_FINAL THEN MAP_EVERY EXISTS_TAC [`g:ns69geo`; `bW:num`] THEN
    EXISTS_TAC `ns69_h c * ns_Bexp J - (&2 * ns_aexp (ns69_h c) + &1 / &2) - &10 * &(LENGTH(l:num list))` THEN
    ASM_SIMP_TAC[LE_REFL] THEN ARITH_TAC]);;

(* Clause (iv) of Lemma 9.8 in the form of the statement NS_LEMMA_9_8.       *)
let NS_PF_SB_L98_CLAUSE4 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 (Hs:num->int->bool)
    (wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:num->real^(3,2)finite_sum->real^1) (vth:num->real^(3,2)finite_sum->real^1)
    (pm:num->real^(3,2)finite_sum->real^1).
    ns69_cyclable c g us w0 /\
    (!j. ns_cstate c g us w0 j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j))
    ==> (?Kr. !J l. ALL (\i. 1 <= i /\ i <= 4) l
                    ==> ?C b. !N. ?C'. !z. z IN ns69_dom c g
                          ==> norm(iterated_partial l
                                     (\z. ns_residual (&1)
                                            (ns_st_pvel c g us (Hs J) (wpot J) (Psi J) (vth J))
                                            (ns_st_ppr c g us (Hs J) (wpr J) (pm J)) z) z)
                              <= C * ns_qlog (ns69_h c) z pow b *
                                 ns_qq (ns69_h c) z rpow (ns_pres (ns69_h c) J - Kr (LENGTH l)) +
                                 C' * ns_qq (ns69_h c) z pow N)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `\m:num. &2 + &10 * &m` THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC NS_PF_SB_L98_RES THEN
  EXISTS_TAC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 9.8.                                                                *)
(* ------------------------------------------------------------------------- *)

let NS_LEMMA_9_8 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 (Hs:num->int->bool)
    (wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:num->real^(3,2)finite_sum->real^1) (vth:num->real^(3,2)finite_sum->real^1)
    (pm:num->real^(3,2)finite_sum->real^1).
    ns69_cyclable c g us w0 /\
    (!j. ns_cstate c g us w0 j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j)) /\
    (!j. ns_cstep c g us j (Hs j) (wpot j) (wpr j) (Psi j) (vth j) (pm j)
                  (Hs (SUC j)) (wpot (SUC j)) (wpr (SUC j)) (Psi (SUC j)) (vth (SUC j)) (pm (SUC j)))
    ==> (!j l. ALL (\i. 1 <= i /\ i <= 4) l
               ==> ?C b. !z. z IN ns69_dom c g
                     ==> norm(iterated_partial l
                                (\z. ns_st_ppot c g us (Hs (SUC j)) (wpot (SUC j)) (Psi (SUC j)) z -
                                     ns_st_ppot c g us (Hs j) (wpot j) (Psi j) z) z) +
                         norm(iterated_partial l
                                (\z. ns_st_dir c (vth (SUC j)) z - ns_st_dir c (vth j) z) z) +
                         norm(iterated_partial l
                                (\z. ns_st_ppr c g us (Hs (SUC j)) (wpr (SUC j)) (pm (SUC j)) z -
                                     ns_st_ppr c g us (Hs j) (wpr j) (pm j) z) z)
                         <= C * ns_qlog (ns69_h c) z pow b *
                            ns_qq (ns69_h c) z rpow
                              (ns_pgain (ns69_h c) (SUC j) - ns_ell (ns69_h c) (LENGTH l))) /\
        (!j X1 X2. &0 < X1
                   ==> ?K. !l. ALL (\i. 1 <= i /\ i <= 4) l
                               ==> ?C b. !z. z IN ns69_dom c g /\
                                             X1 <= ns_XX (ns69_h c) z /\ ns_XX (ns69_h c) z <= X2
                                     ==> norm(iterated_partial l
                                                (ns_st_pvel c g us (Hs j) (wpot j) (Psi j) (vth j)) z)
                                         <= C * ns_qlog (ns69_h c) z pow b *
                                            ns_qq (ns69_h c) z rpow (--(K (LENGTH l)))) /\
        (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < ns69_qbig g /\
                        ALL (\i. 1 <= i /\ i <= 4) l
                        ==> ?M. !z. z IN ns69_dom c g /\ fstcart z IN K0 /\
                                    c1 <= ns_qq (ns69_h c) z /\ ns_qq (ns69_h c) z <= c2
                                    ==> norm(iterated_partial l
                                               (ns_st_ppot c g us (Hs j) (wpot j) (Psi j)) z) <= M /\
                                        norm(iterated_partial l (ns_st_dir c (vth j)) z) <= M /\
                                        norm(iterated_partial l
                                               (ns_st_ppr c g us (Hs j) (wpr j) (pm j)) z) <= M) /\
        (?Kr. !J l. ALL (\i. 1 <= i /\ i <= 4) l
                    ==> ?C b. !N. ?C'. !z. z IN ns69_dom c g
                          ==> norm(iterated_partial l
                                     (\z. ns_residual (&1)
                                            (ns_st_pvel c g us (Hs J) (wpot J) (Psi J) (vth J))
                                            (ns_st_ppr c g us (Hs J) (wpr J) (pm J)) z) z)
                              <= C * ns_qlog (ns69_h c) z pow b *
                                 ns_qq (ns69_h c) z rpow (ns_pres (ns69_h c) J - Kr (LENGTH l)) +
                                 C' * ns_qq (ns69_h c) z pow N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `Hs:num->int->bool`;
                  `wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:num->real^(3,2)finite_sum->real^1`; `vth:num->real^(3,2)finite_sum->real^1`;
                  `pm:num->real^(3,2)finite_sum->real^1`] NS_PF_SB_L98_CLAUSE1) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `Hs:num->int->bool`;
                  `wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:num->real^(3,2)finite_sum->real^1`; `vth:num->real^(3,2)finite_sum->real^1`;
                  `pm:num->real^(3,2)finite_sum->real^1`] NS_PF_SB_L98_CLAUSE2) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `Hs:num->int->bool`;
                  `wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:num->real^(3,2)finite_sum->real^1`; `vth:num->real^(3,2)finite_sum->real^1`;
                  `pm:num->real^(3,2)finite_sum->real^1`] NS_PF_SB_L98_CLAUSE3) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `Hs:num->int->bool`;
                  `wpot:num->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num->num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:num->real^(3,2)finite_sum->real^1`; `vth:num->real^(3,2)finite_sum->real^1`;
                  `pm:num->real^(3,2)finite_sum->real^1`] NS_PF_SB_L98_CLAUSE4) THEN
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_SB_G19_LOADED\n";;

