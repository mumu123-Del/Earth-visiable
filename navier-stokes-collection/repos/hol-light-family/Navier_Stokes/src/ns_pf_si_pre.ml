(* ========================================================================= *)
(* Unit ns_pf_si_pre: the pre-state wave facts of the initialization         *)
(* (ns_pf_step_init.ml), used by ns_pf_step_init.ml and by the primary       *)
(* covariance cancellation of ns_pf_bstress_cov.ml. The stage-0 data:        *)
(* ns_pf_si_hs = {1, -1, 2, -2}, the primary curl potentials ns_pf_si_wpot   *)
(* (curl potentials (7.38) of w0 at +-1, zero elsewhere) and the cut pulse   *)
(* pressures ns_pf_si_wpr0. The geometry context ns_pf_si_ctx0 (setup,       *)
(* n0 >= 6, the envelope in (0,1], the integer phases, Lemma 7.7) and its    *)
(* eventual form NS_PF_SI_CTX0_EVENTUALLY. The primary waves: velocity       *)
(* amplitude = w0 + curl remainder (NS_PF_SI_VAMP_EQ), the remainder in      *)
(* W_(1 - kap) and the potentials in W_1 cut (NS_PF_SI_WPOT_CLS,             *)
(* NS_PF_SI_PRE_WPOT), conjugate symmetry (NS_PF_SI_PRE_CNJ), the velocity   *)
(* amplitudes in W_(1/2) and their deviation from w0 in W_(17/25)            *)
(* (NS_PF_SI_PRE_VAMP); the pre-state regularity with zero pressure          *)
(* coefficients (NS_PF_SI_PRE_REGULAR0) and the covariance class M_1         *)
(* (NS_PF_SI_PRE_COV, by COV_IDENTITY and COVCLASS_BILINEAR).                *)
(*                                                                           *)
(* Fragments: e0 header; e1 stage-0 data; e2 context; e3 primary waves;      *)
(* e4 pre-state wave classes; e5 regularity and covariances.                 *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_pf_cov_l77.ml";;
needs "src/ns_pf_covclass.ml";;

prioritize_real();;

type_invention_error := true;;

print_string "NS_PF_SI_PRE_E0_LOADED\n";;

(* Fragment e1: the stage-0 data. *)

(* ------------------------------------------------------------------------- *)
(* The stage-0 data.  Harmonics {1, -1, 2, -2}; at +-1 the curl potentials   *)
(* (7.38) of the primary amplitudes w0, and the cut pulse pressures of       *)
(* Proposition 9.1 (psi(v/L_s) times a pulse pressure pr, conjugate at -1);  *)
(* zero at every other harmonic.                                             *)
(* ------------------------------------------------------------------------- *)

let ns_pf_si_hs = new_definition
 `ns_pf_si_hs = {&1:int, --(&1), &2, --(&2)}`;;


let ns_pf_si_wpot = new_definition
 `ns_pf_si_wpot (c:ns69ctx) (g:ns69geo) us
      (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
      (lab:num#(int#int#int)#bool) (k:int) (i:num) (p:real^(3,2)finite_sum) =
    if k = &1 \/ k = --(&1)
    then ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int k) (ns_lnorm c g us lab p)
                    (\j. w0 lab k j p) i
    else Cx(&0)`;;


let ns_pf_si_wpr0 = new_definition
 `ns_pf_si_wpr0 (c:ns69ctx) (g:ns69geo)
      (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
      (lab:num#(int#int#int)#bool) (k:int) (p:real^(3,2)finite_sum) =
    if k = &1 then Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * pr lab p
    else if k = --(&1) then cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * pr lab p)
    else Cx(&0)`;;


let NS_PF_SI_HS_FACTS = prove
 (`FINITE ns_pf_si_hs /\ ~(&0 IN ns_pf_si_hs) /\ (!m. m IN ns_pf_si_hs ==> --m IN ns_pf_si_hs) /\
   (!m. m IN ns_pf_si_hs <=> m = &1 \/ m = --(&1) \/ m = &2 \/ m = --(&2))`,
  REWRITE_TAC[ns_pf_si_hs; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC INT_REDUCE_CONV THEN GEN_TAC THEN INT_ARITH_TAC);;

print_string "NS_PF_SI_PRE_E1_LOADED\n";;

(* ========================================================================= *)
(* Fragment e2: the geometry context.  The eventual statements used here are *)
(* read off as predicates of the geometry (their eventual bodies, taken    *)
(* from the theorem texts); the context holds eventually in the first band.*)
(* ========================================================================= *)

(* The body of an eventual statement !c g us. A ==> ns_eventually_g g      *)
(* (\g'. B g') as a predicate name c g us = B g.                            *)
let ns_pf_si_mk_body name th =
  let vs, bod = strip_forall (concl th) in
  let lam = rand(snd(dest_imp bod)) in
  let g' = bndvar lam and b = body lam in
  let b' = vsubst [el 1 vs, g'] b in
  let ty = itlist (fun v ty -> mk_fun_ty (type_of v) ty) vs bool_ty in
  new_definition (mk_eq(list_mk_comb(mk_var(name, ty), vs), b'));;


let ns_pf_si_l77 = ns_pf_si_mk_body "ns_pf_si_l77" NS_LEMMA_7_7;;

(* The geometry context of the pre-state. *)
let ns_pf_si_ctx0 = new_definition
 `ns_pf_si_ctx0 (c:ns69ctx) (g:ns69geo) us <=>
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g /\ 6 <= ns69g_n0 g /\
    (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
             ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
    (!lab. lab IN ns_labels c g
           ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\
               ~(ns_lp c g us lab = &0)) /\
    ns_pf_si_l77 c g us`;;


(* The eventual form of a body.                                             *)
let NS_PF_SI_BODY_EV_TAC th def =
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] th) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] NS_PF_CYCLE_EVENTUALLY_MONO) THEN
  REWRITE_TAC[def];;

let NS_PF_SI_CTX0_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
     ==> ns_eventually_g g (\g'. ns_pf_si_ctx0 c g' us)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns69_setup c g' us /\ ns_geo_mean c g' /\ 6 <= ns69g_n0 g')`
  MP_TAC THENL
   [REWRITE_TAC[ns_eventually_g] THEN EXISTS_TAC `MAX (ns69g_n0 g) 6` THEN
    REWRITE_TAC[NS_PF_CYCLE_MAX_LE; NS_PF_LABELS_WITH_N0; NS_PF_CYCLE_GEO_MEAN_WITH_N0] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CYCLE_SETUP_MONO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP NS_PF_CORE_LLAM0_EVENTUALLY (ASSUME `ns69_setup c g us`)) THEN
  MP_TAC(MATCH_MP NS_PF_CORE_KP_EVENTUALLY (ASSUME `ns69_setup c g us`)) THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. ns_pf_si_l77 c g' us)` MP_TAC THENL
   [NS_PF_SI_BODY_EV_TAC NS_LEMMA_7_7 ns_pf_si_l77; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `N1:num`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `N2:num`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `N3:num`) (X_CHOOSE_TAC `N4:num`)))) THEN
  EXISTS_TAC `MAX N1 (MAX N2 (MAX N3 N4))` THEN
  REWRITE_TAC[NS_PF_CYCLE_MAX_LE] THEN X_GEN_TAC `n1:num` THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `n1:num` o check (is_forall o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_si_ctx0] THEN
  MATCH_MP_TAC NS_PF_CORE_ENVELOPE_FACTS THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns69_setup c (ns69g_with_n0 g n1) us` THEN
  REWRITE_TAC[ns69_setup; ns_slot_system] THEN SIMP_TAC[]);;

print_string "NS_PF_SI_PRE_E2_LOADED\n";;

(* ========================================================================= *)
(* Fragment e3: the primary waves of the pre-state.  Conjugation algebra of  *)
(* the curl potential and the pulse pressure; the primary amplitudes w0 are *)
(* real, normal to the phase normal (Lemma 7.4 via ns_pf_cov_hpulse) and in *)
(* W_(1/2) cut (Prop 7.5 via ns_primary); the curl potentials are in W_1    *)
(* cut and their velocity amplitudes are w0 plus the curl remainder, in     *)
(* W_(1 - kap) (Lemma 7.7); class equality on the labels and the envelope   *)
(* truncation for sums and exponents.                                       *)
(* ========================================================================= *)

let NS_PF_SI_CNJ_CCROSS = prove
 (`!(n:real^3) (t:num->complex) i.
     (!j. cnj(t j) = t j) ==> cnj(ns_ccross n t i) = ns_ccross n t i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ccross] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_SUB; CNJ_MUL; CNJ_CX]);;


let NS_PF_SI_CNJ_CDOT = prove
 (`!(n:real^3) (t:num->complex).
     (!j. cnj(t j) = t j) ==> cnj(ns_cdot n t) = ns_cdot n t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cdot] THEN
  SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG] THEN ASM_REWRITE_TAC[CNJ_MUL; CNJ_CX]);;


let NS_PF_SI_CNJ_CMATV = prove
 (`!(M:real^3^3) (t:num->complex) i.
     (!j. cnj(t j) = t j) ==> cnj(ns_cmatv M t i) = ns_cmatv M t i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cmatv] THEN
  SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG] THEN ASM_REWRITE_TAC[CNJ_MUL; CNJ_CX]);;


let NS_PF_SI_CURLPOT_NEG = prove
 (`!kk (n:real^3) (t:num->complex) i.
     (!j. cnj(t j) = t j) ==> ns_curlpot (--kk) n t i = cnj(ns_curlpot kk n t i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curlpot; CNJ_DIV; CNJ_MUL; CNJ_II; CNJ_CX] THEN
  ASM_SIMP_TAC[NS_PF_SI_CNJ_CCROSS] THEN
  REWRITE_TAC[REAL_MUL_LNEG; CX_NEG; complex_div; COMPLEX_INV_NEG] THEN
  CONV_TAC COMPLEX_RING);;


let NS_PF_SI_W0_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) th lab (m:int) i p.
     cnj(ns_pf_cov_w0 c g th lab m i p) = ns_pf_cov_w0 c g th lab m i p /\
     ns_pf_cov_w0 c g th lab (--m) i p = ns_pf_cov_w0 c g th lab m i p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_w0] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
    SUBGOAL_THEN `(--m = &1 \/ --m = --(&1)) <=> (m = &1 \/ m = --(&1:int))` SUBST1_TAC THENL
     [INT_ARITH_TAC; REFL_TAC]]);;


let NS_PF_SI_GOOD_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
     ns_pf_cycle_good c g us w0
     ==> ns69_cyclable c g us w0 /\ ns_primary c g us w0 /\ ns_pf_cov_ucone c g us /\
         ?C c1 th. &0 < c1 /\ ns_pf_cov_hpulse c g us C c1 th /\
                   ns_covmat_ok c g (ns_pf_cov_H c g th) /\ w0 = ns_pf_cov_w0 c g th`,
  REWRITE_TAC[ns_pf_cycle_good; ns69_cyclable] THEN MESON_TAC[]);;


let NS_PF_SI_CTX_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns_pf_si_ctx0 c g us
     ==> ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g /\ 1 <= ns69g_n0 g /\
         6 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ &0 < us /\ &0 < ns69_h c /\ ns69_h c < &1 / &2 /\
         (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
                  ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
         (!lab. lab IN ns_labels c g
                ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\
                    ~(ns_lp c g us lab = &0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_si_ctx0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup; ns_slot_system] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN ASM_REAL_ARITH_TAC);;


(* The primary amplitudes at the harmonics +-1 are W_(1/2) cut.            *)
let NS_PF_SI_W0_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 m i.
     ns_pf_cycle_good c g us w0 /\ (m = &1 \/ m = --(&1)) /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. w0 lab m i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_GOOD_FACTS) THEN
  SUBGOAL_THEN `(\lab. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i) =
                (\lab. w0 lab (&1) i)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[NS_PF_SI_W0_FACTS];
    UNDISCH_TAC `ns_primary c g us w0` THEN REWRITE_TAC[ns_primary] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 MATCH_MP_TAC (K ALL_TAC)))) THEN ASM_REWRITE_TAC[]]);;


(* The primary potentials at +-1 and their curl remainders (Lemma 7.7).     *)
let NS_PF_SI_WPOT_PM1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 m.
     (m = &1 \/ m = --(&1))
     ==> !lab. ns_pf_si_wpot c g us w0 lab m =
               (\i p. ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m)
                                 (ns_lnorm c g us lab p) (\k. w0 lab m k p) i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM; ns_pf_si_wpot]);;


let NS_PF_SI_WPOT_CLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 m i.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ (m = &1 \/ m = --(&1)) /\
     1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. ns_pf_si_wpot c g us w0 lab m i) /\
         ns_wcls_cut c g (ns_lenv c g us) (&1 - ns_kap)
           (\lab. ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_si_wpot c g us w0 lab m) i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_PF_SI_WPOT_PM1 th]) THEN BETA_TAC THEN
  SUBGOAL_THEN `ns_pf_si_l77 c g us` MP_TAC THENL
   [ASM_MESON_TAC[ns_pf_si_ctx0]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_si_l77] THEN
  DISCH_THEN(MP_TAC o SPECL [`&1 / &2`; `m:int`;
     `\lab k p. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k p`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN INT_ARITH_TAC;
      REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_SI_W0_CUT THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1 /\ &1 / &2 + &1 / &2 - x = &1 - x`]]);;


let NS_PF_SI_CCROSS_CURLPOT = prove
 (`!kk (n:real^3) (t:num->complex) i.
     ~(kk = &0) /\ ~(n = vec 0) /\ ns_cdot n t = Cx(&0) /\ 1 <= i /\ i <= 3
     ==> ii * Cx kk * ns_ccross n (\k. ns_curlpot kk n t k) i = t i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((n:real^3) dot n = &0)` MP_TAC THENL [ASM_REWRITE_TAC[DOT_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `ns_cdot n t = Cx(&0)` THEN
  REWRITE_TAC[ns_cdot; DOT_3; VSUM_3; ns_ccross; ns_curlpot] THEN
  REWRITE_TAC[CX_MUL; CX_ADD; CX_POW; GSYM CX_INJ] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(kk = &0)` THEN REWRITE_TAC[GSYM CX_INJ] THEN
  SPEC_TAC(`Cx kk`,`K:complex`) THEN
  SPEC_TAC(`Cx((n:real^3)$1)`,`n1:complex`) THEN
  SPEC_TAC(`Cx((n:real^3)$2)`,`n2:complex`) THEN
  SPEC_TAC(`Cx((n:real^3)$3)`,`n3:complex`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_POW_2]) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD);;


let NS_PF_SI_CCROSS_ZERO = prove
 (`!(n:real^3) i. ns_ccross n (\j. Cx(&0)) i = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ccross] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL]);;


let NS_PF_SI_CURLPOT_ZERO = prove
 (`!kk (n:real^3) i. ns_curlpot kk n (\j. Cx(&0)) i = Cx(&0)`,
  REWRITE_TAC[ns_curlpot; NS_PF_SI_CCROSS_ZERO; COMPLEX_MUL_RZERO; complex_div; COMPLEX_MUL_LZERO]);;


let NS_PF_SI_CDOT_REAL = prove
 (`!(n:real^3) a b c (v:real^3).
     ns_cdot n (\j. Cx(a * b * c * v$j)) = Cx(a * b * c * (n dot v))`,
  REWRITE_TAC[ns_cdot; VSUM_3; DOT_3; GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN REAL_ARITH_TAC);;


let NS_PF_SI_CDOT_ZERO = prove
 (`!(n:real^3). ns_cdot n (\j. Cx(&0)) = Cx(&0)`,
  REWRITE_TAC[ns_cdot; VSUM_3; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]);;


(* The homogeneous pulses are normal to the phase normal on the pulse       *)
(* support of the primary amplitudes (Lemma 7.4 via the hpulse predicate).  *)
let NS_PF_SI_TH_NORMAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 th lab p.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us C c1 th /\ lab IN ns_labels c g /\
     p IN ns_cshell c /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
     ~(ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart p) = &0) /\
     ~(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab) = &0)
     ==> ns_lnorm c g us lab p dot th lab p = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum` o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a ==> b) ==> c`) THEN CONJ_TAC THENL
   [ALL_TAC; SIMP_TAC[]] THEN
  UNDISCH_TAC `ns69_setup c g us` THEN
  REWRITE_TAC[ns69_setup; ns_geo_base; ns_slow_partition; ns_slot_system] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_LS_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) / ns_Ls c g lab - &1 / &2) < &1 / &3`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `abs(x - &1 / &2) < &1 / &3 <=> &1 / &6 < x /\ x < &5 / &6`] THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    ASM_REWRITE_TAC[ns_Ecl; ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[];
    UNDISCH_TAC `~(ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart(p:real^(3,2)finite_sum)) = &0)` THEN
    REWRITE_TAC[ns_lcut; ns_lband; ns_lbox; REAL_ENTIRE; DE_MORGAN_THM] THEN ASM_MESON_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;


(* The primary amplitudes are normal to the phase normal (7.13), (7.24).   *)
let NS_PF_SI_W0_NORMAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 lab m p.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ lab IN ns_labels c g
     ==> ns_cdot (ns_lnorm c g us lab p) (\j. w0 lab m j p) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_si_ctx0 c g us`) THEN REWRITE_TAC[ns_pf_si_ctx0] THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP NS_PF_SI_GOOD_FACTS (ASSUME `ns_pf_cycle_good c g us w0`)) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_pf_cov_w0] THEN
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
  MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`] THEN ASM_REWRITE_TAC[]);;


(* The velocity amplitude of the primary potentials: w0 plus the curl       *)
(* remainder (7.38), at the labels and the harmonics +-1.                   *)
let NS_PF_SI_VAMP_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 lab m i p.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ lab IN ns_labels c g /\
     (m = &1 \/ m = --(&1)) /\ 1 <= i /\ i <= 3
     ==> ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i p =
         w0 lab m i p + ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_si_wpot c g us w0 lab m) i p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  MP_TAC(MATCH_MP NS_PF_SI_GOOD_FACTS (ASSUME `ns_pf_cycle_good c g us w0`)) THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[ns_vamp; GSYM ns_lnorm; ETA_AX] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_PF_SI_WPOT_PM1 th]) THEN BETA_TAC THEN
  ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!j. ns_pf_cov_w0 c g th lab m j p = Cx(&0)`
      (fun th -> REWRITE_TAC[th; NS_PF_SI_CURLPOT_ZERO; NS_PF_SI_CCROSS_ZERO;
                             COMPLEX_MUL_RZERO]) THEN
    ASM_REWRITE_TAC[ns_pf_cov_w0]] THEN
  MP_TAC(ISPECL [`ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m`; `ns_lnorm c g us lab p`;
                 `\j. ns_pf_cov_w0 c g th lab m j p`;
                 `i:num`] NS_PF_SI_CCROSS_CURLPOT) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_COV_KFREQ_GE) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[int_neg_th; int_of_num_th] THEN
      REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o AP_TERM `\v:real^3. v$2`) THEN
    REWRITE_TAC[ns_lnorm; ns_pnormal; VECTOR_3; VEC_COMPONENT; real_div; REAL_ENTIRE; REAL_INV_EQ_0] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
    REWRITE_TAC[ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_SI_W0_NORMAL THEN ASM_REWRITE_TAC[ETA_AX]]);;


let NS_PF_SI_VAMP_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 lab m i p.
     ~(m = &1 \/ m = --(&1))
     ==> ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i p = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_pf_si_wpot c g us w0 lab m = (\k:num p:real^(3,2)finite_sum. Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; ns_pf_si_wpot]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_vamp; ETA_AX; NS_PF_SI_CCROSS_ZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID] THEN
  MATCH_MP_TAC NS_PF_COVCLASS_CURLREM_ZERO THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; PARTIAL_DERIVATIVE_CONST]);;


(* The velocity amplitudes at +-1, as families on the labels.              *)
let NS_PF_SI_VAMP_FAM = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 m i.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ (m = &1 \/ m = --(&1)) /\
     1 <= i /\ i <= 3
     ==> (!lab. lab IN ns_labels c g
                ==> (\lab. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i) lab =
                    (\lab p. w0 lab m i p +
                             ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_si_wpot c g us w0 lab m) i p) lab) /\
         (!lab. lab IN ns_labels c g
                ==> (\lab p. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i p - w0 lab m i p) lab =
                    (\lab. ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_si_wpot c g us w0 lab m) i) lab)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[AND_FORALL_THM; TAUT `(p ==> a) /\ (p ==> b) <=> p ==> a /\ b`] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  SUBGOAL_THEN
   `!p. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i p =
        w0 lab m i p + ns_curlrem (ns69_h c) (ns_lband lab) (ns_pf_si_wpot c g us w0 lab m) i p`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_SI_VAMP_EQ THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`]]);;


let NS_PF_SI_WB_EQ = prove
 (`!(s:A->real^M->bool) E S lg w alpha (a:A->real^M->real^N) a'.
     (!g x. x IN s g ==> a g = a' g)
     ==> (ns_wbound s E S lg w alpha a <=> ns_wbound s E S lg w alpha a')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wbound] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `e:num`)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `e:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:A`; `x:real^M`]) THEN ASM_SIMP_TAC[]);;


let NS_PF_SI_WCLS_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) a'.
     (!lab. lab IN ns_labels c g ==> a lab = a' lab)
     ==> (ns_wcls c g P alpha a <=> ns_wcls c g P alpha a')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wcls] THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_SI_WB_EQ THEN SIMP_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;


let NS_PF_SI_WCLS_CUT_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) a'.
     (!lab. lab IN ns_labels c g ==> a lab = a' lab)
     ==> (ns_wcls_cut c g P alpha a <=> ns_wcls_cut c g P alpha a')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_PF_SI_WCLS_EQ th]) THEN
  AP_TERM_TAC THEN BINOP_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN ASM_SIMP_TAC[]);;


let NS_PF_SI_WCLS_ADD_L = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns_pf_si_ctx0 c g us /\
     ns_wcls c g (ns_lenv c g us) alpha a /\ ns_wcls c g (ns_lenv c g us) alpha b
     ==> ns_wcls c g (ns_lenv c g us) alpha (\lab p. a lab p + b lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] NS_PF_CORE_PTR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "w") (K ALL_TAC))) THEN
  USE_THEN "w" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC NS_PF_CORE_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "w" (fun th -> ASM_REWRITE_TAC[th]));;


let NS_PF_SI_WCLS_ALPHA_L = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns_pf_si_ctx0 c g us /\ beta <= alpha /\ ns_wcls c g (ns_lenv c g us) alpha a
     ==> ns_wcls c g (ns_lenv c g us) beta a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] NS_PF_CORE_PTR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "w") (K ALL_TAC))) THEN
  USE_THEN "w" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC NS_PF_CORE_WCLS_ALPHA THEN EXISTS_TAC `alpha:real` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "w" (fun th -> ASM_REWRITE_TAC[th]));;

print_string "NS_PF_SI_PRE_E3_LOADED\n";;

(* Fragment e4: the wave classes of the pre-state. *)


(* The potentials are zero off the harmonics +-1.                           *)
let NS_PF_SI_PRE_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 pr m.
     ~(m IN ns_pf_si_hs)
     ==> !lab i. ns_pf_si_wpot c g us w0 lab m i = (\p. Cx(&0)) /\
                 ns_pf_si_wpr0 c g pr lab m = (\p. Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_SI_HS_FACTS; DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; ns_pf_si_wpot; ns_pf_si_wpr0]);;


let NS_PF_SI_PRE_WPOT = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0
     ==> !m i. m IN ns_pf_si_hs /\ 1 <= i /\ i <= 3
               ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. ns_pf_si_wpot c g us w0 lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = &1 \/ m = --(&1:int)` THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `m:int`; `i:num`] NS_PF_SI_WPOT_CLS) THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `(\lab. ns_pf_si_wpot c g us w0 lab m i) = (\lab p. vec 0:complex)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM; ns_pf_si_wpot; COMPLEX_VEC_0];
      REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO]]]);;


let NS_PF_SI_PRE_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 pr.
     ns_pf_cycle_good c g us w0
     ==> !lab m i p. ns_pf_si_wpot c g us w0 lab (--m) i p = cnj(ns_pf_si_wpot c g us w0 lab m i p) /\
                     ns_pf_si_wpr0 c g pr lab (--m) p = cnj(ns_pf_si_wpr0 c g pr lab m p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cycle_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `c1:real`
   (X_CHOOSE_THEN `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3` STRIP_ASSUME_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_si_wpot] THEN
    SUBGOAL_THEN `(--m = &1 \/ --m = --(&1)) <=> (m = &1 \/ m = --(&1:int))` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN
    REWRITE_TAC[int_neg_th; REAL_MUL_RNEG; NS_PF_SI_W0_FACTS] THEN
    MATCH_MP_TAC NS_PF_SI_CURLPOT_NEG THEN REWRITE_TAC[NS_PF_SI_W0_FACTS];
    REWRITE_TAC[ns_pf_si_wpr0] THEN
    ASM_CASES_TAC `m = &1:int` THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[CNJ_CNJ] THEN
    ASM_CASES_TAC `m = --(&1):int` THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[CNJ_CNJ; INT_NEG_NEG] THEN
    SUBGOAL_THEN `~(--m = &1:int) /\ ~(--m = --(&1))` STRIP_ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ASM_REWRITE_TAC[CNJ_CX]]]);;


let NS_PF_SI_PRE_VAMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0
     ==> !m i. 1 <= i /\ i <= 3
               ==> ns_wcls c g (ns_lenv c g us) (&1 / &2)
                     (\lab. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i) /\
                   ns_wcls c g (ns_lenv c g us) (&17 / &25)
                     (\lab p. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i p - w0 lab m i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = &1 \/ m = --(&1:int)` THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `m:int`; `i:num`] NS_PF_SI_WPOT_CLS) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `m:int`; `i:num`] NS_PF_SI_W0_CUT) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `m:int`; `i:num`] NS_PF_SI_VAMP_FAM) THEN
    ASM_REWRITE_TAC[ns_wcls_cut] THEN
    DISCH_THEN(CONJUNCTS_THEN (fun th -> REWRITE_TAC[MATCH_MP NS_PF_SI_WCLS_EQ th])) THEN
    STRIP_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SI_WCLS_ADD_L THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_PF_SI_WCLS_ALPHA_L THEN EXISTS_TAC `&1 - ns_kap` THEN
      ASM_REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_PF_SI_WCLS_ALPHA_L THEN EXISTS_TAC `&1 - ns_kap` THEN
      ASM_REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_primary c g us w0` MP_TAC THENL
     [ASM_MESON_TAC[NS_PF_SI_GOOD_FACTS]; ALL_TAC] THEN
    REWRITE_TAC[ns_primary] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\lab. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i) = (\lab p. vec 0:complex) /\
      (\lab p. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i p -
               (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p) =
      (\lab p. vec 0:complex)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN
      SUBGOAL_THEN `!lab p. (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p =
                            Cx(&0)` (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`; `i:num`]) THEN
        ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[FUN_EQ_THM]];
        ASM_SIMP_TAC[NS_PF_SI_VAMP_ZERO; COMPLEX_SUB_REFL; GSYM COMPLEX_VEC_0]];
      ALL_TAC] THEN
    REWRITE_TAC[REWRITE_RULE[ns_wcls_cut] NS_PF_CORE_WCLS_CUT_ZERO]]);;

print_string "NS_PF_SI_PRE_E4_LOADED\n";;

(* Fragment e5: regularity of the pre-state with zero pressure coefficients *)
(* and the covariance class M_1 of the primary waves.                       *)


(* The pre-state with zero pressures and zero mean fields is regular.       *)
let NS_PF_SI_PRE_REGULAR0 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0
     ==> ns_st_regular c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                       (\lab m p. Cx(&0)) (\p. vec 0) (\p. vec 0) (\p. vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  REWRITE_TAC[ns_st_regular; NS_PF_SI_HS_FACTS; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_REWRITE_TAC[REAL_POS] THEN
    MP_TAC(SPEC_ALL NS_PF_SI_PRE_WPOT) THEN ASM_SIMP_TAC[NS_PF_SI_HS_FACTS];
    REWRITE_TAC[ETA_AX; GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO];
    GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[SMOOTH_MAP_ON_CONST]]);;


let NS_PF_SI_PRE_VAMP_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0
     ==> !m k. m IN ns_pf_si_hs /\ 1 <= k /\ k <= 3
               ==> ns_wcls_cut c g (ns_pf_core_ptr c g (ns_lenv c g us)) (&1 / &2)
                     (\lab. ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] (INST_TYPE [`:2`,`:N`] NS_PF_CORE_PTR)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "w") (LABEL_TAC "cut"))) THEN
  MATCH_MP_TAC NS_PF_VAMP_CUT THEN
  MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "w" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_REWRITE_TAC[REAL_POS] THEN MP_TAC(SPEC_ALL NS_PF_SI_PRE_WPOT) THEN ASM_SIMP_TAC[];
    MP_TAC(SPEC_ALL NS_PF_SI_PRE_VAMP) THEN ASM_SIMP_TAC[]]);;


let NS_PF_SI_PRE_COV = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 i j.
     ns_pf_si_ctx0 c g us /\ ns_pf_cycle_good c g us w0 /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> ns_mcls c (ns69g_n0 g) (&1)
           (\n. ns_st_cov c g us ns_pf_si_hs (ns_pf_si_wpot c g us w0)
                          (\p:real^(3,2)finite_sum. vec 0:real^1) (\p:real^(3,2)finite_sum. vec 0:real^1) n i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SI_CTX_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] (INST_TYPE [`:2`,`:N`] NS_PF_CORE_PTR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL NS_PF_SI_PRE_VAMP_CUT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_core_ptr c g (ns_lenv c g us)`;
                 `ns_pf_si_hs`; `&1 / &2`; `&1 / &2`;
                 `\lab (m:int). ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m i`;
                 `\lab (m:int). ns_vamp c g us (ns_pf_si_wpot c g us w0) lab m j`]
    NS_PF_COVCLASS_BILINEAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ETA_AX] THEN REWRITE_TAC[NS_PF_SI_HS_FACTS]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1`] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC NS_PF_COVCLASS_MCLS_EQ THEN EXISTS_TAC (rand(concl th)) THEN
                       ASM_REWRITE_TAC[th]) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_si_hs`; `ns_pf_si_wpot c g us w0`;
                `\lab:num#(int#int#int)#bool (m:int) (p:real^(3,2)finite_sum). Cx(&0)`;
                `\p:real^(3,2)finite_sum. vec 0:real^1`; `\p:real^(3,2)finite_sum. vec 0:real^1`;
                `\p:real^(3,2)finite_sum. vec 0:real^1`; `n:num`; `p:real^(3,2)finite_sum`;
                `i:num`; `j:num`] NS_PF_STATE_COV_IDENTITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_SI_HS_FACTS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SI_PRE_REGULAR0 THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC_ALL NS_PF_SI_PRE_CNJ) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

print_string "NS_PF_SI_PRE_E5_LOADED\n";;

