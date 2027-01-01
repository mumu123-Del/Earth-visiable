(* ========================================================================= *)
(* Unit ns_pf_step1: Step 1 of the correction cycle (paper Proposition 9.6, *)
(* Step 1: cancel the supported harmonics), NS_PF_STEP_1, on top of the     *)
(* cycle core ns_pf_cycle_core.ml.                                           *)
(*                                                                           *)
(* Parts shared with the cycle initialization ns_pf_step_init:              *)
(*   ns_pf_s1_resupd.ml  the residual after a wave update (RES_UPDATE);     *)
(*   ns_pf_s1_rnew.ml    P9.1 pairs, new waves, the remainder clause R_NEW, *)
(*                       F1 / F2 in flat form.                               *)
(* This unit: class calculus for the label envelope, the new wave clauses,  *)
(* the new residual amplitudes, the covariance change, the mean residuals,  *)
(* defects and pressure of the new state, the increments and the assembly. *)
(* ========================================================================= *)

needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_state_covid.ml";;
needs "src/ns_pf_state_res.ml";;
needs "src/ns_pf_covclass.ml";;
needs "src/ns_pf_radial.ml";;
needs "src/ns_pf_rankupd_views.ml";;
needs "src/ns_pf_meanc_rows.ml";;
needs "src/ns_pf_mean_update.ml";;
needs "src/ns_pf_s1_resupd.ml";;
needs "src/ns_pf_s1_rnew.ml";;

prioritize_real();;

type_invention_error := true;;

print_string "NS_PF_S1_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f10: class calculus for the label envelope (monotonicity, sums,  *)
(* real multiples), additivity of the velocity amplitudes, the wave clauses  *)
(* of the new state (NS_PF_S1_NEW_WAVE_CLAUSES) and the classes and          *)
(* conjugate symmetry of the new residual amplitudes fN.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Wave classes for the envelope of the labels (lenv), via the truncation    *)
(* ns_pf_core_ptr of the core: monotonicity, sums and scalar multiples.      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_WCLS_CMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha k (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     ns_wcls c g P alpha a
     ==> ns_wcls c g P alpha (\lab p. k % a lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "wa")))))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
    NS_PF_CORE_WDOM_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `alpha = alpha + &0` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_CMUL THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  EXISTS_TAC `abs k` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN REPEAT CONJ_TAC THEN
      FIRST [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
             ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET];
             ASM_MESON_TAC[]];
      REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o
      check (fun th -> is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
                        is_imp(snd(strip_forall(concl th))))) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    REWRITE_TAC[RPOW_0; REAL_MUL_RID; REAL_LE_REFL];
    ASM_REWRITE_TAC[]]);;

let NS_PF_S1_WCLS_CUT_CMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha k (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g P alpha (\lab p. k % a lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_WCLS_CMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o
         SPEC `lab:num#(int#int#int)#bool` o check (fun th -> is_forall(concl th) &&
           is_imp(snd(dest_forall(concl th))) &&
           lhand(snd(dest_forall(concl th))) = `lab IN ns_labels c g`))) THEN
  REWRITE_TAC[ns_zper; ns_cdesc] THEN REPEAT STRIP_TAC THEN
  FIRST [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
         ASM_SIMP_TAC[VECTOR_MUL_RZERO];
         ASM_MESON_TAC[VECTOR_MUL_RZERO]]);;

(* The same for the label envelope (positive and at most 1 on the labels).  *)
let NS_PF_S1_WCLS_ALPHA_LENV = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     beta <= alpha /\ ns_wcls c g (ns_lenv c g us) alpha a
     ==> ns_wcls c g (ns_lenv c g us) beta a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] NS_PF_CORE_PTR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "w") (K ALL_TAC))) THEN
  USE_THEN "w" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC NS_PF_CORE_WCLS_ALPHA THEN EXISTS_TAC `alpha:real` THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "w" (fun th -> ASM_REWRITE_TAC[th]));;

let NS_PF_S1_WCLS_ADD_LENV = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_wcls c g (ns_lenv c g us) alpha a /\ ns_wcls c g (ns_lenv c g us) alpha b
     ==> ns_wcls c g (ns_lenv c g us) alpha (\lab p. a lab p + b lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] NS_PF_CORE_PTR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "w") (K ALL_TAC))) THEN
  USE_THEN "w" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC NS_PF_CORE_WCLS_ADD THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "w" (fun th -> ASM_REWRITE_TAC[th]));;

let NS_PF_S1_WCUT_CMUL_LENV = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha k (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_wcls_cut c g (ns_lenv c g us) alpha a
     ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab p. k % a lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] NS_PF_CORE_PTR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cut"))) THEN
  USE_THEN "cut" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC NS_PF_S1_WCLS_CUT_CMUL THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "cut" (fun th -> ASM_REWRITE_TAC[th]));;

(* A sum of a class-1 cut family and one of class at least 1.               *)
let NS_PF_S1_WCUT_ADD_GE = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha beta gamma
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     gamma <= alpha /\ gamma <= beta /\
     ns_wcls_cut c g (ns_lenv c g us) alpha a /\ ns_wcls_cut c g (ns_lenv c g us) beta b
     ==> ns_wcls_cut c g (ns_lenv c g us) gamma (\lab p. a lab p + b lab p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ADD_LENV THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN ASM_MESON_TAC[]);;

let NS_PF_S1_WCLS_ADD_GE = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha beta gamma
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     gamma <= alpha /\ gamma <= beta /\
     ns_wcls c g (ns_lenv c g us) alpha a /\ ns_wcls c g (ns_lenv c g us) beta b
     ==> ns_wcls c g (ns_lenv c g us) gamma (\lab p. a lab p + b lab p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S1_WCLS_ADD_LENV THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_S1_WCLS_ALPHA_LENV THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Velocity amplitudes are additive in the potentials where both are smooth. *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_VAMP_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) w2
    lab (m:int) i s (p:real^(3,2)finite_sum).
     open s /\ p IN s /\
     (!k. 1 <= k /\ k <= 3 ==> smooth_map_on s (w1 lab m k) /\ smooth_map_on s (w2 lab m k))
     ==> ns_vamp c g us (\lab m k p. w1 lab m k p + w2 lab m k p) lab m i p =
         ns_vamp c g us w1 lab m i p + ns_vamp c g us w2 lab m i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_cop_r (ns69_h c) (ns_lband lab)
              (\p. (w1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (m:int) k p +
                   (w2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k p) p =
            ns_cop_r (ns69_h c) (ns_lband lab) (w1 lab m k) p + ns_cop_r (ns69_h c) (ns_lband lab) (w2 lab m k) p /\
            ns_cop_z (ns69_h c) (ns_lband lab) (\p. w1 lab m k p + w2 lab m k p) p =
            ns_cop_z (ns69_h c) (ns_lband lab) (w1 lab m k) p + ns_cop_z (ns69_h c) (ns_lband lab) (w2 lab m k) p`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `s:real^(3,2)finite_sum->bool`;
                   `(w1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                   `(w2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                   `\p:real^(3,2)finite_sum. (w1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k p + w2 lab m k p`;
                   `p:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_vamp; ns_ccross; ns_curlrem] THEN
  ASM_SIMP_TAC[ARITH] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING);;

(* The amplitudes of a harmonic whose potentials vanish.                    *)
let NS_PF_S1_VAMP_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us (w:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    lab (m:int) i p.
     (!k. w lab m k = (\p. Cx(&0))) ==> ns_vamp c g us w lab m i p = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ns_vamp; ns_ccross; ns_curlrem; ns_cop_r; ns_cop_z; ns_tdir] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; PARTIAL_DERIVATIVE_CONST] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; VECTOR_MUL_RZERO; VECTOR_ADD_RID; VECTOR_NEG_0;
              VECTOR_SUB_RZERO; COMPLEX_SUB_REFL] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO; VECTOR_ADD_RID; VECTOR_NEG_0; VECTOR_SUB_REFL] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL; COMPLEX_ADD_RID] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
  CONV_TAC COMPLEX_RING);;

let NS_PF_S1_CUT_SMOOTH_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g ==> smooth_map_on (ns_Edom c g lab) (a lab)`,
  REWRITE_TAC[ns_wcls_cut; ns_wcls] THEN MESON_TAC[]);;

let NS_PF_S1_WCLS_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha.
     ns_wcls c g P alpha (\lab (p:real^(3,2)finite_sum). vec 0:real^N)`,
  MESON_TAC[NS_PF_CORE_WCLS_CUT_ZERO; ns_wcls_cut]);;

(* The wave clauses of the new state of Step 1: harmonics Hs + H12, old plus *)
(* new potentials and pressures.                                             *)
let NS_PF_S1_NEW_WAVE_CLAUSES = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (Hs:int->bool) H12
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     &17 / &25 <= alpha /\ &1 / &2 <= alpha /\
     FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
     FINITE H12 /\ ~(&0 IN H12) /\ (!m. m IN H12 ==> --m IN H12) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. wpot lab m i)) /\
     (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. wpr lab m)) /\
     (!lab m i p. wpot lab (--m) i p = cnj(wpot lab m i p) /\ wpr lab (--m) p = cnj(wpr lab m p)) /\
     (!m. ~(m IN Hs) ==> !lab i. wpot lab m i = (\p. Cx(&0)) /\ wpr lab m = (\p. Cx(&0))) /\
     (!m i. 1 <= i /\ i <= 3
            ==> ns_wcls c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
                ns_wcls c g (ns_lenv c g us) (&17 / &25) (\lab p. ns_vamp c g us wpot lab m i p - w0 lab m i p)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. np lab m i)) /\
     (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. npr lab m)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us np lab m i)) /\
     (!m. ~(m IN Hs) ==> !lab i. np lab m i = (\p. Cx(&0)) /\ npr lab m = (\p. Cx(&0))) /\
     (!lab m i p. np lab (--m) i p = cnj(np lab m i p)) /\
     (!lab m p. npr lab (--m) p = cnj(npr lab m p))
     ==> let Hs' = Hs UNION H12
         and wpot' = (\lab m i p. wpot lab m i p + np lab m i p)
         and wpr' = (\lab m p. wpr lab m p + npr lab m p) in
         FINITE Hs' /\ ~(&0 IN Hs') /\ (!m. m IN Hs' ==> --m IN Hs') /\
         (!m i. m IN Hs' /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. wpot' lab m i)) /\
         (!m. m IN Hs' ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. wpr' lab m)) /\
         (!lab m i p. wpot' lab (--m) i p = cnj(wpot' lab m i p) /\ wpr' lab (--m) p = cnj(wpr' lab m p)) /\
         (!m. ~(m IN Hs') ==> !lab i. wpot' lab m i = (\p. Cx(&0)) /\ wpr' lab m = (\p. Cx(&0))) /\
         (!m i. 1 <= i /\ i <= 3
                ==> ns_wcls c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot' lab m i) /\
                    ns_wcls c g (ns_lenv c g us) (&17 / &25)
                      (\lab p. ns_vamp c g us wpot' lab m i p - w0 lab m i p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wpot") (CONJUNCTS_THEN2 (LABEL_TAC "wpr")
   (CONJUNCTS_THEN2 (LABEL_TAC "cnj") (CONJUNCTS_THEN2 (LABEL_TAC "z")
   (CONJUNCTS_THEN2 (LABEL_TAC "vamp") (CONJUNCTS_THEN2 (LABEL_TAC "np")
   (CONJUNCTS_THEN2 (LABEL_TAC "npr") (CONJUNCTS_THEN2 (LABEL_TAC "vnp")
   (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC "ncnj") (LABEL_TAC "nrcnj"))))))))))))))))))))))) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_UNION] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION];
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    (* potentials *)
    MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `(m:int) IN Hs` THENL
     [MATCH_MP_TAC NS_PF_S1_WCUT_ADD_GE THEN
      MAP_EVERY EXISTS_TAC [`&1`; `alpha + &1 / &2`] THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      USE_THEN "z" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
      USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[COMPLEX_ADD_LID; GSYM COMPLEX_VEC_0; VECTOR_ADD_LID] THEN
      REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO]];
    (* pressures *)
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(m:int) IN Hs` THENL
     [MATCH_MP_TAC NS_PF_S1_WCUT_ADD_GE THEN
      MAP_EVERY EXISTS_TAC [`&1`; `alpha + &1 / &2`] THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      USE_THEN "z" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
      USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[COMPLEX_ADD_LID; GSYM COMPLEX_VEC_0; VECTOR_ADD_LID] THEN
      REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO]];
    (* conjugate symmetry *)
    ASM_REWRITE_TAC[CNJ_ADD];
    (* zero off the harmonics *)
    X_GEN_TAC `m:int` THEN REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
    USE_THEN "z" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
    USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[COMPLEX_ADD_LID];
    ALL_TAC] THEN
  (* the velocity amplitudes *)
  MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab
            ==> ns_vamp c g us (\lab m i p. wpot lab m i p + np lab m i p) lab m i p =
                ns_vamp c g us wpot lab m i p + ns_vamp c g us np lab m i p`
  (LABEL_TAC "add") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S1_VAMP_ADD THEN
    EXISTS_TAC `ns_Edom c g lab` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(m:int) IN Hs` THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `&1`;
                       `\lab:num#(int#int#int)#bool.
                          (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                       `lab:num#(int#int#int)#bool`] NS_PF_S1_CUT_SMOOTH_EDOM);
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha + &1 / &2`;
                       `\lab:num#(int#int#int)#bool.
                          (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                       `lab:num#(int#int#int)#bool`] NS_PF_S1_CUT_SMOOTH_EDOM)] THEN
      ASM_SIMP_TAC[];
      USE_THEN "z" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
      USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wcls c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us np lab m i)` ASSUME_TAC THENL
   [ASM_CASES_TAC `(m:int) IN Hs` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(\lab. ns_vamp c g us np lab m i) =
                  (\lab:num#(int#int#int)#bool. \p:real^(3,2)finite_sum. vec 0:real^2)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0] THEN REPEAT GEN_TAC THEN
      MATCH_MP_TAC NS_PF_S1_VAMP_ZERO THEN
      USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN SIMP_TAC[];
      REWRITE_TAC[NS_PF_S1_WCLS_ZERO]];
    ALL_TAC] THEN
  USE_THEN "vamp" (MP_TAC o C MP (CONJ (ASSUME `1 <= i`) (ASSUME `i <= 3`)) o SPECL [`m:int`; `i:num`]) THEN
  STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_S1_WCLS_EDOM THENL
   [EXISTS_TAC `\lab p. ns_vamp c g us wpot lab m i p + ns_vamp c g us np lab m i p` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_S1_WCLS_ADD_GE THEN MAP_EVERY EXISTS_TAC [`&1 / &2`; `alpha:real`] THEN
      REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    EXISTS_TAC `\lab p. (ns_vamp c g us wpot lab m i p - w0 lab m i p) + ns_vamp c g us np lab m i p` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC NS_PF_S1_WCLS_ADD_GE THEN MAP_EVERY EXISTS_TAC [`&17 / &25`; `alpha:real`] THEN
      REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Classes and conjugate symmetry of the new residual amplitudes fN.         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_RS_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha beta (H0:int->bool)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) i.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     beta <= alpha /\ (m IN H0 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab m i))
     ==> ns_wcls_cut c g (ns_lenv c g us) beta (\lab. ns_pf_s1_rs H0 f lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_s1_rs] THEN
  ASM_CASES_TAC `(m:int) IN H0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN
    EXISTS_TAC `alpha:real` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO]]);;

let NS_PF_S1_RS_CNJ = prove
 (`!(H0:int->bool) (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     (!m. m IN H0 ==> --m IN H0) /\ (!lab m i p. f lab (--m) i p = cnj(f lab m i p))
     ==> !lab m i p. ns_pf_s1_rs H0 f lab (--m) i p = cnj(ns_pf_s1_rs H0 f lab m i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_rs] THEN
  SUBGOAL_THEN `--(m:int) IN H0 <=> m IN H0` SUBST1_TAC THENL
   [ASM_MESON_TAC[INT_NEG_NEG]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_CX]);;

let NS_PF_S1_FN_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us bw an ao as am (Hs:int->bool)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     bw <= an /\ bw <= ao /\ bw <= as /\ bw <= am /\
     (!k i. k IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) an (\lab. ns_pf_s1_nf Hs FP lab k i)) /\
     (!k. ~(k IN Hs) ==> !lab i. ns_pf_s1_nf Hs FP lab k i = (\p. Cx(&0))) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) ao (\lab. fo lab m i)) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) as (\lab. fs lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) am (\lab. fm lab m i))
     ==> !m i. 1 <= i /\ i <= 3
               ==> ns_wcls_cut c g (ns_lenv c g us) bw (\lab. ns_pf_s1_fN Hs FP fo fs fm lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_s1_fN] THEN
  REPEAT(MATCH_MP_TAC NS_PF_CORE_WCUT_ADD_LENV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THENL
   [ASM_CASES_TAC `(m:int) IN Hs` THENL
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

let NS_PF_S1_FN_CNJ = prove
 (`!(Hs:int->bool) (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm.
     (!m. m IN Hs ==> --m IN Hs) /\ (!m. m IN ns_pf_s1_H12 Hs ==> --m IN ns_pf_s1_H12 Hs) /\
     (!lab k i p. ns_pf_s1_nf Hs FP lab (--k) i p = cnj(ns_pf_s1_nf Hs FP lab k i p)) /\
     (!lab m i p. fo lab (--m) i p = cnj(fo lab m i p)) /\
     (!lab m i p. fs lab (--m) i p = cnj(fs lab m i p)) /\
     (!lab m i p. fm lab (--m) i p = cnj(fm lab m i p))
     ==> !lab m i p. ns_pf_s1_fN Hs FP fo fs fm lab (--m) i p = cnj(ns_pf_s1_fN Hs FP fo fs fm lab m i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_fN] THEN
  MP_TAC(ISPECL [`ns_pf_s1_H12 Hs`; `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_S1_RS_CNJ) THEN
  MP_TAC(ISPECL [`ns_pf_s1_H12 Hs`; `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_S1_RS_CNJ) THEN
  MP_TAC(ISPECL [`Hs:int->bool`; `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_S1_RS_CNJ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX]);;

print_string "NS_PF_S1_F10_LOADED\n";;

(* ========================================================================= *)
(* Fragment f11: the covariance change of the wave update.  The covariance   *)
(* identity as a label-sum bilinear form of the velocity amplitudes          *)
(* (NS_PF_S1_COV_BIL, with the class of such forms NS_PF_S1_BIL_CLASS from   *)
(* NS_PF_COVCLASS_BILINEAR); the new covariance is the old one plus         *)
(* the cross and self forms (NS_PF_S1_COV_CHANGE), of class B + 1/2         *)
(* (NS_PF_S1_DW_CLASS).  The three rows of Proposition 8.1 under a change    *)
(* of the covariance and of the mean pressure view (NS_PF_S1_ROWTH_W,        *)
(* ROWZ_W, ROWR_W) and the classes of the row changes (NS_PF_S1_DROWS_CLASS: *)
(* the chart operator D_r costs kappa).                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The label-sum bilinear forms of the covariance identity.                  *)
(* ------------------------------------------------------------------------- *)

let ns_pf_s1_la = new_definition
 `ns_pf_s1_la (c:ns69ctx) (g:ns69geo) n (p:real^(3,2)finite_sum) =
    ns_labs_at c g (ns_cpoint (ns69_h c) n p (&0)) (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))`;;

let ns_pf_s1_lp = new_definition
 `ns_pf_s1_lp (c:ns69ctx) n (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
            (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))`;;

let ns_pf_s1_bil = new_definition
 `ns_pf_s1_bil (c:ns69ctx) (g:ns69geo) n (Hs:int->bool)
     (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) b (p:real^(3,2)finite_sum) =
    lift(sum (ns_pf_s1_la c g n p)
             (\lab. (ns_bQ n rpow ns_aexp (ns69_h c) * ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))) pow 2 *
                    sum Hs (\m. Re(a lab m (ns_pf_s1_lp c n lab p) * cnj(b lab m (ns_pf_s1_lp c n lab p))))))`;;

let NS_PF_S1_BIL_EXPAND = prove
 (`!(c:ns69ctx) (g:ns69geo) n (Hs:int->bool)
    (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) b a1 a2 b1 b2 (p:real^(3,2)finite_sum).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\
     (!lab m. lab IN ns_pf_s1_la c g n p /\ m IN Hs
              ==> a lab m (ns_pf_s1_lp c n lab p) = a1 lab m (ns_pf_s1_lp c n lab p) + a2 lab m (ns_pf_s1_lp c n lab p) /\
                  b lab m (ns_pf_s1_lp c n lab p) = b1 lab m (ns_pf_s1_lp c n lab p) + b2 lab m (ns_pf_s1_lp c n lab p))
     ==> ns_pf_s1_bil c g n Hs a b p =
         ns_pf_s1_bil c g n Hs a1 b1 p + ns_pf_s1_bil c g n Hs a1 b2 p +
         ns_pf_s1_bil c g n Hs a2 b1 p + ns_pf_s1_bil c g n Hs a2 b2 p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ns_pf_s1_la c g n p)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_s1_la] THEN MATCH_MP_TAC NS_PF_CORE_LABS_AT_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_s1_bil; GSYM LIFT_ADD] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[CNJ_ADD; COMPLEX_ADD_LDISTRIB; COMPLEX_ADD_RDISTRIB; RE_ADD] THEN
  REAL_ARITH_TAC);;

let NS_PF_S1_BIL_SUPERSET = prove
 (`!(c:ns69ctx) (g:ns69geo) n (Hs:int->bool) Hs'
    (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) b (p:real^(3,2)finite_sum).
     Hs SUBSET Hs' /\
     (!lab m. lab IN ns_pf_s1_la c g n p /\ m IN Hs' /\ ~(m IN Hs) ==> a lab m (ns_pf_s1_lp c n lab p) = Cx(&0))
     ==> ns_pf_s1_bil c g n Hs' a b p = ns_pf_s1_bil c g n Hs a b p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_s1_bil] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN BETA_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUM_SUPERSET THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO; RE_CX]);;

(* The covariance identity in the bilinear form.                            *)
let NS_PF_S1_COV_BIL = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p i j.
    ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    (!m. m IN Hs ==> --m IN Hs) /\
    (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c) /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
    ==> ns_st_cov c g us Hs wpot Psi vth n i j p =
        ns_pf_s1_bil c g n Hs (\lab m. ns_vamp c g us wpot lab m i) (\lab m. ns_vamp c g us wpot lab m j) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_COV_IDENTITY) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_pf_s1_bil; ns_pf_s1_la; ns_pf_s1_lp]);;

(* The class of a bilinear form of two cut families (from                   *)
(* NS_PF_COVCLASS_BILINEAR of ns_pf_covclass).                              *)
let NS_PF_S1_BIL_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha beta
    (a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) b.
     ns69_setup c g us /\ FINITE Hs /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. a lab m) /\
                      ns_wcls_cut c g (ns_lenv c g us) beta (\lab. b lab m))
     ==> ns_mcls c (ns69g_n0 g) (alpha + beta) (\n p. ns_pf_s1_bil c g n Hs a b p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] NS_PF_CORE_PTR)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cut"))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_core_ptr c g (ns_lenv c g us)`;
                 `Hs:int->bool`; `alpha:real`; `beta:real`;
                 `a:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `b:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`] NS_PF_COVCLASS_BILINEAR) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "cut" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ns_pf_s1_bil; ns_pf_s1_la; ns_pf_s1_lp]);;

(* The covariance of the state after the wave update: the old covariance    *)
(* plus the cross and self bilinear forms of the velocity amplitudes.       *)
let NS_PF_S1_COV_CHANGE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (pm0:real^(3,2)finite_sum->real^1) n p i j.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                   (\lab m q. wpr lab m q + npr lab m q) Psi vth pm0 /\
     Hs SUBSET Hs' /\
     (!m. m IN Hs ==> --m IN Hs) /\ (!m. m IN Hs' ==> --m IN Hs') /\
     (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     (!lab m k q. np lab (--m) k q = cnj(np lab m k q)) /\
     (!m. ~(m IN Hs) ==> !lab k. wpot lab m k = (\q. Cx(&0)) /\ np lab m k = (\q. Cx(&0))) /\
     (!lab m k. lab IN ns_labels c g /\ 1 <= k /\ k <= 3
                ==> smooth_map_on (ns_Edom c g lab) (wpot lab m k) /\
                    smooth_map_on (ns_Edom c g lab) (np lab m k)) /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c) /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> ns_st_cov c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q) Psi vth n i j p =
         ns_st_cov c g us Hs wpot Psi vth n i j p +
         ns_pf_s1_bil c g n Hs (\lab m. ns_vamp c g us wpot lab m i) (\lab m. ns_vamp c g us np lab m j) p +
         ns_pf_s1_bil c g n Hs (\lab m. ns_vamp c g us np lab m i) (\lab m. ns_vamp c g us wpot lab m j) p +
         ns_pf_s1_bil c g n Hs (\lab m. ns_vamp c g us np lab m i) (\lab m. ns_vamp c g us np lab m j) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP NS_PF_S1_REG_FACTS (CONJ (ASSUME `ns69_setup c g us`)
           (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`))) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs':int->bool`;
                 `\lab m k q. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q +
                              (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q`;
                 `\lab m q. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q +
                            (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm0:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`; `i:num`; `j:num`]
         NS_PF_S1_COV_BIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CNJ_ADD]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`; `i:num`; `j:num`]
         NS_PF_S1_COV_BIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  (* the label points lie in the label domains *)
  SUBGOAL_THEN `!lab. lab IN ns_pf_s1_la c g n p
                      ==> lab IN ns_labels c g /\ ns_pf_s1_lp c n lab p IN ns_Edom c g lab`
  (LABEL_TAC "pts") THENL
   [REWRITE_TAC[ns_pf_s1_la; ns_pf_s1_lp; ns_labs_at; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  (* amplitudes of the new potentials are sums *)
  SUBGOAL_THEN
   `!lab m k. lab IN ns_pf_s1_la c g n p
              ==> ns_vamp c g us (\lab m k q. wpot lab m k q + np lab m k q) lab m k (ns_pf_s1_lp c n lab p) =
                  ns_vamp c g us wpot lab m k (ns_pf_s1_lp c n lab p) +
                  ns_vamp c g us np lab m k (ns_pf_s1_lp c n lab p)`
  (LABEL_TAC "add") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o C MP (ASSUME `lab IN ns_pf_s1_la c g n p`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    STRIP_TAC THEN MATCH_MP_TAC NS_PF_S1_VAMP_ADD THEN
    EXISTS_TAC `ns_Edom c g lab` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM];
    ALL_TAC] THEN
  (* drop the new harmonics *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `Hs:int->bool`; `Hs':int->bool`;
                 `\lab m. ns_vamp c g us (\lab m k q. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q +
                                                     (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q) lab m i`;
                 `\lab m. ns_vamp c g us (\lab m k q. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q +
                                                     (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q) lab m j`;
                 `p:real^(3,2)finite_sum`] NS_PF_S1_BIL_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S1_VAMP_ZERO THEN
    GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int` o
      check (fun th -> is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
                       is_neg(lhand(snd(dest_forall(concl th)))))) THEN
    SIMP_TAC[COMPLEX_ADD_LID];
    DISCH_THEN SUBST1_TAC] THEN
  (* expand the bilinear form *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `Hs:int->bool`;
                 `\lab m. ns_vamp c g us (\lab m k q. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q +
                                                     (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q) lab m i`;
                 `\lab m. ns_vamp c g us (\lab m k q. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q +
                                                     (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q) lab m j`;
                 `\lab m. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                 `\lab m. ns_vamp c g us (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                 `\lab m. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m j`;
                 `\lab m. ns_vamp c g us (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m j`;
                 `p:real^(3,2)finite_sum`] NS_PF_S1_BIL_EXPAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[VECTOR_ADD_AC]);;

(* ------------------------------------------------------------------------- *)
(* The rows of Proposition 8.1 under a change of the covariance (the mean    *)
(* correction unchanged near the point).                                     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_COPS_LOCAL = prove
 (`!h n s (f:real^(3,2)finite_sum->real^N) f' p.
     open s /\ p IN s /\ (!q. q IN s ==> f' q = f q)
     ==> ns_cop_t h n f' p = ns_cop_t h n f p /\ ns_cop_r h n f' p = ns_cop_r h n f p /\
         ns_cop_z h n f' p = ns_cop_z h n f p /\ f' p = f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f':real^(3,2)finite_sum->real^N) p = partial_derivative i f p`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_cop_t; ns_cop_r; ns_cop_z; ns_tdir]);;

let NS_PF_S1_COP2_LOCAL = prove
 (`!h n s (f:real^(3,2)finite_sum->real^N) f' p.
     open s /\ p IN s /\ (!q. q IN s ==> f' q = f q)
     ==> ns_cop_r h n (ns_cop_r h n f') p = ns_cop_r h n (ns_cop_r h n f) p /\
         ns_cop_z h n (ns_cop_z h n f') p = ns_cop_z h n (ns_cop_z h n f) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q. q IN s ==> ns_cop_r h n (f':real^(3,2)finite_sum->real^N) q = ns_cop_r h n f q /\
                               ns_cop_z h n f' q = ns_cop_z h n f q` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; `f:real^(3,2)finite_sum->real^N`;
                   `f':real^(3,2)finite_sum->real^N`; `q:real^(3,2)finite_sum`] NS_PF_S1_COPS_LOCAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; `ns_cop_r h n (f:real^(3,2)finite_sum->real^N)`;
                   `ns_cop_r h n (f':real^(3,2)finite_sum->real^N)`; `p:real^(3,2)finite_sum`] NS_PF_S1_COPS_LOCAL);
    MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; `ns_cop_z h n (f:real^(3,2)finite_sum->real^N)`;
                   `ns_cop_z h n (f':real^(3,2)finite_sum->real^N)`; `p:real^(3,2)finite_sum`] NS_PF_S1_COPS_LOCAL)] THEN
  ASM_SIMP_TAC[]);;

let NS_PF_S1_ROW_ATOMS_TAC =
  SUBGOAL_THEN
   `smooth_map_on s (\q. lift((mc:real^(3,2)finite_sum->real^3) q$1)) /\
    smooth_map_on s (\q. lift((mc:real^(3,2)finite_sum->real^3) q$2)) /\
    smooth_map_on s (\q. lift((mc:real^(3,2)finite_sum->real^3) q$3)) /\
    smooth_map_on s (\q. lift((B0:real^(3,2)finite_sum->real^3) q$1)) /\
    smooth_map_on s (\q. lift((B0:real^(3,2)finite_sum->real^3) q$2)) /\
    smooth_map_on s (\q. lift((B0:real^(3,2)finite_sum->real^3) q$3)) /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> smooth_map_on s (\q. lift(drop((W:num->num->real^(3,2)finite_sum->real^1) i j q))))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH; LIFT_DROP; ETA_AX]; ALL_TAC];;

(* One linear cop term: f' = f + d on s.                                    *)
let NS_PF_S1_LIN_TAC fq fpq dq =
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; fq; dq; fpq; `p:real^(3,2)finite_sum`]
         NS_PF_MU_COPS_ADD_LOC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [NS_PF_MU_SM_TAC;
      ASM_SIMP_TAC[ARITH];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARITH] THEN REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; LIFT_DROP] THEN
      REAL_ARITH_TAC];
    STRIP_TAC];;

let NS_PF_S1_LOC_TAC fq fpq =
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; fq; fpq; `p:real^(3,2)finite_sum`]
         NS_PF_S1_COPS_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`; fq; fpq; `p:real^(3,2)finite_sum`]
         NS_PF_S1_COP2_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC];;

let NS_PF_S1_ROWTH_W = prove
 (`!h n s (mc:real^(3,2)finite_sum->real^3) mc' (W:num->num->real^(3,2)finite_sum->real^1) W' D
    (B0:real^(3,2)finite_sum->real^3) (Sg:real^(3,2)finite_sum->real^2) p.
     open s /\ p IN s /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (\q. lift(mc q$i)) /\ smooth_map_on s (\q. lift(B0 q$i))) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> smooth_map_on s (W i j) /\ smooth_map_on s (D i j)) /\
     (!q. q IN s ==> mc' q = mc q) /\ (!i j q. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ q IN s ==> W' i j q = W i j q + D i j q)
     ==> ns_pf_mu_rowth h n mc' W' B0 Sg p =
         ns_pf_mu_rowth h n mc W B0 Sg p +
         drop(ns_cop_r h n (D 1 2) p) + &2 / (fstcart p)$1 * drop(D 1 2 p) + drop(ns_cop_z h n (D 3 2) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_PF_S1_ROW_ATOMS_TAC THEN
  NS_PF_S1_LOC_TAC `\q:real^(3,2)finite_sum. lift((mc:real^(3,2)finite_sum->real^3) q$2)`
                   `\q:real^(3,2)finite_sum. lift((mc':real^(3,2)finite_sum->real^3) q$2)` THEN
  NS_PF_S1_LIN_TAC
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                                   mc q$1 * B0 q$2 + mc q$1 * mc q$2 +
                                   drop((W:num->num->real^(3,2)finite_sum->real^1) 1 2 q))`
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc':real^(3,2)finite_sum->real^3) q$2 +
                                   mc' q$1 * B0 q$2 + mc' q$1 * mc' q$2 +
                                   drop((W':num->num->real^(3,2)finite_sum->real^1) 1 2 q))`
    `(D:num->num->real^(3,2)finite_sum->real^1) 1 2` THEN
  NS_PF_S1_LIN_TAC
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                                   B0 q$2 * mc q$3 + mc q$3 * mc q$2 +
                                   drop((W:num->num->real^(3,2)finite_sum->real^1) 3 2 q))`
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (mc':real^(3,2)finite_sum->real^3) q$2 +
                                   B0 q$2 * mc' q$3 + mc' q$3 * mc' q$2 +
                                   drop((W':num->num->real^(3,2)finite_sum->real^1) 3 2 q))`
    `(D:num->num->real^(3,2)finite_sum->real^1) 3 2` THEN
  SUBGOAL_THEN `(mc':real^(3,2)finite_sum->real^3) p = mc p /\
                (W':num->num->real^(3,2)finite_sum->real^1) 1 2 p = W 1 2 p + D 1 2 p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_mu_rowth; DROP_ADD] THEN REAL_ARITH_TAC);;

let NS_PF_S1_ROWZ_W = prove
 (`!h n s (mc:real^(3,2)finite_sum->real^3) mc' (W:num->num->real^(3,2)finite_sum->real^1) W' D
    (B0:real^(3,2)finite_sum->real^3) (Sg:real^(3,2)finite_sum->real^2)
    (PV:real^(3,2)finite_sum->real^1) PV' E p.
     open s /\ p IN s /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (\q. lift(mc q$i)) /\ smooth_map_on s (\q. lift(B0 q$i))) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> smooth_map_on s (W i j) /\ smooth_map_on s (D i j)) /\
     smooth_map_on s PV /\ smooth_map_on s E /\
     (!q. q IN s ==> mc' q = mc q) /\ (!i j q. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ q IN s ==> W' i j q = W i j q + D i j q) /\
     (!q. q IN s ==> PV' q = PV q + E q)
     ==> ns_pf_mu_rowz h n mc' W' B0 Sg PV' p =
         ns_pf_mu_rowz h n mc W B0 Sg PV p +
         drop(ns_cop_r h n (D 1 3) p) + inv((fstcart p)$1) * drop(D 1 3 p) +
         drop(ns_cop_z h n (\q. D 3 3 q + E q) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_PF_S1_ROW_ATOMS_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (\q. lift(drop((PV:real^(3,2)finite_sum->real^1) q))) /\
                smooth_map_on s (\q. (D:num->num->real^(3,2)finite_sum->real^1) 3 3 q + E q)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
    ASM_SIMP_TAC[ARITH; ETA_AX];
    ALL_TAC] THEN
  NS_PF_S1_LOC_TAC `\q:real^(3,2)finite_sum. lift((mc:real^(3,2)finite_sum->real^3) q$3)`
                   `\q:real^(3,2)finite_sum. lift((mc':real^(3,2)finite_sum->real^3) q$3)` THEN
  NS_PF_S1_LIN_TAC
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$3 +
                                   mc q$1 * B0 q$3 + mc q$1 * mc q$3 +
                                   drop((W:num->num->real^(3,2)finite_sum->real^1) 1 3 q))`
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc':real^(3,2)finite_sum->real^3) q$3 +
                                   mc' q$1 * B0 q$3 + mc' q$1 * mc' q$3 +
                                   drop((W':num->num->real^(3,2)finite_sum->real^1) 1 3 q))`
    `(D:num->num->real^(3,2)finite_sum->real^1) 1 3` THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `s:real^(3,2)finite_sum->bool`;
    `\q:real^(3,2)finite_sum. lift(&2 * (B0:real^(3,2)finite_sum->real^3) q$3 * (mc:real^(3,2)finite_sum->real^3) q$3 +
                                   mc q$3 pow 2 + drop((W:num->num->real^(3,2)finite_sum->real^1) 3 3 q) +
                                   drop((PV:real^(3,2)finite_sum->real^1) q))`;
    `\q:real^(3,2)finite_sum. (D:num->num->real^(3,2)finite_sum->real^1) 3 3 q + (E:real^(3,2)finite_sum->real^1) q`;
    `\q:real^(3,2)finite_sum. lift(&2 * (B0:real^(3,2)finite_sum->real^3) q$3 * (mc':real^(3,2)finite_sum->real^3) q$3 +
                                   mc' q$3 pow 2 + drop((W':num->num->real^(3,2)finite_sum->real^1) 3 3 q) +
                                   drop((PV':real^(3,2)finite_sum->real^1) q))`;
    `p:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_PF_MU_SM_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARITH] THEN REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; LIFT_DROP] THEN
      REAL_ARITH_TAC];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(mc':real^(3,2)finite_sum->real^3) p = mc p /\
                (W':num->num->real^(3,2)finite_sum->real^1) 1 3 p = W 1 3 p + D 1 3 p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_mu_rowz; DROP_ADD] THEN REAL_ARITH_TAC);;

let NS_PF_S1_ROWR_W = prove
 (`!h n s (mc:real^(3,2)finite_sum->real^3) mc' (W:num->num->real^(3,2)finite_sum->real^1) W' D
    (B0:real^(3,2)finite_sum->real^3) p.
     open s /\ p IN s /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on s (\q. lift(mc q$i)) /\ smooth_map_on s (\q. lift(B0 q$i))) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> smooth_map_on s (W i j) /\ smooth_map_on s (D i j)) /\
     (!q. q IN s ==> mc' q = mc q) /\ (!i j q. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ q IN s ==> W' i j q = W i j q + D i j q)
     ==> ns_pf_mu_rowr h n mc' W' B0 p =
         ns_pf_mu_rowr h n mc W B0 p -
         (drop(ns_cop_r h n (D 1 1) p) + inv((fstcart p)$1) * (drop(D 1 1 p) - drop(D 2 2 p)) +
          drop(ns_cop_z h n (D 3 1) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NS_PF_S1_ROW_ATOMS_TAC THEN
  NS_PF_S1_LOC_TAC `\q:real^(3,2)finite_sum. lift((mc:real^(3,2)finite_sum->real^3) q$1)`
                   `\q:real^(3,2)finite_sum. lift((mc':real^(3,2)finite_sum->real^3) q$1)` THEN
  NS_PF_S1_LIN_TAC
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$1 +
                                   mc q$1 * B0 q$1 + mc q$1 * mc q$1 +
                                   drop((W:num->num->real^(3,2)finite_sum->real^1) 1 1 q))`
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc':real^(3,2)finite_sum->real^3) q$1 +
                                   mc' q$1 * B0 q$1 + mc' q$1 * mc' q$1 +
                                   drop((W':num->num->real^(3,2)finite_sum->real^1) 1 1 q))`
    `(D:num->num->real^(3,2)finite_sum->real^1) 1 1` THEN
  NS_PF_S1_LIN_TAC
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (mc:real^(3,2)finite_sum->real^3) q$1 +
                                   B0 q$1 * mc q$3 + mc q$3 * mc q$1 +
                                   drop((W:num->num->real^(3,2)finite_sum->real^1) 3 1 q))`
    `\q:real^(3,2)finite_sum. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (mc':real^(3,2)finite_sum->real^3) q$1 +
                                   B0 q$1 * mc' q$3 + mc' q$3 * mc' q$1 +
                                   drop((W':num->num->real^(3,2)finite_sum->real^1) 3 1 q))`
    `(D:num->num->real^(3,2)finite_sum->real^1) 3 1` THEN
  SUBGOAL_THEN `(mc':real^(3,2)finite_sum->real^3) p = mc p /\
                (W':num->num->real^(3,2)finite_sum->real^1) 1 1 p = W 1 1 p + D 1 1 p /\
                (W':num->num->real^(3,2)finite_sum->real^1) 2 2 p = W 2 2 p + D 2 2 p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_mu_rowr; DROP_ADD] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Classes of the row changes of Proposition 8.1 under a covariance change. *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_MCLS_COPR1 = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 a f
     ==> ns_mcls c n0 (a - ns_kap) (\n q. lift(drop(ns_cop_r (ns69_h c) n (f n) q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `\n q. drop((f:num->real^(3,2)finite_sum->real^1) n q)`]
         NS_PF_MU_MCLS_LCOPR) THEN
  ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_PF_S1_MCLS_COPZ1 = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 4 <= n0 /\ ns_mcls c n0 a f
     ==> ns_mcls c n0 (a + &1) (\n q. lift(drop(ns_cop_z (ns69_h c) n (f n) q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `\n q. drop((f:num->real^(3,2)finite_sum->real^1) n q)`]
         NS_PF_MU_MCLS_LCOPZ) THEN
  ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_PF_S1_MCLS_RINV1 = prove
 (`!(c:ns69ctx) n0 a k (f:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= n0 /\ ns_mcls c n0 a f
     ==> ns_mcls c n0 a (\n q. lift(k * inv((fstcart q)$1) * drop(f n q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `k:real`;
                 `\n q. inv((fstcart q)$1) * drop((f:num->real^(3,2)finite_sum->real^1) n q)`]
         NS_PF_MU_MCLS_LCMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `&0`; `\n:num. \q:real^(3,2)finite_sum. inv((fstcart q)$1)`;
                 `\n q. drop((f:num->real^(3,2)finite_sum->real^1) n q)`] NS_PF_MU_MCLS_BMUL) THEN
  ASM_SIMP_TAC[NS_PF_BM_INVR; REAL_ADD_RID; LIFT_DROP; ETA_AX]);;

let NS_PF_S1_DROWS_CLASS = prove
 (`!(c:ns69ctx) n0 a (D:num->num->num->real^(3,2)finite_sum->real^1) (E:num->real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 4 <= n0 /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> ns_mcls c n0 a (\n. D n i j)) /\
     ns_mcls c n0 (a - ns_kap) E
     ==> ns_mcls c n0 (a - ns_kap)
           (\n p. lift(drop(ns_cop_r (ns69_h c) n (D n 1 2) p) + &2 / (fstcart p)$1 * drop(D n 1 2 p) +
                       drop(ns_cop_z (ns69_h c) n (D n 3 2) p))) /\
         ns_mcls c n0 (a - ns_kap)
           (\n p. lift(drop(ns_cop_r (ns69_h c) n (D n 1 3) p) + inv((fstcart p)$1) * drop(D n 1 3 p) +
                       drop(ns_cop_z (ns69_h c) n (\q. D n 3 3 q + E n q) p))) /\
         ns_mcls c n0 (a - ns_kap)
           (\n p. lift(drop(ns_cop_r (ns69_h c) n (D n 1 1) p) +
                       inv((fstcart p)$1) * (drop(D n 1 1 p) - drop(D n 2 2 p)) +
                       drop(ns_cop_z (ns69_h c) n (D n 3 1) p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_kap` ASSUME_TAC THENL [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* the pieces *)
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
          ==> ns_mcls c n0 (a - ns_kap)
                (\n q. lift(drop(ns_cop_r (ns69_h c) n
                         ((D:num->num->num->real^(3,2)finite_sum->real^1) n i j) q))) /\
              ns_mcls c n0 (a - ns_kap)
                (\n q. lift(drop(ns_cop_z (ns69_h c) n (D n i j) q))) /\
              (!k. ns_mcls c n0 (a - ns_kap) (\n q. lift(k * inv((fstcart q)$1) * drop(D n i j q)))) /\
              ns_mcls c n0 (a - ns_kap) (\n. D n i j)`
  (LABEL_TAC "pc") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_mcls c n0 a (\n. (D:num->num->num->real^(3,2)finite_sum->real^1) n i j)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ns_mcls c n0 (a - ns_kap) (\n. (D:num->num->num->real^(3,2)finite_sum->real^1) n i j)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`;
                     `\n. (D:num->num->num->real^(3,2)finite_sum->real^1) n i j`] NS_PF_S1_MCLS_COPR1) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `a + &1` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`;
                     `\n. (D:num->num->num->real^(3,2)finite_sum->real^1) n i j`] NS_PF_S1_MCLS_COPZ1) THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a - ns_kap`; `k:real`;
                     `\n. (D:num->num->num->real^(3,2)finite_sum->real^1) n i j`] NS_PF_S1_MCLS_RINV1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[REWRITE_RULE[ARITH] (SPECL [`1`; `2`] th)]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[REWRITE_RULE[ARITH] (SPECL [`3`; `2`] th)]) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pc" (MP_TAC o SPEC `&2` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                   REWRITE_RULE[ARITH] o SPECL [`1`; `2`]) THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC];
    MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[REWRITE_RULE[ARITH] (SPECL [`1`; `3`] th)]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "pc" (MP_TAC o SPEC `&1` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                     REWRITE_RULE[ARITH] o SPECL [`1`; `3`]) THEN
      REWRITE_TAC[REAL_MUL_LID];
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `(a - ns_kap) + &1` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a - ns_kap`;
                     `\n q. (D:num->num->num->real^(3,2)finite_sum->real^1) n 3 3 q + E n q`] NS_PF_S1_MCLS_COPZ1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
      USE_THEN "pc" (fun th -> REWRITE_TAC[REWRITE_RULE[ARITH] (SPECL [`3`; `3`] th)])];
    REWRITE_TAC[REAL_SUB_LDISTRIB] THEN
    MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[REWRITE_RULE[ARITH] (SPECL [`1`; `1`] th)]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN
    USE_THEN "pc" (fun th -> REWRITE_TAC[REWRITE_RULE[ARITH] (SPECL [`3`; `1`] th)]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_MU_MCLS_LSUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "pc" (MP_TAC o SPEC `&1` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                     REWRITE_RULE[ARITH] o SPECL [`1`; `1`]) THEN
      REWRITE_TAC[REAL_MUL_LID];
      USE_THEN "pc" (MP_TAC o SPEC `&1` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                     REWRITE_RULE[ARITH] o SPECL [`2`; `2`]) THEN
      REWRITE_TAC[REAL_MUL_LID]]]);;

(* The covariance change of Step 1 and its class B + 1/2.                   *)
let ns_pf_s1_dw = new_definition
 `ns_pf_s1_dw (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
     (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
     (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n i j =
    \p. ns_pf_s1_bil c g n Hs (\lab m. ns_vamp c g us wpot lab m i) (\lab m. ns_vamp c g us np lab m j) p +
        ns_pf_s1_bil c g n Hs (\lab m. ns_vamp c g us np lab m i) (\lab m. ns_vamp c g us wpot lab m j) p +
        ns_pf_s1_bil c g n Hs (\lab m. ns_vamp c g us np lab m i) (\lab m. ns_vamp c g us np lab m j) p`;;

let NS_PF_S1_DW_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) bb
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ FINITE Hs /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     &1 / &2 <= bb /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) bb (\lab. ns_vamp c g us np lab m i))
     ==> !i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
               ==> ns_mcls c (ns69g_n0 g) (bb + &1 / &2) (\n. ns_pf_s1_dw c g us Hs wpot np n i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_s1_dw] THEN
  REPEAT(MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THENL
   [SUBGOAL_THEN `bb + &1 / &2 = &1 / &2 + bb` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_S1_BIL_CLASS THEN EXISTS_TAC `us:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_S1_BIL_CLASS THEN EXISTS_TAC `us:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `bb + bb` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC NS_PF_S1_BIL_CLASS THEN EXISTS_TAC `us:real` THEN ASM_SIMP_TAC[]; ASM_REAL_ARITH_TAC]]);;

print_string "NS_PF_S1_F11_LOADED\n";;

(* ========================================================================= *)
(* Fragment f12: the mean residuals of the new state.  Regularity of the new *)
(* state (NS_PF_S1_REGULAR_FROM), its mean correction is the old one        *)
(* (NS_PF_S1_MEANC_SAME, both are the rows of (Psi, v)), the old covariance  *)
(* has class 1 (NS_PF_S1_COV_OLD_CLASS) and the tangential mean residuals    *)
(* and g_r change by the row changes of the covariance change and of the    *)
(* mean pressure (NS_PF_S1_MRES_CHANGE).                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Regularity of the new state and its mean correction.                     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_REGULAR_FROM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    a1 a2 a3 b1 b2 b3.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. wpot lab m i)) /\
     (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. wpr lab m)) /\
     ns_Mcls c (ns69g_n0 g) a1 b1 Psi /\ ns_Mcls c (ns69g_n0 g) a2 b2 vth /\ ns_Mcls c (ns69g_n0 g) a3 b3 pm
     ==> ns_st_regular c g us Hs wpot wpr Psi vth pm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_st_regular] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_CREG THEN ASM_MESON_TAC[]]);;

let NS_PF_S1_MEANC_SAME = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) wpot'
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) wpr'
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1) pm'
    n (p:real^(3,2)finite_sum).
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\ ns_st_regular c g us Hs' wpot' wpr' Psi vth pm' /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_meanc c g us Hs' wpot' Psi vth n p = ns_st_meanc c g us Hs wpot Psi vth n p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs':int->bool`;
                 `wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm':real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MEANC_ROWS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MEANC_ROWS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_MCLS_SMOOTH = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^N) n.
     ns_mcls c n0 a f /\ n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (f n)`,
  SIMP_TAC[ns_mcls]);;

let NS_PF_S1_MULT_SMOOTH = prove
 (`!(c:ns69ctx) n0 gm (m:num->real^(3,2)finite_sum->real^1) n.
     ns_pf_mu_mult c n0 gm m /\ n0 <= n ==> smooth_map_on (ns_ldom (ns69_h c)) (m n)`,
  SIMP_TAC[ns_pf_mu_mult]);;

(* The old covariance is in class 1 (velocity amplitudes of class 1/2).     *)
let NS_PF_S1_COV_OLD_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     (!m. m IN Hs ==> --m IN Hs) /\ (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i))
     ==> !i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
               ==> ns_mcls c (ns69g_n0 g) (&1) (\n. ns_st_cov c g us Hs wpot Psi vth n i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP NS_PF_S1_REG_FACTS (CONJ (ASSUME `ns69_setup c g us`)
           (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`))) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
  EXISTS_TAC `\n p. ns_pf_s1_bil c g n Hs (\lab m. ns_vamp c g us wpot lab m i)
                                       (\lab m. ns_vamp c g us wpot lab m j) p` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&1 = &1 / &2 + &1 / &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_S1_BIL_CLASS THEN EXISTS_TAC `us:real` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC NS_PF_S1_COV_BIL THEN
    MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN
    ASM_REWRITE_TAC[]]);;

(* The tangential mean residuals and g_r of the state after the wave update. *)
let NS_PF_S1_MRES_CHANGE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (pm':real^(3,2)finite_sum->real^1) bb n p.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     &1 / &2 <= bb /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                   (\lab m q. wpr lab m q + npr lab m q) Psi vth pm' /\
     Hs SUBSET Hs' /\
     (!m. m IN Hs ==> --m IN Hs) /\ (!m. m IN Hs' ==> --m IN Hs') /\
     (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     (!lab m k q. np lab (--m) k q = cnj(np lab m k q)) /\
     (!m. ~(m IN Hs) ==> !lab k. wpot lab m k = (\q. Cx(&0)) /\ np lab m k = (\q. Cx(&0))) /\
     (!lab m k. lab IN ns_labels c g /\ 1 <= k /\ k <= 3
                ==> smooth_map_on (ns_Edom c g lab) (wpot lab m k) /\
                    smooth_map_on (ns_Edom c g lab) (np lab m k)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) bb (\lab. ns_vamp c g us np lab m i)) /\
     ns_mcls c (ns69g_n0 g) (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
     smooth_map_on (ns_ldom (ns69_h c)) (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm) /\
     smooth_map_on (ns_ldom (ns69_h c)) (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q)) /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_mres c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                    (\lab m q. wpr lab m q + npr lab m q) Psi vth pm' n p$2 =
         ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 +
         drop(ns_cop_r (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 1 2) p) +
         &2 / (fstcart p)$1 * drop(ns_pf_s1_dw c g us Hs wpot np n 1 2 p) +
         drop(ns_cop_z (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 3 2) p) /\
         ns_st_mres c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                    (\lab m q. wpr lab m q + npr lab m q) Psi vth pm' n p$3 =
         ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 +
         drop(ns_cop_r (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 1 3) p) +
         inv((fstcart p)$1) * drop(ns_pf_s1_dw c g us Hs wpot np n 1 3 p) +
         drop(ns_cop_z (ns69_h c) n
                (\q. ns_pf_s1_dw c g us Hs wpot np n 3 3 q +
                     ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q) q) p) /\
         drop(ns_st_gr c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                       (\lab m q. wpr lab m q + npr lab m q) Psi vth n p) =
         drop(ns_st_gr c g us Hs wpot wpr Psi vth n p) -
         (drop(ns_cop_r (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 1 1) p) +
          inv((fstcart p)$1) * (drop(ns_pf_s1_dw c g us Hs wpot np n 1 1 p) -
                                drop(ns_pf_s1_dw c g us Hs wpot np n 2 2 p)) +
          drop(ns_cop_z (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 3 1) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP NS_PF_S1_REG_FACTS (CONJ (ASSUME `ns69_setup c g us`)
           (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`))) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* classes of the covariances *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_S1_COV_OLD_CLASS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `bb:real`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_DW_CLASS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  (* smoothness at the band n *)
  SUBGOAL_THEN
   `(!i. 1 <= i /\ i <= 3
         ==> smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_st_meanc c g us Hs wpot Psi vth n q$i)) /\
             smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_bchart c n (fstcart q)$i))) /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_st_cov c g us Hs wpot Psi vth n i j) /\
               smooth_map_on (ns_ldom (ns69_h c)) (ns_pf_s1_dw c g us Hs wpot np n i j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 3 <=> i = 1 \/ i = 2 \/ i = 3`] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      FIRST [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP NS_PF_S1_MCLS_SMOOTH
                                      (CONJ th (ASSUME `ns69g_n0 g <= n`))) THEN
                                   REWRITE_TAC[] THEN NO_TAC);
             MP_TAC(MATCH_MP NS_PF_S1_MULT_SMOOTH (CONJ (SPEC `ns69g_n0 g` (MATCH_MP NS_PF_BM_ROW1 (ASSUME `ns69_fixed c`)))
                                                         (ASSUME `ns69g_n0 g <= n`))) THEN
             REWRITE_TAC[] THEN NO_TAC;
             MP_TAC(MATCH_MP NS_PF_S1_MULT_SMOOTH (CONJ (SPEC `ns69g_n0 g` (MATCH_MP NS_PF_BM_ROW2 (ASSUME `ns69_fixed c`)))
                                                         (ASSUME `ns69g_n0 g <= n`))) THEN
             REWRITE_TAC[] THEN NO_TAC;
             MP_TAC(MATCH_MP NS_PF_S1_MULT_SMOOTH (CONJ (SPEC `ns69g_n0 g` (MATCH_MP NS_PF_BM_ROW3 (ASSUME `ns69_fixed c`)))
                                                         (ASSUME `ns69g_n0 g <= n`))) THEN
             REWRITE_TAC[] THEN NO_TAC];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&1`;
                       `\n. ns_st_cov c g us Hs (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                       Psi vth n i j`; `n:num`] NS_PF_S1_MCLS_SMOOTH);
        MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `bb + &1 / &2`;
                       `\n. ns_pf_s1_dw c g us Hs (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                       np n i j`; `n:num`] NS_PF_S1_MCLS_SMOOTH)] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the rows of the two states *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MU_MRES_ROWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs':int->bool`;
                 `\lab m k q. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q +
                              (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q`;
                 `\lab m q. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q +
                            (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm':real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MU_MRES_ROWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (* the old and new row data agree up to the covariance change on ldom *)
  SUBGOAL_THEN
   `(!q. q IN ns_ldom (ns69_h c)
         ==> ns_st_meanc c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q) Psi vth n q =
             ns_st_meanc c g us Hs wpot Psi vth n q) /\
    (!i j q. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ q IN ns_ldom (ns69_h c)
             ==> ns_st_cov c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q) Psi vth n i j q =
                 ns_st_cov c g us Hs wpot Psi vth n i j q + (\i j. ns_pf_s1_dw c g us Hs wpot np n i j) i j q) /\
    (!q. q IN ns_ldom (ns69_h c)
         ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm':real^(3,2)finite_sum->real^1) q =
             ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1) q +
             ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q) q)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S1_MEANC_SAME THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `\lab m q. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q +
                                       (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q`;
                            `pm:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[ns_pf_s1_dw] THEN
      MATCH_MP_TAC NS_PF_S1_COV_CHANGE THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `pm:real^(3,2)finite_sum->real^1`;
                            `npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `pm':real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[NS_PF_RANKUPD_VIEW_SUB] THEN REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_ROWTH_W THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_S1_ROWZ_W THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_S1_ROWR_W THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[]]);;

(* g_r of the new state: the change is minus the radial row change.          *)
let NS_PF_S1_GR_CHANGE_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) bb.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     &1 / &2 <= bb /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                   (\lab m q. wpr lab m q + npr lab m q) Psi vth pm /\
     Hs SUBSET Hs' /\
     (!m. m IN Hs ==> --m IN Hs) /\ (!m. m IN Hs' ==> --m IN Hs') /\
     (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     (!lab m k q. np lab (--m) k q = cnj(np lab m k q)) /\
     (!m. ~(m IN Hs) ==> !lab k. wpot lab m k = (\q. Cx(&0)) /\ np lab m k = (\q. Cx(&0))) /\
     (!lab m k. lab IN ns_labels c g /\ 1 <= k /\ k <= 3
                ==> smooth_map_on (ns_Edom c g lab) (wpot lab m k) /\
                    smooth_map_on (ns_Edom c g lab) (np lab m k)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) bb (\lab. ns_vamp c g us np lab m i)) /\
     ns_mcls c (ns69g_n0 g) (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm
     ==> ns_mcls c (ns69g_n0 g) ((bb + &1 / &2) - ns_kap)
           (\n p. ns_st_gr c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                           (\lab m q. wpr lab m q + npr lab m q) Psi vth n p -
                  ns_st_gr c g us Hs wpot wpr Psi vth n p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP NS_PF_S1_REG_FACTS (CONJ (ASSUME `ns69_setup c g us`)
           (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`))) THEN STRIP_TAC THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `bb:real`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_DW_CLASS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `bb + &1 / &2`;
                 `\n i j. ns_pf_s1_dw c g us Hs (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                  (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n i j`;
                 `\n:num. \p:real^(3,2)finite_sum. vec 0:real^1`] NS_PF_S1_DROWS_CLASS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NS_PF_CORE_MCLS_ZERO]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_MU_MCLS_LNEG o CONJ (ASSUME `ns69_fixed c`) o
             CONJ (ASSUME `1 <= ns69g_n0 g`)) THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs':int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `pm:real^(3,2)finite_sum->real^1`; `bb:real`; `n:num`; `p:real^(3,2)finite_sum`]
         NS_PF_S1_MRES_CHANGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[VECTOR_SUB_REFL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&9 / &10`;
                     `\n. ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1)`;
                     `n:num`] NS_PF_S1_MCLS_SMOOTH) THEN
      ASM_REWRITE_TAC[GSYM ns_Mcls];
      REWRITE_TAC[ns_view; VECTOR_MUL_RZERO; SMOOTH_MAP_ON_CONST]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_SUB; LIFT_DROP; DROP_NEG] THEN REAL_ARITH_TAC);;

print_string "NS_PF_S1_F12_LOADED\n";;

(* ========================================================================= *)
(* Fragment f13: the defects of the new state (NS_PF_S1_DEFECTS_CHANGE), the *)
(* mean clauses of the new state with the new mean pressure of Lemma 8.8     *)
(* (NS_PF_S1_MEAN_STEP: classes C - kappa of the tangential residuals, their *)
(* auxiliary averages and the defects; pressure clause and axis), the        *)
(* increments (NS_PF_S1_GSTEP).                                              *)
(* ========================================================================= *)

(* The defects of the new state: the old ones plus moments of the covariance *)
(* change and of the g_r change.                                             *)
let NS_PF_S1_DEFECTS_CHANGE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) bb mu.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     &1 / &2 <= bb /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                   (\lab m q. wpr lab m q + npr lab m q) Psi vth pm /\
     Hs SUBSET Hs' /\
     (!m. m IN Hs ==> --m IN Hs) /\ (!m. m IN Hs' ==> --m IN Hs') /\
     (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     (!lab m k q. np lab (--m) k q = cnj(np lab m k q)) /\
     (!m. ~(m IN Hs) ==> !lab k. wpot lab m k = (\q. Cx(&0)) /\ np lab m k = (\q. Cx(&0))) /\
     (!lab m k. lab IN ns_labels c g /\ 1 <= k /\ k <= 3
                ==> smooth_map_on (ns_Edom c g lab) (wpot lab m k) /\
                    smooth_map_on (ns_Edom c g lab) (np lab m k)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) bb (\lab. ns_vamp c g us np lab m i)) /\
     ns_mcls c (ns69g_n0 g) (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm /\
     ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)
     ==> ns_scls (ns69_h c) (ns69g_n0 g) ((bb + &1 / &2) - ns_kap)
           (\n y. ns_st_defects c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                                (\lab m q. wpr lab m q + npr lab m q) Psi vth n y -
                  ns_st_defects c g us Hs wpot wpr Psi vth n y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP NS_PF_S1_REG_FACTS (CONJ (ASSUME `ns69_setup c g us`)
           (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`))) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `wpot' = \lab m k q. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q +
                                  (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q` THEN
  ABBREV_TAC `wpr' = \lab m q. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q +
                               (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q` THEN
  (* classes of g_r *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs':int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `bb:real`]
         NS_PF_S1_GR_CHANGE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) (min mu ((bb + &1 / &2) - ns_kap))
                  (ns_st_gr c g us Hs' wpot' wpr' Psi vth)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_st_gr c g us Hs' wpot' wpr' Psi vth =
                  (\n p. ns_st_gr c g us Hs wpot wpr Psi vth n p +
                         (ns_st_gr c g us Hs' wpot' wpr' Psi vth n p - ns_st_gr c g us Hs wpot wpr Psi vth n p))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THENL
     [EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[ETA_AX] THEN REAL_ARITH_TAC;
      EXISTS_TAC `(bb + &1 / &2) - ns_kap` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* classes of the covariance change and of the old moment integrands *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `bb:real`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_DW_CLASS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_S1_COV_OLD_CLASS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&1`; `ns_st_meanc c g us Hs wpot Psi vth`;
                 `\n:num. \q:real^(3,2)finite_sum. vec 0:real^3`;
                 `\n (q:real^(3,2)finite_sum). ns_bchart c n (fstcart q)`;
                 `\n. ns_st_cov c g us Hs wpot Psi vth n 3 2`; `\n. ns_st_cov c g us Hs wpot Psi vth n 3 3`;
                 `&1`; `&1`] NS_PF_MU_JOLD_CLASS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH] THEN REWRITE_TAC[ns_pf_mu_hyps] THEN
    ASM_SIMP_TAC[NS_PF_BM_ROW1; NS_PF_BM_ROW2; NS_PF_BM_ROW3; NS_PF_BM_INVR; VEC_COMPONENT; LIFT_NUM;
                 NS_PF_CORE_MCLS_ZERO] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_ARITH `min (&9 / &10) (&1) = &9 / &10`]) THEN
  (* the moment integrands of the new state on ldom *)
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs' wpot' Psi vth n p$2 +
                   ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs' wpot' Psi vth n p$3 +
                   ns_st_meanc c g us Hs' wpot' Psi vth n p$3 * ns_st_meanc c g us Hs' wpot' Psi vth n p$2 +
                   drop(ns_st_cov c g us Hs' wpot' Psi vth n 3 2 p)) =
              lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                   ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                   ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                   drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p)) +
              ns_pf_s1_dw c g us Hs wpot np n 3 2 p /\
              lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs' wpot' Psi vth n p$3 +
                   ns_st_meanc c g us Hs' wpot' Psi vth n p$3 pow 2 +
                   drop(ns_st_cov c g us Hs' wpot' Psi vth n 3 3 p)) =
              lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                   ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                   drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p)) +
              ns_pf_s1_dw c g us Hs wpot np n 3 3 p`
  (LABEL_TAC "jn") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs':int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`;
                   `n:num`; `p:real^(3,2)finite_sum`] NS_PF_S1_MEANC_SAME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXPAND_TAC "wpot'" THEN EXPAND_TAC "wpr'" THEN
                    ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                        ==> ns_st_cov c g us Hs' wpot' Psi vth n i j p =
                            ns_st_cov c g us Hs wpot Psi vth n i j p + ns_pf_s1_dw c g us Hs wpot np n i j p`
    (fun th -> SIMP_TAC[th; ARITH]) THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "wpot'" THEN REWRITE_TAC[ns_pf_s1_dw] THEN
      MATCH_MP_TAC NS_PF_S1_COV_CHANGE THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `pm:real^(3,2)finite_sum->real^1`;
                            `npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `pm:real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; LIFT_DROP] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* integrable band functions *)
  SUBGOAL_THEN
   `!n. ns69g_n0 g <= n
        ==> ns_pfru_bf c (ns_st_gr c g us Hs wpot wpr Psi vth n) /\
            ns_pfru_bf c (ns_st_gr c g us Hs' wpot' wpr' Psi vth n) /\
            ns_pfru_bf c (\p. lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                                   ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                                   ns_st_meanc c g us Hs wpot Psi vth n p$3 *
                                   ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                                   drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))) /\
            ns_pfru_bf c (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                                   ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                                   drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))) /\
            ns_pfru_bf c (ns_pf_s1_dw c g us Hs wpot np n 3 2) /\
            ns_pfru_bf c (ns_pf_s1_dw c g us Hs wpot np n 3 3)`
  (LABEL_TAC "bf") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `mu:real`; `ns_st_gr c g us Hs wpot wpr Psi vth`; `n:num`]
             NS_PF_RANKUPD_MCLS_BF);
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `min mu ((bb + &1 / &2) - ns_kap)`;
                     `ns_st_gr c g us Hs' wpot' wpr' Psi vth`; `n:num`] NS_PF_RANKUPD_MCLS_BF);
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&9 / &10`;
                     `\n p. lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                                 ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                                 ns_st_meanc c g us Hs wpot Psi vth n p$3 *
                                 ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                                 drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))`; `n:num`] NS_PF_RANKUPD_MCLS_BF);
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&9 / &10`;
                     `\n p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                                 ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                                 drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))`; `n:num`] NS_PF_RANKUPD_MCLS_BF);
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `bb + &1 / &2`;
                     `\n. ns_pf_s1_dw c g us Hs wpot np n 3 2`; `n:num`] NS_PF_RANKUPD_MCLS_BF);
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `bb + &1 / &2`;
                     `\n. ns_pf_s1_dw c g us Hs wpot np n 3 3`; `n:num`] NS_PF_RANKUPD_MCLS_BF)] THEN
    ASM_SIMP_TAC[ARITH; ETA_AX];
    ALL_TAC] THEN
  (* the defect difference *)
  SUBGOAL_THEN
   `!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
          ==> ns_st_defects c g us Hs' wpot' wpr' Psi vth n y - ns_st_defects c g us Hs wpot wpr Psi vth n y =
              vector[ns_rmom 0 (\p. ns_st_gr c g us Hs' wpot' wpr' Psi vth n p -
                                    ns_st_gr c g us Hs wpot wpr Psi vth n p) y;
                     ns_rmom 2 (ns_pf_s1_dw c g us Hs wpot np n 3 2) y;
                     ns_rmom 1 (ns_pf_s1_dw c g us Hs wpot np n 3 3) y -
                     &1 / &2 * ns_rmom 2 (\p. ns_st_gr c g us Hs' wpot' wpr' Psi vth n p -
                                              ns_st_gr c g us Hs wpot wpr Psi vth n p) y]:real^3`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "bf" (MP_TAC o C MP (ASSUME `ns69g_n0 g <= n`) o SPEC `n:num`) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!e. ns_rmom e (\p. lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs' wpot' Psi vth n p$2 +
                             ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs' wpot' Psi vth n p$3 +
                             ns_st_meanc c g us Hs' wpot' Psi vth n p$3 * ns_st_meanc c g us Hs' wpot' Psi vth n p$2 +
                             drop(ns_st_cov c g us Hs' wpot' Psi vth n 3 2 p))) y =
          ns_rmom e (\p. lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                             ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                             ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                             drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))) y +
          ns_rmom e (ns_pf_s1_dw c g us Hs wpot np n 3 2) y /\
          ns_rmom e (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs' wpot' Psi vth n p$3 +
                             ns_st_meanc c g us Hs' wpot' Psi vth n p$3 pow 2 +
                             drop(ns_st_cov c g us Hs' wpot' Psi vth n 3 3 p))) y =
          ns_rmom e (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                             ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                             drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))) y +
          ns_rmom e (ns_pf_s1_dw c g us Hs wpot np n 3 3) y`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONJ_TAC THEN
      W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand) NS_PF_RANKUPD_RMOM_ADD (rand w))) THEN
      ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "jn" (MP_TAC o C MP (CONJ (ASSUME `ns69g_n0 g <= n`) (ASSUME `q IN ns_ldom (ns69_h c)`)) o
                     SPECL [`n:num`; `q:real^(3,2)finite_sum`]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `0`; `ns_st_gr c g us Hs' wpot' wpr' Psi vth n`;
                   `ns_st_gr c g us Hs wpot wpr Psi vth n`; `y:real^2`] NS_PF_RANKUPD_RMOM_SUB) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `2`; `ns_st_gr c g us Hs' wpot' wpr' Psi vth n`;
                   `ns_st_gr c g us Hs wpot wpr Psi vth n`; `y:real^2`] NS_PF_RANKUPD_RMOM_SUB) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
    REWRITE_TAC[ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_SUB_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the class *)
  MATCH_MP_TAC NS_PF_RADIAL_SCLS_LOCAL THEN
  EXISTS_TAC `\n y. vector[ns_rmom 0 (\p. ns_st_gr c g us Hs' wpot' wpr' Psi vth n p -
                                          ns_st_gr c g us Hs wpot wpr Psi vth n p) y;
                           ns_rmom 2 (ns_pf_s1_dw c g us Hs wpot np n 3 2) y;
                           ns_rmom 1 (ns_pf_s1_dw c g us Hs wpot np n 3 3) y -
                           &1 / &2 * ns_rmom 2 (\p. ns_st_gr c g us Hs' wpot' wpr' Psi vth n p -
                                                    ns_st_gr c g us Hs wpot wpr Psi vth n p) y]:real^3` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_PF_MU_SCLS_VEC3 THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!e. ns_scls (ns69_h c) (ns69g_n0 g) ((bb + &1 / &2) - ns_kap)
          (\n y. lift(ns_rmom e (\p. ns_st_gr c g us Hs' wpot' wpr' Psi vth n p -
                                      ns_st_gr c g us Hs wpot wpr Psi vth n p) y)) /\
        ns_scls (ns69_h c) (ns69g_n0 g) ((bb + &1 / &2) - ns_kap)
          (\n y. lift(ns_rmom e (ns_pf_s1_dw c g us Hs wpot np n 3 2) y)) /\
        ns_scls (ns69_h c) (ns69g_n0 g) ((bb + &1 / &2) - ns_kap)
          (\n y. lift(ns_rmom e (ns_pf_s1_dw c g us Hs wpot np n 3 3) y))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `(bb + &1 / &2) - ns_kap`; `e:num`;
                     `\n p. ns_st_gr c g us Hs' wpot' wpr' Psi vth n p - ns_st_gr c g us Hs wpot wpr Psi vth n p`]
             NS_PF_RADIAL_SCLS_RMOM);
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `(bb + &1 / &2) - ns_kap`; `e:num`;
                     `\n. ns_pf_s1_dw c g us Hs wpot np n 3 2`] NS_PF_RADIAL_SCLS_RMOM);
      MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `(bb + &1 / &2) - ns_kap`; `e:num`;
                     `\n. ns_pf_s1_dw c g us Hs wpot np n 3 3`] NS_PF_RADIAL_SCLS_RMOM)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `bb + &1 / &2` THEN
    ASM_SIMP_TAC[ARITH] THEN REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_MU_SCLS_LSUB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_MU_SCLS_LCMUL THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_REGULAR_PM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm0:real^(3,2)finite_sum->real^1)
    pm' a alpha.
     ns69_fixed c /\ ns_st_regular c g us Hs wpot wpr Psi vth pm0 /\ ns_Mcls c (ns69g_n0 g) a alpha pm'
     ==> ns_st_regular c g us Hs wpot wpr Psi vth pm'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC NS_PF_CORE_MCLS_CREG THEN ASM_MESON_TAC[]);;

(* The mean clauses of the new state, with the new mean pressure of Lemma    *)
(* 8.8 (NS_PF_RANKUPD_PM_STEP).                                              *)
let NS_PF_S1_MEAN_STEP = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) bb.
     ns69_setup c g us /\ ns_geo_mean c g /\ 6 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     &1 / &2 <= bb /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs' (\lab m k q. wpot lab m k q + np lab m k q)
                   (\lab m q. wpr lab m q + npr lab m q) Psi vth pm /\
     Hs SUBSET Hs' /\
     (!m. m IN Hs ==> --m IN Hs) /\ (!m. m IN Hs' ==> --m IN Hs') /\
     (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     (!lab m k q. np lab (--m) k q = cnj(np lab m k q)) /\
     (!m. ~(m IN Hs) ==> !lab k. wpot lab m k = (\q. Cx(&0)) /\ np lab m k = (\q. Cx(&0))) /\
     (!lab m k. lab IN ns_labels c g /\ 1 <= k /\ k <= 3
                ==> smooth_map_on (ns_Edom c g lab) (wpot lab m k) /\
                    smooth_map_on (ns_Edom c g lab) (np lab m k)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) bb (\lab. ns_vamp c g us np lab m i)) /\
     ns_mcls c (ns69g_n0 g) (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) /\
     ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
     (!p. (fstcart p)$1 = &0 ==> pm p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm /\
     ns_mcls c (ns69g_n0 g) (bb + &1 / &2) (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) /\
     ns_mcls c (ns69g_n0 g) (bb + &1 / &2) (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) /\
     (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
     ns_scls (ns69_h c) (ns69g_n0 g) (bb + &1 / &2) (ns_st_defects c g us Hs wpot wpr Psi vth) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm p =
                ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n) p)
     ==> let wpot' = (\lab m k q. wpot lab m k q + np lab m k q)
         and wpr' = (\lab m q. wpr lab m q + npr lab m q) and cE = (bb + &1 / &2) - ns_kap in
         ?pm'. (!p. (fstcart p)$1 = &0 ==> pm' p = vec 0) /\
               ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm' /\
               ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) cE (\p. pm' p - pm p) /\
               ns_st_regular c g us Hs' wpot' wpr' Psi vth pm' /\
               ns_mcls c (ns69g_n0 g) cE (\n p. lift(ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n p$2)) /\
               ns_mcls c (ns69g_n0 g) cE (\n p. lift(ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n p$3)) /\
               ns_mcls c (ns69g_n0 g) cE
                 (\n p. ns_ymean (\q. lift(ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n q$2)) (fstcart p)) /\
               ns_mcls c (ns69g_n0 g) cE
                 (\n p. ns_ymean (\q. lift(ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n q$3)) (fstcart p)) /\
               (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs' wpot' wpr' Psi vth)) /\
               ns_scls (ns69_h c) (ns69g_n0 g) cE (ns_st_defects c g us Hs' wpot' wpr' Psi vth) /\
               (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                      ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm' p =
                          ns_pmean c g n (ns_st_gr c g us Hs' wpot' wpr' Psi vth n) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(MATCH_MP NS_PF_S1_REG_FACTS (CONJ (ASSUME `ns69_setup c g us`)
           (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`))) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g /\ &1 / &2 <= bb` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `&9 / &10 <= (bb + &1 / &2) - ns_kap` ASSUME_TAC THENL
   [REWRITE_TAC[ns_kap] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `wpot' = \lab m k q. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q +
                                  (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q` THEN
  ABBREV_TAC `wpr' = \lab m q. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q +
                               (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m q` THEN
  (* g_r *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs':int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `bb:real`]
         NS_PF_S1_GR_CHANGE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) (min mu ((bb + &1 / &2) - ns_kap))
                  (ns_st_gr c g us Hs' wpot' wpr' Psi vth)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_st_gr c g us Hs' wpot' wpr' Psi vth =
                  (\n p. ns_st_gr c g us Hs wpot wpr Psi vth n p +
                         (ns_st_gr c g us Hs' wpot' wpr' Psi vth n p - ns_st_gr c g us Hs wpot wpr Psi vth n p))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THENL
     [EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[ETA_AX] THEN REAL_ARITH_TAC;
      EXISTS_TAC `(bb + &1 / &2) - ns_kap` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the new mean pressure *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `Hs':int->bool`;
                 `wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_RANKUPD_PM_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    EXISTS_TAC `min mu ((bb + &1 / &2) - ns_kap)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pm':real^(3,2)finite_sum->real^1` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `pm':real^(3,2)finite_sum->real^1` THEN ASM_REWRITE_TAC[] THEN
  (* the class of the pressure change *)
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) ((bb + &1 / &2) - ns_kap)
                  (\p. (pm':real^(3,2)finite_sum->real^1) p - pm p)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Mcls] THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
    EXISTS_TAC `\n. ns_pmean c g n (\q. ns_st_gr c g us Hs' wpot' wpr' Psi vth n q -
                                        ns_st_gr c g us Hs wpot wpr Psi vth n q)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `(bb + &1 / &2) - ns_kap`;
                   `\n q. ns_st_gr c g us Hs' wpot' wpr' Psi vth n q - ns_st_gr c g us Hs wpot wpr Psi vth n q`]
           (CONJUNCT1 NS_PROP_8_3)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) (pm':real^(3,2)finite_sum->real^1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `pm' = (\p. (pm:real^(3,2)finite_sum->real^1) p + (pm' p - pm p))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ALPHA THEN EXISTS_TAC `(bb + &1 / &2) - ns_kap` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_st_regular c g us Hs' wpot' wpr' Psi vth pm'` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_REGULAR_PM THEN
    MAP_EVERY EXISTS_TAC [`pm:real^(3,2)finite_sum->real^1`; `&2 * ns_aexp (ns69_h c)`; `&9 / &10`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "wpot'" THEN EXPAND_TAC "wpr'" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the row changes with the new pressure *)
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `bb + &1 / &2`; `ns_pf_s1_dw c g us Hs wpot np`;
                 `\n. ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. (pm':real^(3,2)finite_sum->real^1) q - pm q)`]
         NS_PF_S1_DROWS_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ns_Mcls] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `bb:real`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_DW_CLASS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[ETA_AX]];
    BETA_TAC THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
          ==> ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n p$2 =
              ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 +
              drop(ns_cop_r (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 1 2) p) +
              &2 / (fstcart p)$1 * drop(ns_pf_s1_dw c g us Hs wpot np n 1 2 p) +
              drop(ns_cop_z (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 3 2) p) /\
              ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n p$3 =
              ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 +
              drop(ns_cop_r (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 1 3) p) +
              inv((fstcart p)$1) * drop(ns_pf_s1_dw c g us Hs wpot np n 1 3 p) +
              drop(ns_cop_z (ns69_h c) n
                     (\q. ns_pf_s1_dw c g us Hs wpot np n 3 3 q +
                          ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q) q) p)`
  (LABEL_TAC "mr") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs':int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`;
                   `np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `pm':real^(3,2)finite_sum->real^1`; `bb:real`; `n:num`; `p:real^(3,2)finite_sum`]
           NS_PF_S1_MRES_CHANGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [EXPAND_TAC "wpot'" THEN EXPAND_TAC "wpr'" THEN ASM_REWRITE_TAC[] THEN NO_TAC;
             MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `&9 / &10`;
                            `\n. ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1)`;
                            `n:num`] NS_PF_S1_MCLS_SMOOTH) THEN
             ASM_REWRITE_TAC[GSYM ns_Mcls] THEN NO_TAC;
             MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `(bb + &1 / &2) - ns_kap`;
                            `\n. ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c))
                                         (\q. (pm':real^(3,2)finite_sum->real^1) q - pm q)`;
                            `n:num`] NS_PF_S1_MCLS_SMOOTH) THEN
             ASM_REWRITE_TAC[GSYM ns_Mcls] THEN NO_TAC];
      EXPAND_TAC "wpot'" THEN EXPAND_TAC "wpr'" THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* the tangential residual classes *)
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) ((bb + &1 / &2) - ns_kap)
      (\n p. lift(ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n p$2)) /\
    ns_mcls c (ns69g_n0 g) ((bb + &1 / &2) - ns_kap)
      (\n p. lift(ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n p$3))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THENL
     [EXISTS_TAC `\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 +
                              (drop(ns_cop_r (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 1 2) p) +
                               &2 / (fstcart p)$1 * drop(ns_pf_s1_dw c g us Hs wpot np n 1 2 p) +
                               drop(ns_cop_z (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 3 2) p)))`;
      EXISTS_TAC `\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 +
                              (drop(ns_cop_r (ns69_h c) n (ns_pf_s1_dw c g us Hs wpot np n 1 3) p) +
                               inv((fstcart p)$1) * drop(ns_pf_s1_dw c g us Hs wpot np n 1 3 p) +
                               drop(ns_cop_z (ns69_h c) n
                                      (\q. ns_pf_s1_dw c g us Hs wpot np n 3 3 q +
                                           ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\q. pm' q - pm q) q) p)))`] THEN
    ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC NS_PF_MU_MCLS_LADD THEN ASM_REWRITE_TAC[] THEN
       MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `bb + &1 / &2` THEN ASM_REWRITE_TAC[] THEN
       REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC;
       ASM_SIMP_TAC[]]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `(bb + &1 / &2) - ns_kap`;
                   `\n p. lift(ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n p$2)`] NS_PF_RADIAL_MCLS_YMEAN) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `(bb + &1 / &2) - ns_kap`;
                   `\n p. lift(ns_st_mres c g us Hs' wpot' wpr' Psi vth pm' n p$3)`] NS_PF_RADIAL_MCLS_YMEAN) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `min mu ((bb + &1 / &2) - ns_kap)` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs':int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`;
                   `np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `bb:real`; `mu:real`]
           NS_PF_S1_DEFECTS_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_st_defects c g us Hs' wpot' wpr' Psi vth =
                  (\n y. ns_st_defects c g us Hs wpot wpr Psi vth n y +
                         (ns_st_defects c g us Hs' wpot' wpr' Psi vth n y -
                          ns_st_defects c g us Hs wpot wpr Psi vth n y))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CORE_SCLS_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CORE_SCLS_ALPHA THEN EXISTS_TAC `bb + &1 / &2` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC]);;

(* The increments of Step 1.                                                *)
let NS_PF_S1_GSTEP = prove
 (`!(c:ns69ctx) (g:ns69geo) us aw hh cc bb (Hs:int->bool) H12
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (np:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (npr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) (pm':real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     aw <= bb + &1 / &2 /\ hh <= cc /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (bb + &1 / &2) (\lab. np lab m i)) /\
     (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) (bb + &1 / &2) (\lab. npr lab m)) /\
     (!m. ~(m IN Hs) ==> !lab i. np lab m i = (\p. Cx(&0)) /\ npr lab m = (\p. Cx(&0))) /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) cc (\p. pm' p - pm p)
     ==> ns_pf_core_gstep c g us aw hh hh Hs wpot wpr Psi vth pm (Hs UNION H12)
           (\lab m i p. wpot lab m i p + np lab m i p) (\lab m p. wpr lab m p + npr lab m p) Psi vth pm'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_core_gstep; SUBSET_UNION] THEN
  REWRITE_TAC[COMPLEX_ADD_SUB; VECTOR_SUB_REFL; ETA_AX] THEN
  REWRITE_TAC[NS_PF_CORE_MCLS_VIEW_ZERO] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(m:int) IN Hs` THENL
     [MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `bb + &1 / &2` THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int` o
        check (fun th -> is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
                         is_neg(lhand(snd(dest_forall(concl th)))))) THEN
      SIMP_TAC[GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO]];
    X_GEN_TAC `m:int` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(m:int) IN Hs` THENL
     [MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `bb + &1 / &2` THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int` o
        check (fun th -> is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
                         is_neg(lhand(snd(dest_forall(concl th)))))) THEN
      SIMP_TAC[GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO]];
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ALPHA THEN EXISTS_TAC `cc:real` THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_S1_F13_LOADED\n";;

(* ========================================================================= *)
(* Fragment f14: assembly.  Step 1 at a fixed geometry (NS_PF_S1_FIXED: the *)
(* pairs of P9.1 for the residual amplitudes of the correction state, the    *)
(* new waves, F1 and F2, the new residual amplitudes fN, the mean clauses    *)
(* with the new mean pressure, the remainder clause, the increments) and the *)
(* theorem NS_PF_STEP_1 (eventually in the first band: first band >= 8).    *)
(* ========================================================================= *)

let NS_PF_S1_BEXP_FACTS = prove
 (`!j. &7 / &10 <= ns_Bexp j /\ &1 / &2 <= ns_Bexp j /\ ns_Cexp j = ns_Bexp j + &1 / &2 /\
       ns_Hexp j = ns_Cexp j - &2 * ns_kap /\
       &0 < ns_kap /\ ns_kap < &1 / &1000`,
  GEN_TAC THEN REWRITE_TAC[ns_Bexp; ns_Cexp; ns_Hexp; ns_sig; ns_kap] THEN
  MP_TAC(SPEC `j:num` REAL_POS) THEN REAL_ARITH_TAC);;

(* Step 1 at a fixed geometry.                                              *)
let NS_PF_S1_FIXED = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) j (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\ 8 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pulse_solvable c g us /\ ns_pf_s1_p91 c g us /\ ns_pf_s1_f1 c g us /\ ns_pf_s1_f2 c g us /\
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> ?Hs' wpot' wpr' Psi' vth' pm'.
            ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5) (ns_Cexp j - ns_kap)
                              (ns_Cexp j - ns_kap) (ns_Cexp j - ns_kap) Hs' wpot' wpr' Psi' vth' pm' /\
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
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `j:num`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_CORE_CSTATE_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `j:num`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_PF_MEANC2_CLASS_CSTATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the clauses of the old state *)
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ns_cstate] o check (fun th -> can (term_match [] `ns_cstate c g us w0 j Hs wpot wpr Psi vth pm`) (concl th))) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "axis") (CONJUNCTS_THEN2 (LABEL_TAC "wpot1") (CONJUNCTS_THEN2 (LABEL_TAC "wpr1")
   (CONJUNCTS_THEN2 (LABEL_TAC "cnj") (CONJUNCTS_THEN2 (LABEL_TAC "zero") (CONJUNCTS_THEN2 (LABEL_TAC "vamp")
   (CONJUNCTS_THEN2 (LABEL_TAC "Psi") (CONJUNCTS_THEN2 (LABEL_TAC "vth") (CONJUNCTS_THEN2 (LABEL_TAC "pm")
   (CONJUNCTS_THEN2 (LABEL_TAC "mc1") (CONJUNCTS_THEN2 (LABEL_TAC "mc3")
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `mu:real`)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
                       (CONJUNCTS_THEN2 (LABEL_TAC "fcl") (CONJUNCTS_THEN2 (LABEL_TAC "fcnj") (LABEL_TAC "Rold"))))
   (CONJUNCTS_THEN2 (LABEL_TAC "mr2") (CONJUNCTS_THEN2 (LABEL_TAC "mr3") (CONJUNCTS_THEN2 (LABEL_TAC "def")
   (CONJUNCTS_THEN2 (LABEL_TAC "mom") (LABEL_TAC "pres"))))))))))))))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ns_Cexp j = ns_Bexp j + &1 / &2`]) THEN
  (* the pairs of Proposition 9.1 and the new waves *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j`; `Hs:int->bool`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_PAIRS_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`
    (X_CHOOSE_THEN `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`
      (X_CHOOSE_THEN `FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
        (LABEL_TAC "pairs")))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j`; `Hs:int->bool`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_NEW_WAVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "npc") (CONJUNCTS_THEN2 (LABEL_TAC "nprc")
    (CONJUNCTS_THEN2 (LABEL_TAC "vnp") (CONJUNCTS_THEN2 (LABEL_TAC "nfc") (LABEL_TAC "nz"))))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_NEW_CNJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "pairs" (MP_TAC o C MP (CONJ (ASSUME `(m:int) IN Hs`) (ASSUME `&0 < (m:int)`)) o SPEC `m:int`) THEN
    REWRITE_TAC[ns_pf_s1_pair] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "npcnj") (CONJUNCTS_THEN2 (LABEL_TAC "nprcnj") (LABEL_TAC "nfcnj")))] THEN
  MP_TAC(SPEC `Hs:int->bool` NS_PF_S1_H12_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the wave clauses of the new state *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j`;
                 `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `Hs:int->bool`;
                 `ns_pf_s1_H12 Hs`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `ns_pf_s1_np c g us Hs TS`; `ns_pf_s1_npr c g Hs PR`] NS_PF_S1_NEW_WAVE_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN SIMP_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "wpot1'") (CONJUNCTS_THEN2 (LABEL_TAC "wpr1'")
      (CONJUNCTS_THEN2 (LABEL_TAC "cnj'") (CONJUNCTS_THEN2 (LABEL_TAC "zero'") (LABEL_TAC "vamp'"))))))))] THEN
  (* velocity amplitudes in the cut classes *)
  SUBGOAL_THEN
   `!m i. m IN Hs /\ 1 <= i /\ i <= 3
          ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
              ns_wcls_cut c g (ns_lenv c g us) (ns_Bexp j)
                (\lab. ns_vamp c g us (ns_pf_s1_np c g us Hs TS) lab m i)`
  (LABEL_TAC "vcut") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_VAMP_CUT THENL
     [MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`]; MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `ns_Bexp j + &1 / &2`]] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the new state is regular *)
  SUBGOAL_THEN
   `ns_st_regular c g us (Hs UNION ns_pf_s1_H12 Hs)
      (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us Hs TS lab m i p)
      (\lab m p. wpr lab m p + ns_pf_s1_npr c g Hs PR lab m p) Psi vth pm`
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
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j`; `&9 / &10`; `&9 / &10`; `Hs:int->bool`;
                 `ns_pf_s1_np c g us Hs TS`; `Psi:real^(3,2)finite_sum->real^1`;
                 `vth:real^(3,2)finite_sum->real^1`] NS_PF_S1_F1_APPLY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN USE_THEN "axis" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "fmc") (CONJUNCTS_THEN2 (LABEL_TAC "fmcnj") (LABEL_TAC "Rm")))) THEN
  (* F2: old x new and new x new *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `&1 / &2`; `ns_Bexp j`; `Hs:int->bool`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `ns_pf_s1_np c g us Hs TS`] NS_PF_S1_F2_APPLY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1`] THEN USE_THEN "cnj" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_s1_H12] THEN
  DISCH_THEN(X_CHOOSE_THEN `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "foc") (CONJUNCTS_THEN2 (LABEL_TAC "focnj") (LABEL_TAC "Ro")))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j`; `ns_Bexp j`; `Hs:int->bool`; `Hs:int->bool`;
                 `ns_pf_s1_np c g us Hs TS`; `ns_pf_s1_np c g us Hs TS`] NS_PF_S1_F2_APPLY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_s1_H12] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "fsc") (CONJUNCTS_THEN2 (LABEL_TAC "fscnj") (LABEL_TAC "Rs")))) THEN
  (* the new residual amplitudes *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j + &2 / &5`;
                 `ns_Bexp j + &1 / &2 - &3 * ns_kap`; `&1 / &2 + ns_Bexp j - ns_kap`;
                 `ns_Bexp j + ns_Bexp j - ns_kap`; `ns_Bexp j + &9 / &10 - &1 / &2`; `Hs:int->bool`;
                 `FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_FN_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    X_GEN_TAC `k:int` THEN DISCH_TAC THEN
    USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((k:int) IN Hs)`) o SPEC `k:int`) THEN SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "fNc")] THEN
  MP_TAC(ISPECL [`Hs:int->bool`; `FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_FN_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fNcnj") THEN
  (* smoothness of the potentials on the label domains *)
  SUBGOAL_THEN
   `!lab m k. lab IN ns_labels c g /\ 1 <= k /\ k <= 3
              ==> smooth_map_on (ns_Edom c g lab)
                    ((wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k) /\
                  smooth_map_on (ns_Edom c g lab) (ns_pf_s1_np c g us Hs TS lab m k)`
  (LABEL_TAC "sme") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `(m:int) IN Hs` THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `&1`;
                       `\lab:num#(int#int#int)#bool.
                          (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                       `lab:num#(int#int#int)#bool`] NS_PF_S1_CUT_SMOOTH_EDOM);
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `ns_Bexp j + &1 / &2`;
                       `\lab:num#(int#int#int)#bool. ns_pf_s1_np c g us Hs TS lab m k`;
                       `lab:num#(int#int#int)#bool`] NS_PF_S1_CUT_SMOOTH_EDOM)] THEN
      ASM_SIMP_TAC[];
      USE_THEN "zero" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
      USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
      SIMP_TAC[SMOOTH_MAP_ON_CONST]];
    ALL_TAC] THEN
  (* the mean clauses with the new pressure *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs UNION ns_pf_s1_H12 Hs`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_pf_s1_np c g us Hs TS`; `ns_pf_s1_npr c g Hs PR`; `ns_Bexp j`] NS_PF_S1_MEAN_STEP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET_UNION] THEN EXISTS_TAC `mu:real` THEN ASM_REWRITE_TAC[];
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
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_Bexp j`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fs:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `&1 / &2 + ns_Bexp j - ns_kap`; `ns_Bexp j + ns_Bexp j - ns_kap`;
                 `ns_Bexp j + &9 / &10 - &1 / &2`; `pm':real^(3,2)finite_sum->real^1`] NS_PF_S1_R_NEW) THEN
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
        REPEAT STRIP_TAC THEN EXISTS_TAC `ns_Bexp j` THEN ASM_SIMP_TAC[];
        USE_THEN "Rold" ACCEPT_TAC];
      MATCH_MP_TAC NS_PF_STATE_RES_SMOOTH THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "axis" (fun a -> USE_THEN "pax" (fun b -> MESON_TAC[a; b]));
        REPEAT STRIP_TAC THEN EXISTS_TAC `ns_Bexp j + &2 / &5` THEN ASM_SIMP_TAC[]]];
    REWRITE_TAC[ns_pf_s1_flat] THEN STRIP_TAC] THEN
  (* the new state *)
  MAP_EVERY EXISTS_TAC
   [`Hs UNION ns_pf_s1_H12 Hs`;
    `\lab m i p. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p +
                 ns_pf_s1_np c g us Hs TS lab m i p`;
    `\lab m p. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p +
               ns_pf_s1_npr c g Hs PR lab m p`;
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
                                       ns_pf_s1_npr c g Hs PR lab m p`;
                            `pm:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_MCLS_LOCAL THEN
      EXISTS_TAC `\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)` THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC NS_PF_S1_MEANC_SAME THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `\lab m p. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p +
                                       ns_pf_s1_npr c g Hs PR lab m p`;
                            `pm:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `ns_pf_s1_fN Hs FP fo fs fm` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!e k. ns_rmom e (\p. lift(ns_st_meanc c g us (Hs UNION ns_pf_s1_H12 Hs)
                                  (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us Hs TS lab m i p)
                                  Psi vth n p$k)) y =
              ns_rmom e (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$k)) y`
      (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_RMOM_CONG THEN EXISTS_TAC `ns69_h c` THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC NS_PF_S1_MEANC_SAME THEN
        MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                              `\lab m p. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p +
                                         ns_pf_s1_npr c g Hs PR lab m p`;
                              `pm:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] THEN
        ASM_REWRITE_TAC[];
        USE_THEN "mom" (MP_TAC o C MP (CONJ (ASSUME `ns69g_n0 g <= n`) (ASSUME `y IN ns_ztdom (ns69_h c)`)) o
                        SPECL [`n:num`; `y:real^2`]) THEN
        SIMP_TAC[]]];
    MATCH_MP_TAC NS_PF_S1_GSTEP THEN
    MAP_EVERY EXISTS_TAC [`(ns_Bexp j + &1 / &2) - ns_kap`; `ns_Bexp j`] THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    USE_THEN "nz" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* NS_PF_STEP_1: Step 1 of the correction cycle, eventually in the first     *)
(* band.                                                                     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_AND_TAC =
  MATCH_MP_TAC NS_PF_CYCLE_EVENTUALLY_AND THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

let NS_PF_STEP_1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
    ==> ns_eventually_g g (\g'. ns_pf_core_step1 c g' us)`,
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
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] (CONJUNCT1 NS_PROP_7_2)) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_CORE_KP_EVENTUALLY) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_CORE_LLAM0_EVENTUALLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_CYCLE_EVENTUALLY_MONO THEN
  EXISTS_TAC `\g'. ns_pf_s1_p91 c g' us /\ ns_pf_s1_f1 c g' us /\ ns_pf_s1_f2 c g' us /\
                   ns_pulse_solvable c g' us /\
                   (!lab. lab IN ns_labels c g'
                          ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g' us lab) /\
                              ~(ns_lp c g' us lab = &0)) /\
                   (!lab. lab IN ns_labels c g' ==> &0 < ns_llam0 c g' lab) /\
                   (ns69_setup c g' us /\ ns_geo_mean c g' /\ 8 <= ns69g_n0 g')` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g':ns69geo` THEN BETA_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_core_step1] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S1_FIXED THEN ASM_REWRITE_TAC[];
    NS_PF_S1_AND_TAC THEN NS_PF_S1_AND_TAC THEN NS_PF_S1_AND_TAC THEN NS_PF_S1_AND_TAC THEN
    NS_PF_S1_AND_TAC THEN NS_PF_S1_AND_TAC THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_S1_F14_LOADED\n";;

