(* ========================================================================= *)
(* Unit ns_pf_step4: Step 4 of Proposition 9.6, the five-row correction of   *)
(* the three defects (Lemma 8.8), in the exponent-generic form               *)
(* NS_PF_STEP4_GENERIC and the ledger instance NS_PF_STEP_4.                 *)
(*                                                                           *)
(* Ingredients: Lemma 8.8 (ns_pf_rankupd.ml), the covariance classes and     *)
(* VAMP_CUT (ns_pf_covclass.ml), the mean rows and the azimuthal mean class  *)
(* (ns_pf_meanc_rows.ml), the (R) update of a mean update                    *)
(* (ns_pf_step_meanup.ml), and F1 = NS_PF_WAVE_MEANINT (ns_pf_wave_int.ml).  *)
(*                                                                           *)
(* Fragment f0: class bookkeeping helpers and the ledger exponents.         *)
(* ========================================================================= *)

needs "src/ns_pf_step_meanup.ml";;
needs "src/ns_pf_rankupd.ml";;
needs "src/ns_pf_covclass.ml";;
needs "src/ns_pf_meanc_rows.ml";;
(* NS_PF_WAVE_MEANINT (F1).                                                   *)
needs "src/ns_pf_wave_int.ml";;

prioritize_real();;

type_invention_error := true;;

(* Old field plus a change: classes of families of scalar readings.         *)
let NS_PF_S4_MCLS_SPLIT = prove
 (`!(c:ns69ctx) n0 alpha beta gamma (Fo:num->real^(3,2)finite_sum->real) Fn.
     ns69_fixed c /\ 1 <= n0 /\
     ns_mcls c n0 alpha (\n p. lift(Fo n p)) /\ ns_mcls c n0 beta (\n p. lift(Fn n p - Fo n p)) /\
     gamma <= alpha /\ gamma <= beta
     ==> ns_mcls c n0 gamma (\n p. lift(Fn n p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\n p. lift((Fn:num->real^(3,2)finite_sum->real) n p)) =
                (\n p. lift(Fo n p) + lift(Fn n p - Fo n p))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_ADD] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `gamma:real`; `\n p. lift((Fo:num->real^(3,2)finite_sum->real) n p)`;
                 `\n p. lift((Fn:num->real^(3,2)finite_sum->real) n p - Fo n p)`]
         (el 0 (CONJUNCTS NS_PF_CLASSES_PROP_6_6))) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN ASM_MESON_TAC[]);;

(* The same for one global field read in all band charts.                   *)
let NS_PF_S4_MCLS_VIEW_SPLIT = prove
 (`!(c:ns69ctx) n0 a alpha beta gamma (G:real^(3,2)finite_sum->real^N) G'.
     ns69_fixed c /\ 1 <= n0 /\
     ns_Mcls c n0 a alpha G /\ ns_Mcls c n0 a beta (\p. G' p - G p) /\
     gamma <= alpha /\ gamma <= beta
     ==> ns_Mcls c n0 a gamma G'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(G':real^(3,2)finite_sum->real^N) = (\p. G p + (G' p - G p))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ALPHA THEN ASM_MESON_TAC[]);;

(* The exponents of Step 4: H + 1 - 2 kappa and H + 9/10 - 2 kappa reach    *)
(* C_(j+1); H reaches 9/10; H + 1 reaches 19/10.                             *)
let NS_PF_S4_LEDGER = prove
 (`!j. &9 / &10 <= ns_Hexp j /\ &19 / &10 <= ns_Hexp j + &1 /\
       ns_Cexp (SUC j) <= ns_Cexp j + &17 / &100 /\
       ns_Cexp (SUC j) <= ns_Hexp j + &1 - &2 * ns_kap /\
       ns_Cexp (SUC j) <= ns_Hexp j + &9 / &10 - &2 * ns_kap`,
  GEN_TAC THEN MP_TAC(SPEC `j:num` NS_PF_CORE_LEDGER) THEN REAL_ARITH_TAC);;


(* ========================================================================= *)
(* Fragment f1: the new state of Step 4 at generic exponents.  Given a      *)
(* generalized state (bw, cE, cEa, cD), mean increments (dv, dPsi, pm')     *)
(* with the classes of Lemma 8.8 at alpha = cD and an (R) clause for the    *)
(* new state at class bw', the new state is a correction state of every     *)
(* ledger stage j below (bw', min cE (cD + 1 - 2k), cD + 9/10 - 2k), and   *)
(* the increments form a generalized step (aw, cD, cD) for every aw.       *)
(* Pure class bookkeeping.                                                   *)
(* ========================================================================= *)

let NS_PF_S4_NEWSTATE_GEN = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 bw cE cEa cD bw' aw (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1)
    (dv:real^(3,2)finite_sum->real^1) (dPsi:real^(3,2)finite_sum->real^1)
    (pm':real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &9 / &10 <= cD /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm /\
     (!p. (fstcart p)$1 = &0 ==> dv p = vec 0 /\ dPsi p = vec 0 /\ pm' p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) cD dv /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) cD dPsi /\
     ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) cD (\p. pm' p - pm p) /\
     ns_scls (ns69_h c) (ns69g_n0 g) (cD + &9 / &10 - &2 * ns_kap)
       (ns_st_defects c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p)) /\
     (?mu. ns_mcls c (ns69g_n0 g) mu
             (ns_st_gr c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p))) /\
     ns_mcls c (ns69g_n0 g) (cD + &1)
       (\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$1 -
                   ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
     ns_mcls c (ns69g_n0 g) cD
       (\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$3 -
                   ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
     ns_mcls c (ns69g_n0 g) (cD + &1 - &2 * ns_kap)
       (\n p. lift(ns_st_mres c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' n p$2 -
                   ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) /\
     ns_mcls c (ns69g_n0 g) (cD + &1 - &2 * ns_kap)
       (\n p. lift(ns_st_mres c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' n p$3 -
                   ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm' p =
                ns_pmean c g n (ns_st_gr c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) n) p) /\
     (!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
            ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$2)) y =
                &0 /\
                ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$3)) y =
                &0) /\
     (?f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
        (!m i. m IN Hs /\ 1 <= i /\ i <= 3
               ==> ns_wcls_cut c g (ns_lenv c g us) bw' (\lab. f lab m i)) /\
        (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
        (!l N. ALL (\i. 1 <= i /\ i <= 4) l
               ==> ?C. !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                           ==> norm(iterated_partial l
                                      (ns_phys (ns69_h c)
                                         (\z y. ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p)
                                                          (\p. vth p + dv p) pm' z y -
                                                ns_amean (ns_st_res c g us Hs wpot wpr (\p. Psi p + dPsi p)
                                                                    (\p. vth p + dv p) pm') z y -
                                                ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
                                                              f z y))
                                      z)
                               <= C * ns_qq (ns69_h c) z pow N))
     ==> (!j. ns_Bexp j <= bw' /\ ns_Cexp j <= min cE (cD + &1 - &2 * ns_kap) /\
              ns_Cexp j <= cD + &9 / &10 - &2 * ns_kap
              ==> ns_cstate c g us w0 j Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm') /\
         ns_pf_core_gstep c g us aw cD cD
                          Hs wpot wpr Psi vth pm Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm'`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `Psi' = \p:real^(3,2)finite_sum. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p` THEN
  ABBREV_TAC `vth' = \p:real^(3,2)finite_sum. (vth:real^(3,2)finite_sum->real^1) p + dv p` THEN
  REWRITE_TAC[ns_pf_core_gstate; ns_cstate; ns_pf_core_gstep] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. (Psi':real^(3,2)finite_sum->real^1) p - Psi p) = dPsi /\
                (\p:real^(3,2)finite_sum. (vth':real^(3,2)finite_sum->real^1) p - vth p) = dv`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Psi'"; "vth'"] THEN REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!p:real^(3,2)finite_sum. (fstcart p)$1 = &0
                 ==> (Psi':real^(3,2)finite_sum->real^1) p = vec 0 /\
                     (vth':real^(3,2)finite_sum->real^1) p = vec 0 /\
                     (pm':real^(3,2)finite_sum->real^1) p = vec 0` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Psi'"; "vth'"] THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[VECTOR_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10)
                  (Psi':real^(3,2)finite_sum->real^1) /\
                ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) (vth':real^(3,2)finite_sum->real^1) /\
                ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) (pm':real^(3,2)finite_sum->real^1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_S4_MCLS_VIEW_SPLIT THENL
     [MAP_EVERY EXISTS_TAC [`&9 / &10`; `cD:real`; `Psi:real^(3,2)finite_sum->real^1`];
      MAP_EVERY EXISTS_TAC [`&9 / &10`; `cD:real`; `vth:real^(3,2)finite_sum->real^1`];
      MAP_EVERY EXISTS_TAC [`&9 / &10`; `cD:real`; `pm:real^(3,2)finite_sum->real^1`]] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) (&19 / &10)
      (\n p. lift(ns_st_meanc c g us (Hs:int->bool)
                    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                    (Psi':real^(3,2)finite_sum->real^1) (vth':real^(3,2)finite_sum->real^1) n p$1)) /\
    ns_mcls c (ns69g_n0 g) (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi' vth' n p$3))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_S4_MCLS_SPLIT THENL
     [MAP_EVERY EXISTS_TAC [`&19 / &10`; `cD + &1`;
                            `\n p. ns_st_meanc c g us Hs wpot Psi vth n p$1`];
      MAP_EVERY EXISTS_TAC [`&9 / &10`; `cD:real`;
                            `\n p. ns_st_meanc c g us Hs wpot Psi vth n p$3`]] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ns_mcls c (ns69g_n0 g) (ns_Cexp j)
        (\n p. lift(ns_st_mres c g us (Hs:int->bool)
                      (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                      (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
                      Psi' vth' (pm':real^(3,2)finite_sum->real^1) n p$2)) /\
      ns_mcls c (ns69g_n0 g) (ns_Cexp j)
        (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi' vth' pm' n p$3))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_PF_S4_MCLS_SPLIT THENL
       [MAP_EVERY EXISTS_TAC [`cE:real`; `cD + &1 - &2 * ns_kap`;
                              `\n p. ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2`];
        MAP_EVERY EXISTS_TAC [`cE:real`; `cD + &1 - &2 * ns_kap`;
                              `\n p. ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3`]] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ns_Cexp j <= min cE (cD + &1 - &2 * ns_kap)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_scls (ns69_h c) (ns69g_n0 g) (ns_Cexp j)
                    (ns_st_defects c g us (Hs:int->bool)
                       (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                       (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
                       (Psi':real^(3,2)finite_sum->real^1) (vth':real^(3,2)finite_sum->real^1))` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_CORE_SCLS_ALPHA THEN EXISTS_TAC `cD + &9 / &10 - &2 * ns_kap` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
                    STRIP_ASSUME_TAC o check (fun th -> is_exists(concl th) &&
                       can (find_term (fun t -> t = `ns_wave_field`)) (concl th) &&
                       can (find_term (fun t -> t = `Psi':real^(3,2)finite_sum->real^1`)) (concl th))) THEN
    EXISTS_TAC `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `bw':real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(m:int) i. m IN (Hs:int->bool) /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) aw
                 (\lab p. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p -
                           wpot lab m i p)) /\
    (!m:int. m IN Hs
         ==> ns_wcls_cut c g (ns_lenv c g us) aw
               (\lab p. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p -
                         wpr lab m p))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_REFL; GSYM COMPLEX_VEC_0; NS_PF_CORE_WCLS_CUT_ZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ========================================================================= *)
(* Fragment f2: F1 (NS_PF_WAVE_MEANINT) at one geometry, eventually; the    *)
(* mean-row changes of a mean update in chart form (the F1 hypotheses on    *)
(* the stream increment follow from the Lemma 8.8 row classes).             *)
(* ========================================================================= *)

let ns_pf_s4_f1 = new_definition
 `ns_pf_s4_f1 (c:ns69ctx) (g:ns69geo) us <=>
   !alpha mu mu0 (Hs:int->bool)
                (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1).
                 FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
                 (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                        ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. wpot lab m i) /\
                            ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us wpot lab m i)) /\
                 (!lab m i p. wpot lab (--m) i p = cnj(wpot lab m i p)) /\
                 ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
                 ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
                 ns_mcls c (ns69g_n0 g) (mu + &1)
                   (\n p. lift(--drop(ns_cop_z (ns69_h c) n
                                        (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p))) /\
                 ns_mcls c (ns69g_n0 g) mu
                   (\n p. lift(drop(ns_cop_r (ns69_h c) n
                                      (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) +
                               drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) /
                               (fstcart p)$1)) /\
                 (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0)
                 ==> let h = ns69_h c in
                     let W = ns_gcurl h (ns_wave_pot c g us Hs wpot) in
                     let V = \z y. ns_gcurl h (\z y. drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                                   drop(dv(pastecart (ns_mer z) y)) % ns_eth (fstcart z) in
                     ?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
                       (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                              ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + mu - &1 / &2)
                                    (\lab. f' lab m i)) /\
                       (!lab m i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
                       (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                              ==> ?C. !z. z IN ns_local_domain h (ns_bQ (ns69g_n0 g) / &2)
                                          ==> norm(iterated_partial l
                                                (ns_phys h (\z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) +
                                                                 vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y) -
                                                                 ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f' z y))
                                                z)
                                              <= C * ns_qq h z pow N) /\
                       smooth_map_on (ns_local_domain h (ns_bQ (ns69g_n0 g) / &2))
                                     (ns_phys h (\z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) +
                                                                 vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y) -
                                                                 ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f' z y))`;;

let NS_PF_S4_F1_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pf_s4_f1 c g' us)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_WAVE_MEANINT) THEN
  REWRITE_TAC[ns_pf_s4_f1]);;

(* The meridional and axial mean rows of a mean update: changes in chart    *)
(* form (NS_PF_MEANC_ROWS for both states, linearity of the chart          *)
(* operators, NS_PF_MU_COPS_ADD_LOC).                                       *)
let NS_PF_S4_ROWS_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (pm':real^(3,2)finite_sum->real^1)
    a1 a2 n (p:real^(3,2)finite_sum).
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm' /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) a1 Psi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) a2 dPsi /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$1 -
         ns_st_meanc c g us Hs wpot Psi vth n p$1 =
         --drop(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) /\
         ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$3 -
         ns_st_meanc c g us Hs wpot Psi vth n p$3 =
         drop(ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) +
         drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) / (fstcart p)$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open (ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MEANC_ROWS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p`;
                 `\p. (vth:real^(3,2)finite_sum->real^1) p + dv p`;
                 `pm':real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_MEANC_ROWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_3] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c))
                  (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (Psi:real^(3,2)finite_sum->real^1)) /\
                smooth_map_on (ns_ldom (ns69_h c))
                  (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `a1:real`;
                   `Psi:real^(3,2)finite_sum->real^1`; `n:num`] NS_PF_SB_MCLS_VIEW) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `a2:real`;
                   `dPsi:real^(3,2)finite_sum->real^1`; `n:num`] NS_PF_SB_MCLS_VIEW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_ldom (ns69_h c)`;
                 `ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (Psi:real^(3,2)finite_sum->real^1)`;
                 `ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)`;
                 `ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2)
                    (\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p)`;
                 `p:real^(3,2)finite_sum`] NS_PF_MU_COPS_ADD_LOC) THEN
  ASM_REWRITE_TAC[NS_PF_CORE_VIEW_ADD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[DROP_ADD; DROP_NEG] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f3: the core of Step 4 at one geometry: Lemma 8.8 at alpha = cD *)
(* (five-row correction of the three defects), the cross waves of the mean  *)
(* increments by F1, the (R) update NS_PF_TOOLS_MEAN_UPDATE_R, and the new  *)
(* state by NS_PF_S4_NEWSTATE_GEN.                                           *)
(* ========================================================================= *)

let NS_PF_S4_CORE = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 bw cE cEa cD aw (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\ 6 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_pf_s4_f1 c g us /\ &9 / &10 <= cD /\
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> ?Hs' wpot' wpr' Psi' vth' pm'.
           (!j. ns_Bexp j <= min bw cD /\ ns_Cexp j <= min cE (cD + &1 - &2 * ns_kap) /\
                ns_Cexp j <= cD + &9 / &10 - &2 * ns_kap
                ==> ns_cstate c g us w0 j Hs' wpot' wpr' Psi' vth' pm') /\
           ns_pf_core_gstep c g us aw cD cD Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup; ns_geo_base] THEN
    MESON_TAC[NS_PF_CYCLE_SLOT_R0; ARITH_RULE `4 <= n ==> 1 <= n`];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  (* the old state: regularity and the azimuthal mean class *)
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
  FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns_pf_core_gstate`)) (concl th))) THEN
  REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `!m i. 1 <= i /\ i <= 3
          ==> ns_wcls c g (ns_lenv c g us) (&1 / &2) (\lab. ns_vamp c g us wpot lab m i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the covariance classes *)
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
  (* Lemma 8.8 at alpha = cD *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `cD:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`] NS_LEMMA_8_8) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dv:real^(3,2)finite_sum->real^1`
   (X_CHOOSE_THEN `dPsi:real^(3,2)finite_sum->real^1`
   (X_CHOOSE_THEN `pm':real^(3,2)finite_sum->real^1`
     (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))))) THEN
  SUBGOAL_THEN `!p:real^(3,2)finite_sum. (fstcart p)$1 = &0
                 ==> (dv:real^(3,2)finite_sum->real^1) p = vec 0 /\
                     (dPsi:real^(3,2)finite_sum->real^1) p = vec 0 /\
                     (pm':real^(3,2)finite_sum->real^1) p = vec 0` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[REAL_LT_REFL]; ALL_TAC] THEN
  (* the classes of the new mean fields *)
  SUBGOAL_THEN
   `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10)
      (\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10)
      (\p. (vth:real^(3,2)finite_sum->real^1) p + dv p) /\
    ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) (pm':real^(3,2)finite_sum->real^1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_S4_MCLS_VIEW_SPLIT THENL
     [MAP_EVERY EXISTS_TAC [`&9 / &10`; `cD:real`; `Psi:real^(3,2)finite_sum->real^1`];
      MAP_EVERY EXISTS_TAC [`&9 / &10`; `cD:real`; `vth:real^(3,2)finite_sum->real^1`];
      MAP_EVERY EXISTS_TAC [`&9 / &10`; `cD:real`; `pm:real^(3,2)finite_sum->real^1`]] THEN
    REWRITE_TAC[VECTOR_ARITH `(a + b) - a:real^N = b`; ETA_AX] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!G:real^(3,2)finite_sum->real^1.
      G IN {(\p. Psi p + dPsi p), (\p. vth p + dv p), pm'}
      ==> smooth_map_on (ns_creg c g) G /\
          (!p a. p IN ns_creg c g /\ ns_zvec a ==> G (ns_tshift a p) = G p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`;
                     `\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p`] NS_PF_CORE_MCLS_CREG);
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_aexp (ns69_h c)`; `&9 / &10`;
                     `\p. (vth:real^(3,2)finite_sum->real^1) p + dv p`] NS_PF_CORE_MCLS_CREG);
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `&2 * ns_aexp (ns69_h c)`; `&9 / &10`;
                     `pm':real^(3,2)finite_sum->real^1`] NS_PF_CORE_MCLS_CREG)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_st_regular c g us Hs wpot wpr (\p. Psi p + dPsi p) (\p. vth p + dv p) pm'` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_st_regular] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the F1 hypotheses on the stream increment *)
  SUBGOAL_THEN
   `ns_mcls c (ns69g_n0 g) (cD + &1)
      (\n p. lift(--drop(ns_cop_z (ns69_h c) n
                           (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p))) /\
    ns_mcls c (ns69g_n0 g) cD
      (\n p. lift(drop(ns_cop_r (ns69_h c) n
                         (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) +
                  drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) / (fstcart p)$1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_MR_MCLS_LOCAL THENL
     [EXISTS_TAC `\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$1 -
                             ns_st_meanc c g us Hs wpot Psi vth n p$1)`;
      EXISTS_TAC `\n p. lift(ns_st_meanc c g us Hs wpot (\p. Psi p + dPsi p) (\p. vth p + dv p) n p$3 -
                             ns_st_meanc c g us Hs wpot Psi vth n p$3)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                   `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`;
                   `&9 / &10`; `cD:real`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_S4_ROWS_DIFF) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* F1: the cross waves of the mean increments *)
  FIRST_ASSUM(MP_TAC o SPECL [`&1 / &2`; `cD:real`; `cD:real`; `Hs:int->bool`;
                               `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                               `dPsi:real^(3,2)finite_sum->real^1`; `dv:real^(3,2)finite_sum->real^1`] o
                 REWRITE_RULE[ns_pf_s4_f1] o
                 check (fun th -> can (find_term (fun t -> t = `ns_pf_s4_f1`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `&1 / &2 + &1 / &2 = &1`] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC NS_PF_VAMP_CUT THEN
        MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
                           STRIP_ASSUME_TAC) THEN
  (* the old (R) family *)
  FIRST_X_ASSUM(X_CHOOSE_THEN `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`
                  STRIP_ASSUME_TAC o check (fun th -> is_exists(concl th) &&
                     can (find_term (fun t -> t = `ns_wave_field`)) (concl th) &&
                     can (find_term (fun t -> t = `ns_st_res c g us Hs wpot wpr Psi vth pm`)) (concl th))) THEN
  (* the (R) update *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `bw:real`; `&1 / &2 + cD - &1 / &2`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                `dv:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`;
                `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
         NS_PF_TOOLS_MEAN_UPDATE_R) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
  (* the new state *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `bw:real`; `cE:real`; `cEa:real`; `cD:real`; `min bw (&1 / &2 + cD - &1 / &2)`; `aw:real`;
                `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `dv:real^(3,2)finite_sum->real^1`;
                `dPsi:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`]
         NS_PF_S4_NEWSTATE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                        `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                        `\p. (Psi:real^(3,2)finite_sum->real^1) p + dPsi p`;
                        `\p. (vth:real^(3,2)finite_sum->real^1) p + dv p`; `pm':real^(3,2)finite_sum->real^1`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_Bexp j <= min bw cD` THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f4: the results.  NS_PF_STEP4_GENERIC (exponent-generic Step 4): *)
(* for all large first bands, by NS_PF_S4_CORE; NS_PF_STEP_4 (the ledger     *)
(* instance) with j' = SUC j and aw = B_j+1/2-k.                             *)
(* ========================================================================= *)

let NS_PF_STEP4_GENERIC = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
    ==> ns_eventually_g g
          (\g'. !w0 bw cE cEa cD aw Hs wpot wpr Psi vth pm.
                  ns_pf_cycle_good c g' us w0 /\ &9 / &10 <= cD /\
                  ns_pf_core_gstate c g' us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
                  ==> ?Hs' wpot' wpr' Psi' vth' pm'.
                        (!j. ns_Bexp j <= min bw cD /\
                             ns_Cexp j <= min cE (cD + &1 - &2 * ns_kap) /\
                             ns_Cexp j <= cD + &9 / &10 - &2 * ns_kap
                             ==> ns_cstate c g' us w0 j Hs' wpot' wpr' Psi' vth' pm') /\
                        ns_pf_core_gstep c g' us aw cD cD Hs wpot wpr Psi vth pm
                                         Hs' wpot' wpr' Psi' vth' pm')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CORE_LLAM0_EVENTUALLY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CORE_KP_EVENTUALLY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_S4_F1_EVENTUALLY) THEN
  REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "f1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "kp")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N3:num` (LABEL_TAC "lam")) THEN
  EXISTS_TAC `MAX 6 (MAX (ns69g_n0 g) (MAX N1 (MAX N2 N3)))` THEN
  REWRITE_TAC[NS_PF_CYCLE_MAX_LE] THEN X_GEN_TAC `n1:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_setup c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CYCLE_SETUP_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 (ns69g_with_n0 g n1) /\ &0 < us` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c (ns69g_with_n0 g n1) us` THEN
    REWRITE_TAC[ns69_setup; ns_geo_base; ns_slot_system] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_s4_f1 c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [REMOVE_THEN "f1" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c (ns69g_with_n0 g n1)
          ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c (ns69g_with_n0 g n1) us lab) /\
              ~(ns_lp c (ns69g_with_n0 g n1) us lab = &0)`
  ASSUME_TAC THENL
   [REMOVE_THEN "kp" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c (ns69g_with_n0 g n1) ==> &0 < ns_llam0 c (ns69g_with_n0 g n1) lab`
  ASSUME_TAC THENL
   [REMOVE_THEN "lam" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_S4_CORE THEN EXISTS_TAC `cEa:real` THEN
  ASM_REWRITE_TAC[NS_PF_CYCLE_GEO_MEAN_WITH_N0; NS_PF_LABELS_WITH_N0] THEN
  MATCH_MP_TAC NS_PF_CORE_ENVELOPE_FACTS THEN ASM_REWRITE_TAC[]);;

let NS_PF_STEP_4 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
    ==> ns_eventually_g g (\g'. ns_pf_core_step4 c g' us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_STEP4_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] NS_PF_CYCLE_EVENTUALLY_MONO) THEN
  X_GEN_TAC `g':ns69geo` THEN REWRITE_TAC[ns_pf_core_step4] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC (`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` ::
                       `j:num` :: ns_pf_core_st6 "") THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    ([`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
      `ns_Bexp j + &2 / &5 - ns_kap`; `ns_Cexp j + &17 / &100`; `ns_Cexp j + &17 / &100`;
      `ns_Hexp j`; `ns_Bexp j + &1 / &2 - ns_kap`] @ ns_pf_core_st6 "")) THEN
  MP_TAC(SPEC `j:num` NS_PF_CORE_LEDGER) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Hs':int->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Psi':real^(3,2)finite_sum->real^1` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `vth':real^(3,2)finite_sum->real^1` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `pm':real^(3,2)finite_sum->real^1` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `SUC j`) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[REAL_LE_MIN] THEN ASM_REAL_ARITH_TAC);;

