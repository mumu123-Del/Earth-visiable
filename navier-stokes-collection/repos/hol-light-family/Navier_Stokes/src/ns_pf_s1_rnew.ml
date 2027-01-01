(* ========================================================================= *)
(* Unit ns_pf_s1_rnew (used by ns_pf_step1 and by the cycle initialization  *)
(* ns_pf_step_init): the remainder clause (R) after a wave update by the    *)
(* particular corrections of Proposition 9.1.  For a regular state with     *)
(* symmetric harmonics Hs and residual amplitudes f, the pairs               *)
(* (pulse solutions restricted to the label domains, P9.1 corrections) give *)
(* the new waves ns_pf_s1_np / npr and the new residual amplitudes          *)
(* ns_pf_s1_fN (P9.1 remainders, F2 old x new, F1 mean x new, F2 self); the  *)
(* new flat remainder follows from the old one (NS_PF_S1_R_NEW, generic in  *)
(* the old state; the update identity NS_PF_S1_R_OFFAXIS off the axis).     *)
(* Fragments: f0 bodies of the eventual statements used, f1 P9.1 with named *)
(* corrections, f2 restriction to the label domains, f3 pairs and new       *)
(* waves, f6 angular means along orbits, f7 pair sums, f8 the update        *)
(* identity, f9 flat fields and the axis, f10 the field-level Lemma 9.2     *)
(* forms.                                                                   *)
(* ========================================================================= *)

needs "src/ns_pf_s1_resupd.ml";;
needs "src/ns_pf_wavecurl.ml";;
needs "src/ns_pf_wave_int.ml";;
needs "src/ns_pf_step_tools.ml";;
needs "src/ns_pf_step_meanup.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The body of an eventual statement                                         *)
(*   !c g us. ns69_setup c g us ==> ns_eventually_g g (\g'. B g')           *)
(* as a new predicate name c g us = B g (the body is read off the theorem    *)
(* itself).                                                                  *)
(* ------------------------------------------------------------------------- *)

let ns_pf_s1_mk_body name th =
  let vs, bod = strip_forall (concl th) in
  let cons = snd(dest_imp bod) in
  let lam = rand cons in
  let g' = bndvar lam and b = body lam in
  let gv = el 1 vs in
  let b' = vsubst [gv, g'] b in
  let ty = itlist (fun v ty -> mk_fun_ty (type_of v) ty) vs bool_ty in
  new_definition (mk_eq(list_mk_comb(mk_var(name, ty), vs), b'));;

let ns_pf_s1_p91 = ns_pf_s1_mk_body "ns_pf_s1_p91" NS_PROP_9_1;;
let ns_pf_s1_f1 = ns_pf_s1_mk_body "ns_pf_s1_f1" NS_PF_WAVE_MEANINT;;
let ns_pf_s1_f2 = ns_pf_s1_mk_body "ns_pf_s1_f2" NS_PF_WAVE_WWINT;;
let ns_pf_s1_f4 = ns_pf_s1_mk_body "ns_pf_s1_f4" NS_PF_CORE_AMEAN_WAVE;;

(* The eventual forms, from the statements of the units loaded above.       *)
let NS_PF_S1_EV_TAC th def =
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] th) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] NS_PF_CYCLE_EVENTUALLY_MONO) THEN
  REWRITE_TAC[def];;

let NS_PF_S1_P91_EV = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pf_s1_p91 c g' us)`,
  NS_PF_S1_EV_TAC NS_PROP_9_1 ns_pf_s1_p91);;

let NS_PF_S1_F1_EV = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pf_s1_f1 c g' us)`,
  NS_PF_S1_EV_TAC NS_PF_WAVE_MEANINT ns_pf_s1_f1);;

let NS_PF_S1_F2_EV = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pf_s1_f2 c g' us)`,
  NS_PF_S1_EV_TAC NS_PF_WAVE_WWINT ns_pf_s1_f2);;

let NS_PF_S1_F4_EV = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us ==> ns_eventually_g g (\g'. ns_pf_s1_f4 c g' us)`,
  NS_PF_S1_EV_TAC NS_PF_CORE_AMEAN_WAVE ns_pf_s1_f4);;

print_string "NS_PF_S1_RNEW_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: Proposition 9.1 at a fixed geometry, with named particular  *)
(* corrections.  For the grouped harmonic pair m, -m with source f and      *)
(* pulse solution (t, pr), the new potentials ns_pf_s1_cut (curl potentials *)
(* C = i n x t / (k m |n|^2) times the pulse cutoff psi(v / L_s)), the new  *)
(* pressures ns_pf_s1_cpr and the conjugate-pair source ns_pf_s1_fm.        *)
(* ========================================================================= *)

let ns_pf_s1_cut = new_definition
 `ns_pf_s1_cut (c:ns69ctx) (g:ns69geo) us
               (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (m:int) =
    \lab (k:int) i p.
      if k = m
      then Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
           ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) (ns_lnorm c g us lab p)
                      (\k'. t lab k' p) i
      else cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) *
               ns_curlpot (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) (ns_lnorm c g us lab p)
                          (\k'. t lab k' p) i)`;;

let ns_pf_s1_cpr = new_definition
 `ns_pf_s1_cpr (c:ns69ctx) (g:ns69geo)
               (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) (m:int) =
    \lab (k:int) p.
      if k = m
      then Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * pr lab p
      else cnj(Cx(ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) * pr lab p)`;;

let ns_pf_s1_fm = new_definition
 `ns_pf_s1_fm (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (m:int) =
    \lab (k:int) i p. if k = m then f lab i p else cnj(f lab i p)`;;

(* The remainder bracket of Proposition 9.1 (linearized residual of the     *)
(* particular correction plus the cancelled source, minus the new source).  *)
let ns_pf_s1_linrem = new_definition
 `ns_pf_s1_linrem (c:ns69ctx) (g:ns69geo) us (m:int)
                  (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
                  (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
                  (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
                  (f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) =
    \z y. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                  (ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_s1_cut c g us t m)))
                  (ns_wave_pr c g us {m, --m} (ns_pf_s1_cpr c g pr m)) z y +
          ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_s1_fm f m) z y -
          ns_wave_field c g us {m, --m} (&2 * ns_aexp (ns69_h c) + &1 / &2) f' z y`;;

(* The hypotheses of Proposition 9.1 on the pulse solution.                 *)
let ns_pf_s1_p91hyp = new_definition
 `ns_pf_s1_p91hyp (c:ns69ctx) (g:ns69geo) us alpha (m:int)
                  (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
                  (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
                  (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) <=>
    (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i)) /\
    (!lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
             &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
             ==> ns_pulse_eq c g us lab m (t lab) (pr lab) (f lab) p) /\
    (!i. 1 <= i /\ i <= 3 ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. t lab i)) /\
    ns_wcls c g (ns_lenv c g us) (alpha + &1 / &2) pr /\
    (!lab. (!i. ns_zper (t lab i)) /\ ns_zper (pr lab)) /\
    (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
             ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
               closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
             ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
    (!lab p. lab IN ns_labels c g /\ ~(p IN ns_Edom c g lab)
             ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0)) /\
    (!lab. lab IN ns_labels c g ==> (!i. ns_cdesc c lab (t lab i)) /\ ns_cdesc c lab (pr lab))`;;

let NS_PF_S1_WAVE_PR_ABS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex).
     ns_wave_pr c g us Hs wpr =
     (\z y. lift(sum (ns_labs_at c g z y)
                  (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) *
                         sum Hs (\m. Re(wpr lab m (ns_lpt2 (ns69_h c) (ns_lband lab) z y) *
                                        cexp(ii * Cx(ns_kmphase c g us lab m z y)))))))`,
  REWRITE_TAC[FUN_EQ_THM; ns_wave_pr]);;

(* Proposition 9.1 at a fixed geometry, with the named corrections.         *)
let NS_PF_S1_P91_USE = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns_pf_s1_p91 c g us
     ==> !alpha (m:int) (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
          (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
          (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
          ~(m = &0) /\ ns_pf_s1_p91hyp c g us alpha m f t pr
          ==> (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                           (\lab. ns_pf_s1_cut c g us t m lab k i)) /\
              (!k. k IN {m, --m}
                   ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                         (\lab. ns_pf_s1_cpr c g pr m lab k)) /\
              (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                     ==> ns_wcls c g (ns_lenv c g us) alpha
                           (\lab. ns_vamp c g us (ns_pf_s1_cut c g us t m) lab k i)) /\
              (?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
                 (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                        ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - &3 * ns_kap)
                              (\lab. f' lab k i)) /\
                 (!lab i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
                 (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                        ==> ?C. !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                                    ==> norm(iterated_partial l
                                               (ns_phys (ns69_h c) (ns_pf_s1_linrem c g us m t pr f f')) z)
                                        <= C * ns_qq (ns69_h c) z pow N) /\
                 smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
                               (ns_phys (ns69_h c) (ns_pf_s1_linrem c g us m t pr f f')))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_p91] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_p91hyp] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`alpha:real`; `m:int`; `{m:int, --m}`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
     `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
     `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ns_pf_s1_cut; ns_pf_s1_cpr; ns_pf_s1_fm; ns_pf_s1_linrem; NS_PF_S1_WAVE_PR_ABS]);;

print_string "NS_PF_S1_RNEW_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the pulse solutions of Proposition 7.2 (ns_pulse_solvable)  *)
(* restricted to the label domains satisfy the hypotheses of Proposition    *)
(* 9.1.  The restriction keeps the pulse equation on the closed label       *)
(* domain (the transport derivative is local), the classes, the periodicity *)
(* and the descent: the label domains are invariant under the descent      *)
(* shifts once the levels i(n) are nondecreasing (first band >= 8).         *)
(* ========================================================================= *)

(* i(n) is nondecreasing from band 4 on.  Copied from NS_PF_COV_XN_MONO1,   *)
(* NS_PF_COV_XN_MONO and NS_PF_COV_ILEV_MONO of unit ns_pf_cov (in turn     *)
(* adapted from unit ns_pf_phase), renamed.                                 *)
let NS_PF_S1_XN_MONO1 = prove
 (`!h k. &0 <= h /\ h <= &1 /\ 4 <= k
         ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
             ns_bQ (k + 1) rpow (--(&1 + h)) / ns_bS (k + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_LABELS_BQ_RPOW; ns_bS; REAL_POW_ADD; GSYM REAL_OF_NUM_ADD; REAL_POW_1] THEN
  MP_TAC(SPEC `h:real` NS_PF_LABELS_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&2 rpow (&1 + h)`, `ga:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 <= &k` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SPEC_TAC(`&k`, `x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ga pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_LABELS_DIV_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x + &1) pow 2 <= ga * x pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * x pow 2 <= ga * x pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * x <= x * x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ga pow k * (x + &1) pow 2 <= ga pow k * ga * x pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; REAL_ARITH_TAC]);;

let NS_PF_S1_XN_MONO = prove
 (`!h k d. &0 <= h /\ h <= &1 /\ 4 <= k
           ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
               ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; REAL_LE_REFL] THEN
  DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN MATCH_MP_TAC NS_PF_S1_XN_MONO1 THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let NS_PF_S1_ILEV_MONO = prove
 (`!h m1 m2. &0 <= h /\ h <= &1 /\ 4 <= m1 /\ m1 <= m2 ==> ns_ilev h m1 <= ns_ilev h m2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `m1:num`] NS_PF_LABELS_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m2:num`] NS_PF_LABELS_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m1:num`; `m2 - m1:num`] NS_PF_S1_XN_MONO) THEN
  SUBGOAL_THEN `m1 + (m2 - m1) = m2 /\ 4 <= m2` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LT_SUC_LE] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_ilev h m1) < ns_Tg pow (SUC(ns_ilev h m2))` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LT; REAL_NOT_LT] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN
  ASM_REWRITE_TAC[] THEN MP_TAC NS_PF_LABELS_TG THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Shift invariance of the open rectangles and of the label domains.        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_ORECT_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) w lab (H:real^2) s.
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) s)
     ==> (H + s IN ns_orect c g w lab <=> H IN ns_orect c g w lab)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `e = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  DISCH_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATCH_MP LINEAR_ADD (SPEC `e:num` NS_PF_CLASSES_JPOW_LINEAR)] THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`xi:real`; `et:real`] THENL
   [EXISTS_TAC `k - ns_Jpow e (s:real^2)`; EXISTS_TAC `k + ns_Jpow e (s:real^2)`] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN VECTOR_ARITH_TAC);;

let NS_PF_S1_EDOM_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab s (p:real^(3,2)finite_sum).
     ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) s)
     ==> (ns_tshift s p IN ns_Edom c g lab <=> p IN ns_Edom c g lab)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Edom; IN_ELIM_THM; NS_PF_CLASSES_TSHIFT_LDOM] THEN
  REWRITE_TAC[ns_tshift; SNDCART_PASTECART] THEN ASM_SIMP_TAC[NS_PF_S1_ORECT_SHIFT]);;

(* The shifts of the descent clause become integral at the label's level.   *)
let NS_PF_S1_CDESC_SHIFT = prove
 (`!(c:ns69ctx) lab n k.
     ns69_fixed c /\ 8 <= ns_lband lab /\ ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\ ns_zvec k
     ==> ns_zvec (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                          (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 <= ns69_h c /\ ns69_h c <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `l = ns_lband lab` THEN
  SUBGOAL_THEN `ns_clev (ns69_h c) l <= ns_ilev (ns69_h c) l /\
                ns_clev (ns69_h c) n <= ns_ilev (ns69_h c) l` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_clev] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_S1_ILEV_MONO THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = ns_clev (ns69_h c) n - ns_clev (ns69_h c) l` THEN
  ABBREV_TAC `e = ns_ilev (ns69_h c) l - ns_clev (ns69_h c) l` THEN
  SUBGOAL_THEN `((e:num) - d) + d = e` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e"; "d"] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [SYM(ASSUME `((e:num) - d) + d = e`)] THEN
  REWRITE_TAC[NS_PF_CLASSES_JPOW_ADD; NS_PF_CLASSES_JPOW_JIPOW] THEN
  MATCH_MP_TAC NS_PF_CLASSES_ZVEC_JPOW THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restriction to the label domains (and to the labels).                    *)
(* ------------------------------------------------------------------------- *)

let ns_pf_s1_rst = new_definition
 `ns_pf_s1_rst (c:ns69ctx) (g:ns69geo) (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) =
    \lab i p. if lab IN ns_labels c g /\ p IN ns_Edom c g lab then t lab i p else Cx(&0)`;;

let ns_pf_s1_rstp = new_definition
 `ns_pf_s1_rstp (c:ns69ctx) (g:ns69geo) (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) =
    \lab p. if lab IN ns_labels c g /\ p IN ns_Edom c g lab then pr lab p else Cx(&0)`;;

(* The classes only see the label domains.                                  *)
let NS_PF_S1_WCLS_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ &0 < ns69g_r0 g /\
     (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab ==> b lab p = a lab p) /\
     ns_wcls c g P alpha a
     ==> ns_wcls c g P alpha b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab` THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      SUBGOAL_THEN `p IN ns_Edom c g lab` ASSUME_TAC THENL
       [ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    EXISTS_TAC `\lab. if lab IN ns_labels c g then ns_Edom c g lab else {}:real^(3,2)finite_sum->bool` THEN
    EXISTS_TAC `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; OPEN_EMPTY; NOT_IN_EMPTY; EMPTY_SUBSET] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET]]);;

(* The transport derivative and the pulse equation are local.               *)
let NS_PF_S1_TDIR_LOCAL = prove
 (`!v (G:real^(3,2)finite_sum->real^N) G' s p.
     open s /\ p IN s /\ (!q. q IN s ==> G' q = G q)
     ==> ns_tdir v G' p = ns_tdir v G p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tdir] THEN
  BINOP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_PULSE_EQ_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (t:num->real^(3,2)finite_sum->complex)
    (pr:real^(3,2)finite_sum->complex) (f:num->real^(3,2)finite_sum->complex) t' pr' s p.
     open s /\ p IN s /\ (!q i. q IN s ==> t' i q = t i q) /\ (!q. q IN s ==> pr' q = pr q)
     ==> (ns_pulse_eq c g us lab m t' pr' f p <=> ns_pulse_eq c g us lab m t pr f p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pulse_eq] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `!i. ns_tdir ns_vt ((t':num->real^(3,2)finite_sum->complex) i) p = ns_tdir ns_vt (t i) p`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_S1_TDIR_LOCAL THEN
    EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* The restricted pulse solution satisfies the hypotheses of P9.1.       *)
let NS_PF_S1_RESTRICT = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i)) /\
     (!lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
              &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
              ==> ns_pulse_eq c g us lab m (t lab) (pr lab) (f lab) p) /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. t lab i)) /\
     ns_wcls c g (ns_lenv c g us) (alpha + &1 / &2) pr /\
     (!lab. lab IN ns_labels c g
            ==> (!i. ns_zper (t lab i)) /\ ns_zper (pr lab)) /\
     (!lab. lab IN ns_labels c g
            ==> (!i. ns_cdesc c lab (t lab i)) /\ ns_cdesc c lab (pr lab)) /\
     (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
              ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
                closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}))
              ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0))
     ==> ns_pf_s1_p91hyp c g us alpha m f (ns_pf_s1_rst c g t) (ns_pf_s1_rstp c g pr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ &0 < ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_slot_system]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_s1_p91hyp; ns_pf_s1_rst; ns_pf_s1_rstp] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(* pulse equation on the closed label domain *)
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `p IN ns_Edom c g lab` ASSUME_TAC THENL
     [ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                   `(t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab`;
                   `(pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                   `(f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab`;
                   `\i p. if lab IN ns_labels c g /\ p IN ns_Edom c g lab
                          then (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p
                          else Cx(&0)`;
                   `\p. if lab IN ns_labels c g /\ p IN ns_Edom c g lab
                        then (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p
                        else Cx(&0)`;
                   `ns_Edom c g lab`; `p:real^(3,2)finite_sum`] NS_PF_S1_PULSE_EQ_LOCAL) THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM];
    (* classes of the restricted amplitudes *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S1_WCLS_EDOM THEN
    EXISTS_TAC `\lab. (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_S1_WCLS_EDOM THEN
    EXISTS_TAC `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex` THEN
    ASM_SIMP_TAC[ETA_AX];
    (* periodicity *)
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    ASM_REWRITE_TAC[ns_zper] THEN
    SUBGOAL_THEN `!a (p:real^(3,2)finite_sum). ns_zvec a
                    ==> (ns_tshift a p IN ns_Edom c g lab <=> p IN ns_Edom c g lab)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_S1_EDOM_SHIFT THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `!lab. lab IN ns_labels c g
                       ==> (!i. ns_zper ((t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i)) /\
                           ns_zper ((pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)` THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[ns_zper] THEN
    SIMP_TAC[];
    (* transverse support on the label domain *)
    ASM_SIMP_TAC[];
    (* zero off the label domain *)
    SIMP_TAC[];
    (* descent *)
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL
     [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
      REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `!lab. lab IN ns_labels c g
                       ==> (!i. ns_cdesc c lab ((t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i)) /\
                           ns_cdesc c lab ((pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)` THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[ns_cdesc] THEN
    STRIP_TAC THEN REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN
      `ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p IN ns_Edom c g lab <=>
       p IN ns_Edom c g lab` ASSUME_TAC THENL
      [MATCH_MP_TAC NS_PF_S1_EDOM_SHIFT THEN MATCH_MP_TAC NS_PF_S1_CDESC_SHIFT THEN ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
    ASM_SIMP_TAC[]]);;

print_string "NS_PF_S1_RNEW_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the particular corrections of Step 1.  Every positive       *)
(* supported harmonic m gets a pulse solution of Proposition 7.2 for the   *)
(* residual source f lab m (restricted to the label domains) and the       *)
(* Proposition 9.1 corrections of its pair m, -m; the families over all    *)
(* harmonics are read off at abs k.                                         *)
(* ========================================================================= *)

let ns_pf_s1_pair = new_definition
 `ns_pf_s1_pair (c:ns69ctx) (g:ns69geo) us alpha (m:int)
                (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
                (t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
                (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
                (f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) <=>
    ns_pf_s1_p91hyp c g us alpha m f t pr /\
    (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. ns_pf_s1_cut c g us t m lab k i)) /\
    (!k. k IN {m, --m}
         ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. ns_pf_s1_cpr c g pr m lab k)) /\
    (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
           ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us (ns_pf_s1_cut c g us t m) lab k i)) /\
    (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - &3 * ns_kap) (\lab. f' lab k i)) /\
    (!lab i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
    (!l N. ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C. !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                       ==> norm(iterated_partial l (ns_phys (ns69_h c) (ns_pf_s1_linrem c g us m t pr f f')) z)
                           <= C * ns_qq (ns69_h c) z pow N) /\
    smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
                  (ns_phys (ns69_h c) (ns_pf_s1_linrem c g us m t pr f f'))`;;

let NS_PF_S1_PAIR_EXISTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (m:int)
    (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pulse_solvable c g us /\ ns_pf_s1_p91 c g us /\
     ~(m = &0) /\
     (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i))
     ==> ?t pr f'. ns_pf_s1_pair c g us alpha m f t pr f'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pulse_solvable c g us` THEN REWRITE_TAC[ns_pulse_solvable] THEN
  DISCH_THEN(MP_TAC o SPECL [`alpha:real`; `m:int`;
                             `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`
    (X_CHOOSE_THEN `pr0:num#(int#int#int)#bool->real^(3,2)finite_sum->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ns_pf_s1_p91hyp c g us alpha m f (ns_pf_s1_rst c g t0) (ns_pf_s1_rstp c g pr0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_RESTRICT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_S1_P91_USE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`alpha:real`; `m:int`;
                             `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                             `ns_pf_s1_rst c g t0`; `ns_pf_s1_rstp c g pr0`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ns_pf_s1_rst c g t0`; `ns_pf_s1_rstp c g pr0`;
                        `f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] THEN
  ASM_REWRITE_TAC[ns_pf_s1_pair]);;

let NS_PF_S1_PAIRS_ALL = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pulse_solvable c g us /\ ns_pf_s1_p91 c g us /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab m i))
     ==> ?(TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
          (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
          (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
          !m. m IN Hs /\ &0 < m ==> ns_pf_s1_pair c g us alpha m (\lab i. f lab m i) (TS m) (PR m) (FP m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  X_GEN_TAC `m:int` THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_S1_PAIR_EXISTS THEN
  ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC);;
let ns_pf_s1_np = new_definition
 `ns_pf_s1_np (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
              (TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) =
    \lab (k:int) i p. if k IN Hs then ns_pf_s1_cut c g us (TS (abs k)) (abs k) lab k i p else Cx(&0)`;;

let ns_pf_s1_npr = new_definition
 `ns_pf_s1_npr (c:ns69ctx) (g:ns69geo) (Hs:int->bool)
               (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex) =
    \lab (k:int) p. if k IN Hs then ns_pf_s1_cpr c g (PR (abs k)) (abs k) lab k p else Cx(&0)`;;

let ns_pf_s1_nf = new_definition
 `ns_pf_s1_nf (Hs:int->bool)
              (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) =
    \lab (k:int) i p. if k IN Hs then FP (abs k) lab k i p else Cx(&0)`;;

(* The representative of a supported harmonic.                              *)
let NS_PF_S1_ABS_REP = prove
 (`!(Hs:int->bool) k.
     ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\ k IN Hs
     ==> abs k IN Hs /\ &0 < abs k /\ k IN {abs k, --(abs k)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_CASES_TAC `&0 <= (k:int)` THENL
   [SUBGOAL_THEN `abs(k:int) = k` SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(k = &0:int)` MP_TAC THENL [ASM_MESON_TAC[]; ASM_INT_ARITH_TAC];
    SUBGOAL_THEN `abs(k:int) = --k` SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_NEG_NEG] THEN ASM_INT_ARITH_TAC]);;

(* The velocity amplitude at a harmonic only sees that harmonic.             *)
let NS_PF_S1_VAMP_HARMONIC = prove
 (`!(c:ns69ctx) (g:ns69geo) us
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) wpot' (k:int).
     (!lab. wpot lab k = wpot' lab k)
     ==> !lab i. ns_vamp c g us wpot lab k i = ns_vamp c g us wpot' lab k i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_vamp] THEN ASM_REWRITE_TAC[]);;

(* The new families of Step 1 and their classes.                            *)
let NS_PF_S1_NEW_WAVES = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
     (!m. m IN Hs /\ &0 < m ==> ns_pf_s1_pair c g us alpha m (\lab i. f lab m i) (TS m) (PR m) (FP m))
     ==> (!k i. k IN Hs /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2)
                      (\lab. ns_pf_s1_np c g us Hs TS lab k i)) /\
         (!k. k IN Hs
              ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. ns_pf_s1_npr c g Hs PR lab k)) /\
         (!k i. k IN Hs /\ 1 <= i /\ i <= 3
                ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us (ns_pf_s1_np c g us Hs TS) lab k i)) /\
         (!k i. k IN Hs /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2 - &3 * ns_kap)
                      (\lab. ns_pf_s1_nf Hs FP lab k i)) /\
         (!k. ~(k IN Hs) ==> !lab i. ns_pf_s1_np c g us Hs TS lab k i = (\p. Cx(&0)) /\
                                     ns_pf_s1_npr c g Hs PR lab k = (\p. Cx(&0)) /\
                                     ns_pf_s1_nf Hs FP lab k i = (\p. Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pair"))) THEN
  SUBGOAL_THEN `!k. k IN Hs
                    ==> (!lab. ns_pf_s1_np c g us Hs TS lab k = ns_pf_s1_cut c g us (TS (abs k)) (abs k) lab k) /\
                        (!lab. ns_pf_s1_npr c g Hs PR lab k = ns_pf_s1_cpr c g (PR (abs k)) (abs k) lab k) /\
                        (!lab. ns_pf_s1_nf Hs FP lab k = FP (abs k) lab k)`
  (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_s1_np; ns_pf_s1_npr; ns_pf_s1_nf; FUN_EQ_THM] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pf_s1_cut; ns_pf_s1_cpr];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Hs:int->bool`; `k:int`] NS_PF_S1_ABS_REP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "eq" (STRIP_ASSUME_TAC o C MP (ASSUME `(k:int) IN Hs`) o SPEC `k:int`) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pair" (STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_s1_pair] o
      C MP (CONJ (ASSUME `abs(k:int) IN Hs`) (ASSUME `&0 < abs(k:int)`)) o SPEC `abs(k:int)`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Hs:int->bool`; `k:int`] NS_PF_S1_ABS_REP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "eq" (STRIP_ASSUME_TAC o C MP (ASSUME `(k:int) IN Hs`) o SPEC `k:int`) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    USE_THEN "pair" (STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_s1_pair] o
      C MP (CONJ (ASSUME `abs(k:int) IN Hs`) (ASSUME `&0 < abs(k:int)`)) o SPEC `abs(k:int)`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Hs:int->bool`; `k:int`] NS_PF_S1_ABS_REP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "eq" (STRIP_ASSUME_TAC o C MP (ASSUME `(k:int) IN Hs`) o SPEC `k:int`) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_pf_s1_np c g us Hs TS`;
                   `ns_pf_s1_cut c g us (TS (abs(k:int))) (abs k)`; `k:int`] NS_PF_S1_VAMP_HARMONIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pair" (STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_s1_pair] o
      C MP (CONJ (ASSUME `abs(k:int) IN Hs`) (ASSUME `&0 < abs(k:int)`)) o SPEC `abs(k:int)`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`Hs:int->bool`; `k:int`] NS_PF_S1_ABS_REP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "eq" (STRIP_ASSUME_TAC o C MP (ASSUME `(k:int) IN Hs`) o SPEC `k:int`) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pair" (STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_s1_pair] o
      C MP (CONJ (ASSUME `abs(k:int) IN Hs`) (ASSUME `&0 < abs(k:int)`)) o SPEC `abs(k:int)`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_pf_s1_np; ns_pf_s1_npr; ns_pf_s1_nf; FUN_EQ_THM] THEN SIMP_TAC[]]);;
let NS_PF_S1_NEW_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
     (!m lab i p. m IN Hs /\ &0 < m ==> FP m lab (--m) i p = cnj(FP m lab m i p))
     ==> (!lab k i p. ns_pf_s1_np c g us Hs TS lab (--k) i p = cnj(ns_pf_s1_np c g us Hs TS lab k i p)) /\
         (!lab k p. ns_pf_s1_npr c g Hs PR lab (--k) p = cnj(ns_pf_s1_npr c g Hs PR lab k p)) /\
         (!lab k i p. ns_pf_s1_nf Hs FP lab (--k) i p = cnj(ns_pf_s1_nf Hs FP lab k i p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k:int. --k IN Hs <=> k IN Hs` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_NEG_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `!k:int. k IN Hs
                       ==> (&0 < k /\ abs k = k /\ ~(--k = k)) \/
                           (&0 < --k /\ abs k = --k /\ ~(k = --k))` (LABEL_TAC "sgn") THENL
   [GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `~(k = &0:int)` MP_TAC THENL
     [ASM_MESON_TAC[]; INT_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_s1_np; ns_pf_s1_npr; ns_pf_s1_nf; ns_pf_s1_cut; ns_pf_s1_cpr] THEN
  ASM_REWRITE_TAC[INT_ABS_NEG] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(k:int) IN Hs` THEN ASM_REWRITE_TAC[CNJ_CX] THEN
  USE_THEN "sgn" (MP_TAC o C MP (ASSUME `(k:int) IN Hs`) o SPEC `k:int`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[CNJ_CNJ] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`] o
      check (is_forall o concl)) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`--k:int`; `lab:num#(int#int#int)#bool`; `i:num`; `p:real^(3,2)finite_sum`] o
      check (is_forall o concl)) THEN ASM_REWRITE_TAC[INT_NEG_NEG] THEN SIMP_TAC[CNJ_CNJ]]);;
print_string "NS_PF_S1_RNEW_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: angular means along rotation orbits (orbit integrability,  *)
(* linearity), smoothness of graph expressions off the axis, locality of   *)
(* the linearized residual and the remainder algebra of Step 1.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Angular means of lifted fields along rotation orbits: integrability for  *)
(* fields smooth on a rotation-invariant open set off the axis, linearity.  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_SM_COMPONENT = prove
 (`!s (f:real^M->real^N) k. open s /\ smooth_map_on s f ==> smooth_map_on s (\x. lift(f x$k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real^N`; `\v:real^N. lift(v$k)`] SMOOTH_MAP_ON_LINEAR_O) THEN
  ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT; o_DEF]);;

let NS_PF_S1_ORBIT_SMOOTH = prove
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

let NS_PF_S1_FRAME_SMOOTH_S = prove
 (`!(S:real^((3,1)finite_sum,2)finite_sum->bool).
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w))
     ==> smooth_map_on S (\w. ns_er (fstcart (fstcart w))) /\
         smooth_map_on S (\w. ns_eth (fstcart (fstcart w)))`,
  REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN `!F0:real^(3,1)finite_sum->real^3.
                   smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} F0
                   ==> smooth_map_on (S:real^((3,1)finite_sum,2)finite_sum->bool) (\w. F0 (fstcart w))` MATCH_MP_TAC THENL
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

let NS_PF_S1_CYLC_SMOOTH_S = prove
 (`!(S:real^((3,1)finite_sum,2)finite_sum->bool) (V:real^(3,1)finite_sum->real^2->real^3).
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\ smooth_map_on S (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on S (\w. ns_cylc (fstcart (fstcart w)) (V (fstcart w) (sndcart w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `S:real^((3,1)finite_sum,2)finite_sum->bool` NS_PF_S1_FRAME_SMOOTH_S) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ns_cylc] THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_S1_SM_COMPONENT THEN ASM_REWRITE_TAC[]]);;

let NS_PF_S1_ORBIT_INTEGRABLE = prove
 (`!(S:real^((3,1)finite_sum,2)finite_sum->bool) (V:real^(3,1)finite_sum->real^2->real^3) z y.
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\ smooth_map_on S (\w. V (fstcart w) (sndcart w)) /\
     (!t. pastecart (ns_rot (cos(drop t)) (sin(drop t)) z) y IN S)
     ==> (\t. ns_cylc (fstcart (ns_rot (cos(drop t)) (sin(drop t)) z))
                      (V (ns_rot (cos(drop t)) (sin(drop t)) z) y))
         integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MP_TAC(ISPECL [`S:real^((3,1)finite_sum,2)finite_sum->bool`; `V:real^(3,1)finite_sum->real^2->real^3`]
         NS_PF_S1_CYLC_SMOOTH_S) THEN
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
    REWRITE_TAC[NS_PF_S1_ORBIT_SMOOTH];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

(* Linearity of the angular mean along an integrable orbit.                 *)
let ns_pf_s1_orbint = new_definition
 `ns_pf_s1_orbint (V:real^(3,1)finite_sum->real^2->real^3) z y <=>
    (\t. ns_cylc (fstcart (ns_rot (cos(drop t)) (sin(drop t)) z))
                 (V (ns_rot (cos(drop t)) (sin(drop t)) z) y))
    integrable_on interval[lift(&0),lift(&2 * pi)]`;;

let NS_PF_S1_CYL2CART_LINEAR = prove
 (`!x:real^3. linear (ns_cyl2cart x)`,
  GEN_TAC THEN REWRITE_TAC[linear; ns_cyl2cart; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_S1_AMEAN_ADD = prove
 (`!(V1:real^(3,1)finite_sum->real^2->real^3) V2 z y.
     ns_pf_s1_orbint V1 z y /\ ns_pf_s1_orbint V2 z y
     ==> ns_amean (\z y. V1 z y + V2 z y) z y = ns_amean V1 z y + ns_amean V2 z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_orbint] THEN STRIP_TAC THEN REWRITE_TAC[ns_amean] THEN
  REWRITE_TAC[MATCH_MP LINEAR_ADD (SPEC `x:real^3` NS_PF_CORE_CYLC_LINEAR)] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; VECTOR_ADD_LDISTRIB;
               MATCH_MP LINEAR_ADD (SPEC `fstcart(z:real^(3,1)finite_sum)` NS_PF_S1_CYL2CART_LINEAR)]);;

let NS_PF_S1_AMEAN_CMUL = prove
 (`!(V:real^(3,1)finite_sum->real^2->real^3) k z y.
     ns_pf_s1_orbint V z y
     ==> ns_amean (\z y. k % V z y) z y = k % ns_amean V z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_orbint] THEN STRIP_TAC THEN REWRITE_TAC[ns_amean] THEN
  REWRITE_TAC[MATCH_MP LINEAR_CMUL (SPEC `x:real^3` NS_PF_CORE_CYLC_LINEAR)] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; REAL_MUL_SYM] THEN
  REWRITE_TAC[GSYM VECTOR_MUL_ASSOC] THEN
  REWRITE_TAC[MATCH_MP LINEAR_CMUL (SPEC `fstcart(z:real^(3,1)finite_sum)` NS_PF_S1_CYL2CART_LINEAR)]);;

let NS_PF_S1_AMEAN_ORBIT_EQ = prove
 (`!(V:real^(3,1)finite_sum->real^2->real^3) V' z y.
     (!t. V (ns_rot (cos(drop t)) (sin(drop t)) z) y = V' (ns_rot (cos(drop t)) (sin(drop t)) z) y)
     ==> ns_amean V z y = ns_amean V' z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_amean] THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_AMEAN_SUB = prove
 (`!(V1:real^(3,1)finite_sum->real^2->real^3) V2 z y.
     ns_pf_s1_orbint V1 z y /\ ns_pf_s1_orbint V2 z y
     ==> ns_amean (\z y. V1 z y - V2 z y) z y = ns_amean V1 z y - ns_amean V2 z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_orbint] THEN STRIP_TAC THEN REWRITE_TAC[ns_amean] THEN
  REWRITE_TAC[MATCH_MP LINEAR_SUB (SPEC `x:real^3` NS_PF_CORE_CYLC_LINEAR)] THEN
  ASM_SIMP_TAC[INTEGRAL_SUB; VECTOR_SUB_LDISTRIB;
               MATCH_MP LINEAR_SUB (SPEC `fstcart(z:real^(3,1)finite_sum)` NS_PF_S1_CYL2CART_LINEAR)]);;

let NS_PF_S1_AMEAN_VSUM = prove
 (`!(V:A->real^(3,1)finite_sum->real^2->real^3) s z y.
     FINITE s /\ (!k. k IN s ==> ns_pf_s1_orbint (V k) z y)
     ==> ns_amean (\z y. vsum s (\k. V k z y)) z y = vsum s (\k. ns_amean (V k) z y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_orbint] THEN STRIP_TAC THEN REWRITE_TAC[ns_amean] THEN
  ASM_SIMP_TAC[LINEAR_VSUM; NS_PF_CORE_CYLC_LINEAR; o_DEF] THEN
  ASM_SIMP_TAC[INTEGRAL_VSUM] THEN
  ASM_SIMP_TAC[GSYM VSUM_LMUL; LINEAR_VSUM; NS_PF_S1_CYL2CART_LINEAR; o_DEF]);;

(* Orbits of points of the rank-update domain stay in it.                   *)
let NS_PF_S1_OM_ROT = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) (y:real^2) t.
     pastecart z y IN ns_pfru_om c g
     ==> pastecart (ns_rot (cos(drop t)) (sin(drop t)) z) y IN ns_pfru_om c g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_om; IN_ELIM_THM; FSTCART_PASTECART] THEN
  SUBGOAL_THEN `cos(drop t) pow 2 + sin(drop t) pow 2 = &1` ASSUME_TAC THENL
   [MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CORE_RR2_ROT] THEN
  REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
  REWRITE_TAC[ns_qq; ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3] THEN MESON_TAC[]);;

let NS_PF_S1_ORBINT_ADD = prove
 (`!(V1:real^(3,1)finite_sum->real^2->real^3) V2 z y.
     ns_pf_s1_orbint V1 z y /\ ns_pf_s1_orbint V2 z y ==> ns_pf_s1_orbint (\z y. V1 z y + V2 z y) z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_orbint] THEN STRIP_TAC THEN
  SIMP_TAC[LINEAR_ADD; NS_PF_CORE_CYLC_LINEAR] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_ORBINT_SUB = prove
 (`!(V1:real^(3,1)finite_sum->real^2->real^3) V2 z y.
     ns_pf_s1_orbint V1 z y /\ ns_pf_s1_orbint V2 z y ==> ns_pf_s1_orbint (\z y. V1 z y - V2 z y) z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_orbint] THEN STRIP_TAC THEN
  SIMP_TAC[LINEAR_SUB; NS_PF_CORE_CYLC_LINEAR] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_ORBINT_CMUL = prove
 (`!(V:real^(3,1)finite_sum->real^2->real^3) k z y.
     ns_pf_s1_orbint V z y ==> ns_pf_s1_orbint (\z y. k % V z y) z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_orbint] THEN STRIP_TAC THEN
  SIMP_TAC[LINEAR_CMUL; NS_PF_CORE_CYLC_LINEAR] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[]);;

(* Smooth fields on the rank-update domain have integrable orbits there.    *)
let NS_PF_S1_ORBINT_OM = prove
 (`!(c:ns69ctx) (g:ns69geo) (V:real^(3,1)finite_sum->real^2->real^3) z y.
     ns69_fixed c /\ smooth_map_on (ns_pfru_om c g) (\w. V (fstcart w) (sndcart w)) /\
     pastecart z y IN ns_pfru_om c g
     ==> ns_pf_s1_orbint V z y`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_OM_FACTS) THEN
  REWRITE_TAC[ns_pf_s1_orbint] THEN MATCH_MP_TAC NS_PF_S1_ORBIT_INTEGRABLE THEN
  EXISTS_TAC `ns_pfru_om c g` THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN MATCH_MP_TAC NS_PF_S1_OM_ROT THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_AMEAN_COMB6 = prove
 (`!(A:real^(3,1)finite_sum->real^2->real^3) B C D E FF k z y.
     ns_pf_s1_orbint A z y /\ ns_pf_s1_orbint B z y /\ ns_pf_s1_orbint C z y /\
     ns_pf_s1_orbint D z y /\ ns_pf_s1_orbint E z y /\ ns_pf_s1_orbint FF z y
     ==> ns_amean (\z y. A z y + B z y + C z y + D z y + E z y + k % FF z y) z y =
         ns_amean A z y + ns_amean B z y + ns_amean C z y + ns_amean D z y + ns_amean E z y +
         k % ns_amean FF z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_s1_orbint (\z y. k % (FF:real^(3,1)finite_sum->real^2->real^3) z y) z y` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_ORBINT_CMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_s1_orbint (\z y. (E:real^(3,1)finite_sum->real^2->real^3) z y + k % FF z y) z y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`E:real^(3,1)finite_sum->real^2->real^3`; `\z y. k % (FF:real^(3,1)finite_sum->real^2->real^3) z y`;
                   `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_ORBINT_ADD) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_s1_orbint (\z y. (D:real^(3,1)finite_sum->real^2->real^3) z y + E z y + k % FF z y) z y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`D:real^(3,1)finite_sum->real^2->real^3`;
                   `\z y. (E:real^(3,1)finite_sum->real^2->real^3) z y + k % FF z y`;
                   `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_ORBINT_ADD) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_s1_orbint (\z y. (C:real^(3,1)finite_sum->real^2->real^3) z y + D z y + E z y + k % FF z y) z y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`C:real^(3,1)finite_sum->real^2->real^3`;
                   `\z y. (D:real^(3,1)finite_sum->real^2->real^3) z y + E z y + k % FF z y`;
                   `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_ORBINT_ADD) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_s1_orbint (\z y. (B:real^(3,1)finite_sum->real^2->real^3) z y + C z y + D z y + E z y + k % FF z y) z y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:real^(3,1)finite_sum->real^2->real^3`;
                   `\z y. (C:real^(3,1)finite_sum->real^2->real^3) z y + D z y + E z y + k % FF z y`;
                   `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_ORBINT_ADD) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A:real^(3,1)finite_sum->real^2->real^3`;
                 `\z y. (B:real^(3,1)finite_sum->real^2->real^3) z y + C z y + D z y + E z y + k % FF z y`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`B:real^(3,1)finite_sum->real^2->real^3`;
                 `\z y. (C:real^(3,1)finite_sum->real^2->real^3) z y + D z y + E z y + k % FF z y`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`C:real^(3,1)finite_sum->real^2->real^3`;
                 `\z y. (D:real^(3,1)finite_sum->real^2->real^3) z y + E z y + k % FF z y`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`D:real^(3,1)finite_sum->real^2->real^3`;
                 `\z y. (E:real^(3,1)finite_sum->real^2->real^3) z y + k % FF z y`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`E:real^(3,1)finite_sum->real^2->real^3`; `\z y. k % (FF:real^(3,1)finite_sum->real^2->real^3) z y`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`FF:real^(3,1)finite_sum->real^2->real^3`; `k:real`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of graph-partial expressions on an open set off the axis.     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_GP_SMOOTH_S = prove
 (`!h (V:real^(3,1)finite_sum->real^2->real^N) i (S:real^((3,1)finite_sum,2)finite_sum->bool).
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\ smooth_map_on S (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on S (\w. ns_gpartial h i V (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `S INTER {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)} = S`
    (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM th]) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_GRAPH_GPARTIAL_SMOOTH_ON THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_CMULV_SMOOTH = prove
 (`!(S:real^((3,1)finite_sum,2)finite_sum->bool) (A:real^((3,1)finite_sum,2)finite_sum->real^3)
    (G:real^((3,1)finite_sum,2)finite_sum->real^N) j.
     open S /\ smooth_map_on S A /\ smooth_map_on S G
     ==> smooth_map_on S (\w. A w$j % G w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^((3,1)finite_sum,2)finite_sum->bool`; `\w. lift((A:real^((3,1)finite_sum,2)finite_sum->real^3) w$j)`;
                 `G:real^((3,1)finite_sum,2)finite_sum->real^N`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_SIMP_TAC[NS_PF_S1_SM_COMPONENT; LIFT_DROP; ETA_AX]);;

let NS_PF_S1_X_SMOOTH = prove
 (`!h (A:real^(3,1)finite_sum->real^2->real^3) B (S:real^((3,1)finite_sum,2)finite_sum->bool).
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. A (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. B (fstcart w) (sndcart w))
     ==> smooth_map_on S (\w. ns_pf_s1_X h A B (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_s1_X] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_S1_CMULV_SMOOTH THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_S1_GP_SMOOTH_S THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_GLIN_SMOOTH_S = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) W Q
    (S:real^((3,1)finite_sum,2)finite_sum->bool).
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. W (fstcart w) (sndcart w)) /\
     smooth_map_on S (\w. P (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. Q (fstcart w) (sndcart w))
     ==> smooth_map_on S (\w. ns_glin h U P W Q (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\w. ns_gpartial h 4 (W:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w) +
        vsum(1..3) (\j. (U:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)$j %
                        ns_gpartial h j W (fstcart w) (sndcart w)) +
        vsum(1..3) (\j. W (fstcart w) (sndcart w)$j % ns_gpartial h j U (fstcart w) (sndcart w)) -
        vsum(1..3) (\j. ns_gpartial h j (ns_gpartial h j W) (fstcart w) (sndcart w)) +
        (lambda i. drop(ns_gpartial h i (Q:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w))):real^3` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_S1_GLIN_FORMULA THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. smooth_map_on S (\w. ns_gpartial h i (W:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) /\
        smooth_map_on S (\w. ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) /\
        smooth_map_on S (\w. ns_gpartial h i (Q:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w)) /\
        smooth_map_on S (\w. ns_gpartial h i (ns_gpartial h i W) (fstcart w) (sndcart w))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC NS_PF_S1_GP_SMOOTH_S THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on S (\w. vsum(1..3) (\j. (U:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)$j %
                                         ns_gpartial h j (W:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w))) /\
    smooth_map_on S (\w. vsum(1..3) (\j. W (fstcart w) (sndcart w)$j % ns_gpartial h j U (fstcart w) (sndcart w))) /\
    smooth_map_on S (\w. vsum(1..3) (\j. ns_gpartial h j (ns_gpartial h j W) (fstcart w) (sndcart w))) /\
    smooth_map_on S (\w. (lambda i. drop(ns_gpartial h i (Q:real^(3,1)finite_sum->real^2->real^1)
                                           (fstcart w) (sndcart w))):real^3)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_S1_CMULV_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_S1_CMULV_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
      MATCH_MP_TAC NS_PF_RANKUPD_LAMBDA3_SMOOTH THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_GLIN_LOCAL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) U' (P:real^(3,1)finite_sum->real^2->real^1) P' W W' Q Q'
    (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\
     (!w. w IN S ==> U (fstcart w) (sndcart w) = U' (fstcart w) (sndcart w)) /\
     (!w. w IN S ==> P (fstcart w) (sndcart w) = P' (fstcart w) (sndcart w)) /\
     (!w. w IN S ==> W (fstcart w) (sndcart w) = W' (fstcart w) (sndcart w)) /\
     (!w. w IN S ==> Q (fstcart w) (sndcart w) = Q' (fstcart w) (sndcart w))
     ==> ns_glin h U P W Q z y = ns_glin h U' P' W' Q' z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_glin] THEN
  BINOP_TAC THENL [BINOP_TAC; ALL_TAC] THENL
   [MATCH_MP_TAC NS_PF_S1_GRES_LOCAL THEN EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_S1_GRES_LOCAL THEN EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN BINOP_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
        check (fun th -> can (find_term (fun t -> t = `W':real^(3,1)finite_sum->real^2->real^3`)) (concl th))) THEN
      ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
      MATCH_MP_TAC NS_PF_WC_GPARTIAL_LOCAL THEN
      EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]]]);;

(* The remainder algebra of Step 1 at one lifted point, along its orbit.    *)
let NS_PF_S1_R_ALGEBRA = prove
 (`!(res:real^(3,1)finite_sum->real^2->real^3) res' G Pd Xo Xm Xs Ls wf wfp wfo wfs wfm wfn z y.
     (!t. res' (ns_rot (cos(drop t)) (sin(drop t)) z) y =
          res (ns_rot (cos(drop t)) (sin(drop t)) z) y + G (ns_rot (cos(drop t)) (sin(drop t)) z) y +
          Pd (ns_rot (cos(drop t)) (sin(drop t)) z) y + Xo (ns_rot (cos(drop t)) (sin(drop t)) z) y +
          Xm (ns_rot (cos(drop t)) (sin(drop t)) z) y +
          (&1 / &2) % Xs (ns_rot (cos(drop t)) (sin(drop t)) z) y) /\
     (!t. G (ns_rot (cos(drop t)) (sin(drop t)) z) y =
          Ls (ns_rot (cos(drop t)) (sin(drop t)) z) y - wf (ns_rot (cos(drop t)) (sin(drop t)) z) y +
          wfp (ns_rot (cos(drop t)) (sin(drop t)) z) y) /\
     res' z y = res z y + G z y + Pd z y + Xo z y + Xm z y + (&1 / &2) % Xs z y /\
     G z y = Ls z y - wf z y + wfp z y /\
     wfn z y = wfp z y + wfo z y + wfm z y + (&1 / &2) % wfs z y /\
     ns_amean Pd z y = Pd z y /\ ns_amean wf z y = vec 0 /\ ns_amean wfp z y = vec 0 /\
     ns_amean wfm z y = vec 0 /\
     ns_pf_s1_orbint res z y /\ ns_pf_s1_orbint G z y /\ ns_pf_s1_orbint Pd z y /\
     ns_pf_s1_orbint Xo z y /\ ns_pf_s1_orbint Xm z y /\ ns_pf_s1_orbint Xs z y /\
     ns_pf_s1_orbint Ls z y /\ ns_pf_s1_orbint wf z y /\ ns_pf_s1_orbint wfp z y /\
     ns_pf_s1_orbint wfm z y
     ==> res' z y - ns_amean res' z y - wfn z y =
         (res z y - ns_amean res z y - wf z y) +
         (Ls z y - ns_amean Ls z y) +
         (Xo z y - ns_amean Xo z y - wfo z y) +
         ((Xm z y - wfm z y) - ns_amean (\z y. Xm z y - wfm z y) z y) +
         (&1 / &2) % (Xs z y - ns_amean Xs z y - wfs z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* amean of the linear part: only the label sum survives *)
  SUBGOAL_THEN `ns_amean (G:real^(3,1)finite_sum->real^2->real^3) z y = ns_amean Ls z y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:real^(3,1)finite_sum->real^2->real^3`;
                   `\z y. ((Ls:real^(3,1)finite_sum->real^2->real^3) z y - wf z y) + wfp z y`;
                   `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_ORBIT_EQ) THEN
    ASM_REWRITE_TAC[VECTOR_ARITH `(a:real^3) - b + c = (a - b) + c`] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\z y. (Ls:real^(3,1)finite_sum->real^2->real^3) z y - wf z y`;
                   `wfp:real^(3,1)finite_sum->real^2->real^3`; `z:real^(3,1)finite_sum`; `y:real^2`]
           NS_PF_S1_AMEAN_ADD) THEN
    ASM_SIMP_TAC[NS_PF_S1_ORBINT_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`Ls:real^(3,1)finite_sum->real^2->real^3`; `wf:real^(3,1)finite_sum->real^2->real^3`;
                   `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  (* amean of the new residual *)
  SUBGOAL_THEN
   `ns_amean (res':real^(3,1)finite_sum->real^2->real^3) z y =
    ns_amean res z y + ns_amean Ls z y + Pd z y + ns_amean Xo z y + ns_amean Xm z y +
    (&1 / &2) % ns_amean Xs z y`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`res':real^(3,1)finite_sum->real^2->real^3`;
                   `\z y. (res:real^(3,1)finite_sum->real^2->real^3) z y +
                          (G z y + (Pd z y + (Xo z y + (Xm z y + (&1 / &2) % Xs z y))))`;
                   `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_ORBIT_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`res:real^(3,1)finite_sum->real^2->real^3`; `G:real^(3,1)finite_sum->real^2->real^3`;
                   `Pd:real^(3,1)finite_sum->real^2->real^3`; `Xo:real^(3,1)finite_sum->real^2->real^3`;
                   `Xm:real^(3,1)finite_sum->real^2->real^3`; `Xs:real^(3,1)finite_sum->real^2->real^3`;
                   `&1 / &2`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_COMB6) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Xm:real^(3,1)finite_sum->real^2->real^3`; `wfm:real^(3,1)finite_sum->real^2->real^3`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_AMEAN_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC);;

print_string "NS_PF_S1_RNEW_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the total particular correction as a sum over conjugate   *)
(* pairs (potentials, pressures, sources and their linearized residuals). *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The new families agree on each pair with the pair corrections.           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_NEW_ON_PAIR = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) m.
     (!m. m IN Hs ==> --m IN Hs) /\ m IN Hs /\ &0 < m
     ==> !lab k. k IN {m, --m}
                 ==> (!i p. ns_pf_s1_np c g us Hs TS lab k i p = ns_pf_s1_cut c g us (TS m) m lab k i p) /\
                     (!p. ns_pf_s1_npr c g Hs PR lab k p = ns_pf_s1_cpr c g (PR m) m lab k p) /\
                     (!i p. ns_pf_s1_nf Hs FP lab k i p = FP m lab k i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(k:int) IN Hs /\ abs k = m` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_s1_np; ns_pf_s1_npr; ns_pf_s1_nf]);;

let NS_PF_S1_WAVE_PR_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (w:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) w' z y.
     (!lab m p. m IN Hs ==> w' lab m p = w lab m p)
     ==> ns_wave_pr c g us Hs w' z y = ns_wave_pr c g us Hs w z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_pr] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `k:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* The total new potential, pressure and source as sums over the pairs.     *)
let NS_PF_S1_TOTALS_PAIRS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs)
     ==> ns_wave_field c g us Hs a (ns_pf_s1_np c g us Hs TS) z y =
         vsum {m | m IN Hs /\ &0 < m} (\m. ns_wave_field c g us {m, --m} a (ns_pf_s1_cut c g us (TS m) m) z y) /\
         ns_wave_pr c g us Hs (ns_pf_s1_npr c g Hs PR) z y =
         vsum {m | m IN Hs /\ &0 < m} (\m. ns_wave_pr c g us {m, --m} (ns_pf_s1_cpr c g (PR m) m) z y) /\
         ns_wave_field c g us Hs a (ns_pf_s1_nf Hs FP) z y =
         vsum {m | m IN Hs /\ &0 < m} (\m. ns_wave_field c g us {m, --m} a (FP m) z y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_S1_WAVE_FIELD_PAIRS; NS_PF_S1_WAVE_PR_PAIRS] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[] THENL
   [MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_EQ; MATCH_MP_TAC NS_PF_S1_WAVE_PR_EQ;
    MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `m:int`]
         NS_PF_S1_NEW_ON_PAIR) THEN
  ASM_SIMP_TAC[]);;

(* The old residual source split into conjugate pairs.                      *)
let NS_PF_S1_SOURCE_PAIRS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p))
     ==> ns_wave_field c g us Hs a f z y =
         vsum {m | m IN Hs /\ &0 < m} (\m. ns_wave_field c g us {m, --m} a (ns_pf_s1_fm (\lab i. f lab m i) m) z y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_S1_WAVE_FIELD_PAIRS] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_EQ THEN
  REWRITE_TAC[ns_pf_s1_fm; IN_INSERT; NOT_IN_EMPTY] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(--m = m:int)` (fun th -> REWRITE_TAC[th]) THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The linearized residual of the total particular correction is the sum   *)
(* of those of the pairs (off the axis).                                     *)
let NS_PF_S1_G_PAIRS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex) P alpha z y.
     ns69_setup c g us /\ FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
     (!m. m IN Hs /\ &0 < m
          ==> (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3
                     ==> ns_wcls_cut c g P alpha (\lab. ns_pf_s1_cut c g us (TS m) m lab k i)) /\
              (!k. k IN {m, --m} ==> ns_wcls_cut c g P alpha (\lab. ns_pf_s1_cpr c g (PR m) m lab k))) /\
     pastecart z y IN ns_pfru_om c g
     ==> ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                 (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
                 (ns_wave_pr c g us Hs (ns_pf_s1_npr c g Hs PR)) z y =
         vsum {m | m IN Hs /\ &0 < m}
              (\m. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                     (ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_s1_cut c g us (TS m) m)))
                     (ns_wave_pr c g us {m, --m} (ns_pf_s1_cpr c g (PR m) m)) z y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_OM_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_BASE_OM) THEN
  SUBGOAL_THEN `FINITE {m:int | m IN Hs /\ &0 < m}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Hs:int->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN {m | m IN Hs /\ &0 < m}
        ==> smooth_map_on (ns_pfru_om c g)
              (\w. ns_wave_pot c g us {m, --m} (ns_pf_s1_cut c g us (TS m) m) (fstcart w) (sndcart w)) /\
            smooth_map_on (ns_pfru_om c g)
              (\w. ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_s1_cut c g us (TS m) m))
                     (fstcart w) (sndcart w)) /\
            smooth_map_on (ns_pfru_om c g)
              (\w. ns_wave_pr c g us {m, --m} (ns_pf_s1_cpr c g (PR m) m) (fstcart w) (sndcart w))`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(m:int) IN Hs`) (ASSUME `&0 < (m:int)`)) o
      SPEC `m:int` o check (is_forall o concl)) THEN STRIP_TAC THEN
    SUBGOAL_THEN `smooth_map_on (ns_pfru_om c g)
                    (\w. ns_wave_pot c g us {m, --m} (ns_pf_s1_cut c g us (TS m) m) (fstcart w) (sndcart w))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_PR_OM THEN
      MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z`;
    `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z`;
    `\z:real^(3,1)finite_sum. \y:real^2. ns69_pB c z`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_pB c z`;
    `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS))`;
    `\z y. vsum {m | m IN Hs /\ &0 < m}
              (\m. ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_s1_cut c g us (TS m) m)) z y)`;
    `ns_wave_pr c g us Hs (ns_pf_s1_npr c g Hs PR)`;
    `\z y. vsum {m | m IN Hs /\ &0 < m} (\m. ns_wave_pr c g us {m, --m} (ns_pf_s1_cpr c g (PR m) m) z y)`;
    `ns_pfru_om c g`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_GLIN_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS) =
        (\z y. vsum {m | m IN Hs /\ &0 < m}
                 (\m. ns_wave_pot c g us {m, --m} (ns_pf_s1_cut c g us (TS m) m) z y))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ns_wave_pot] THEN REPEAT GEN_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_aexp (ns69_h c) - &1 / &2`;
                       `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                       `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                       `FP0:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                       `x:real^(3,1)finite_sum`; `x':real^2`] NS_PF_S1_TOTALS_PAIRS) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
        [`ns69_h c`; `\m:int. ns_wave_pot c g us {m, --m} (ns_pf_s1_cut c g us (TS m) m)`;
         `{m:int | m IN Hs /\ &0 < m}`; `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`;
         `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`] NS_PF_WC_GCURL_VSUM)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[PASTECART_FST_SND] THEN
        X_GEN_TAC `m:int` THEN DISCH_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
        EXISTS_TAC `ns_pfru_om c g` THEN ASM_SIMP_TAC[];
        REWRITE_TAC[ETA_AX]];
      X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `&0`;
                     `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                     `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                     `FP0:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`;
                     `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`] NS_PF_S1_TOTALS_PAIRS) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z`;
    `\z:real^(3,1)finite_sum. \y:real^2. ns69_pB c z`;
    `\m:int. ns_gcurl (ns69_h c) (ns_wave_pot c g us {m, --m} (ns_pf_s1_cut c g us (TS m) m))`;
    `\m:int. ns_wave_pr c g us {m, --m} (ns_pf_s1_cpr c g (PR m) m)`;
    `ns_pfru_om c g`; `z:real^(3,1)finite_sum`; `y:real^2`; `{m:int | m IN Hs /\ &0 < m}`]
   NS_PF_S1_GLIN_VSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(k:int) IN {m | m IN Hs /\ &0 < m}`) o SPEC `k:int` o
      check (is_forall o concl)) THEN SIMP_TAC[];
    REWRITE_TAC[ETA_AX]]);;

print_string "NS_PF_S1_RNEW_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: the pressure-change gradient is its own angular mean, the  *)
(* harmonic sets and new amplitudes of Step 1, and the remainder identity  *)
(* of the new state at points off the axis.                                 *)
(* ========================================================================= *)

(* Rotations preserve the rank-update domain.                               *)
let NS_PF_S1_OM_ROT_GEN = prove
 (`!(c:ns69ctx) (g:ns69geo) cc ss (z:real^(3,1)finite_sum) (y:real^2).
     cc pow 2 + ss pow 2 = &1
     ==> (pastecart (ns_rot cc ss z) y IN ns_pfru_om c g <=> pastecart z y IN ns_pfru_om c g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfru_om; IN_ELIM_THM; FSTCART_PASTECART] THEN
  ASM_SIMP_TAC[NS_PF_CORE_RR2_ROT] THEN
  REWRITE_TAC[ns_local_domain; IN_ELIM_THM; ns_qq; ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3]);;

(* The graph partials of the zero field vanish.                             *)
let NS_PF_S1_GP_ZERO = prove
 (`!h i. ns_gpartial h i (\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^N) = (\z y. vec 0)`,
  REWRITE_TAC[FUN_EQ_THM; ns_gpartial; partial_derivative; FRECHET_DERIVATIVE_CONST_AT; VECTOR_ADD_LID]);;

(* The pressure-change gradient is axisymmetric, hence its own angular mean. *)
let NS_PF_S1_PD_AMEAN = prove
 (`!(c:ns69ctx) (g:ns69geo) (Pm:real^(3,2)finite_sum->real^1) z y.
     ns69_fixed c /\
     smooth_map_on (ns_pfru_om c g) (\w. Pm(pastecart (ns_mer (fstcart w)) (sndcart w))) /\
     pastecart z y IN ns_pfru_om c g
     ==> ns_amean (\z y. (lambda i. drop(ns_gpartial (ns69_h c) i
                                           (\z y. Pm(pastecart (ns_mer z) y)) z y)):real^3) z y =
         (lambda i. drop(ns_gpartial (ns69_h c) i (\z y. Pm(pastecart (ns_mer z) y)) z y)):real^3`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_OM_FACTS) THEN
  ABBREV_TAC `Pd = \(z:real^(3,1)finite_sum) (y:real^2).
                     (lambda i. drop(ns_gpartial (ns69_h c) i
                                       (\z y. (Pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) z y)):real^3` THEN
  SUBGOAL_THEN `!z y. ns_gresidual (ns69_h c) (\z y. vec 0)
                        (\z y. (Pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) z y =
                      (Pd:real^(3,1)finite_sum->real^2->real^3) z y` ASSUME_TAC THENL
   [EXPAND_TAC "Pd" THEN REWRITE_TAC[ns_gresidual; NS_PF_S1_GP_ZERO; VEC_COMPONENT; VECTOR_MUL_LZERO;
                                     VSUM_0; VECTOR_ADD_LID; VECTOR_SUB_RZERO] THEN
    REWRITE_TAC[ETA_AX; NS_PF_S1_GP_ZERO; VSUM_0; VECTOR_SUB_RZERO; VECTOR_ADD_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3`;
                 `\z y. (Pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)`;
                 `ns_pfru_om c g`] NS_PF_TOOLS_GRES_EQUIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_S1_OM_ROT_GEN; PASTECART_FST_SND];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_CORE_MER_ROT] THEN
      REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if can (find_term (fun t -> t = `ns_gresidual`)) (concl th) && is_forall (concl th)
                          then (DISCH_THEN(ASSUME_TAC o REWRITE_RULE[th]) THEN ASSUME_TAC th) else NO_TAC) THEN
  SUBGOAL_THEN
   `!cc ss zz yy. cc pow 2 + ss pow 2 = &1
                ==> (\(z:real^(3,1)finite_sum) (y:real^2).
                       if pastecart z y IN ns_pfru_om c g then (Pd:real^(3,1)finite_sum->real^2->real^3) z y
                       else vec 0) (ns_rot cc ss zz) yy =
                    ns_rot3 cc ss ((\(z:real^(3,1)finite_sum) (y:real^2).
                       if pastecart z y IN ns_pfru_om c g then Pd z y else vec 0) zz yy)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_PF_S1_OM_ROT_GEN] THEN
    ASM_CASES_TAC `pastecart (zz:real^(3,1)finite_sum) (yy:real^2) IN ns_pfru_om c g` THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `\(z:real^(3,1)finite_sum) (y:real^2).
                   if pastecart z y IN ns_pfru_om c g then (Pd:real^(3,1)finite_sum->real^2->real^3) z y
                   else vec 0` NS_PF_TOOLS_AXI_MEAN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`z:real^(3,1)finite_sum`; `y:real^2`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `(Pd:real^(3,1)finite_sum->real^2->real^3) z y` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NS_PF_S1_AMEAN_ORBIT_EQ THEN GEN_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NS_PF_S1_OM_ROT];
    EXPAND_TAC "Pd" THEN REWRITE_TAC[]]);;

(* Harmonic sets and restricted amplitude families of Step 1.               *)
let ns_pf_s1_H12 = new_definition
 `ns_pf_s1_H12 (Hs:int->bool) = {m:int | ?m1 m2. m1 IN Hs /\ m2 IN Hs /\ m = m1 + m2 /\ ~(m = &0)}`;;

let ns_pf_s1_rs = new_definition
 `ns_pf_s1_rs (H0:int->bool) (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) =
    \lab k i p. if k IN H0 then f lab k i p else Cx(&0)`;;

(* The new residual amplitudes of Step 1.                                   *)
let ns_pf_s1_fN = new_definition
 `ns_pf_s1_fN (Hs:int->bool) (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
              (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm =
    \lab k i p. ns_pf_s1_nf Hs FP lab k i p + ns_pf_s1_rs (ns_pf_s1_H12 Hs) fo lab k i p +
                ns_pf_s1_rs Hs fm lab k i p + Cx(&1 / &2) * ns_pf_s1_rs (ns_pf_s1_H12 Hs) fs lab k i p`;;

let NS_PF_S1_H12_FACTS = prove
 (`!Hs:int->bool.
     FINITE Hs /\ (!m. m IN Hs ==> --m IN Hs)
     ==> FINITE (ns_pf_s1_H12 Hs) /\ ~(&0 IN ns_pf_s1_H12 Hs) /\
         (!m. m IN ns_pf_s1_H12 Hs ==> --m IN ns_pf_s1_H12 Hs) /\
         FINITE (Hs UNION ns_pf_s1_H12 Hs)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ns_pf_s1_H12 Hs)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\(m1:int,m2:int). m1 + m2) ((Hs:int->bool) CROSS Hs)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; ns_pf_s1_H12; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_s1_H12; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[ns_pf_s1_H12; IN_ELIM_THM] THEN X_GEN_TAC `m:int` THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:int` (X_CHOOSE_THEN `m2:int` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`--m1:int`; `--m2:int`] THEN ASM_SIMP_TAC[] THEN ASM_INT_ARITH_TAC]);;

(* The wave field of the new residual amplitudes.                           *)
let NS_PF_S1_WFN = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fo fs fm z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ (!m. m IN Hs ==> --m IN Hs)
     ==> ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) a (ns_pf_s1_fN Hs FP fo fs fm) z y =
         ns_wave_field c g us Hs a (ns_pf_s1_nf Hs FP) z y +
         ns_wave_field c g us (ns_pf_s1_H12 Hs) a fo z y +
         ns_wave_field c g us Hs a fm z y +
         (&1 / &2) % ns_wave_field c g us (ns_pf_s1_H12 Hs) a fs z y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Hs:int->bool` NS_PF_S1_H12_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `H12 = ns_pf_s1_H12 Hs` THEN
  REWRITE_TAC[ns_pf_s1_fN] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `(Hs:int->bool) UNION H12`; `a:real`;
                 `ns_pf_s1_nf Hs FP`;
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
  SUBGOAL_THEN `ns_wave_field c g us (Hs UNION H12) a (ns_pf_s1_nf Hs FP) z y =
                ns_wave_field c g us Hs a (ns_pf_s1_nf Hs FP) z y` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_SUPERSET THEN REWRITE_TAC[SUBSET_UNION; ns_pf_s1_nf] THEN SIMP_TAC[];
    REWRITE_TAC[]]);;

(* The conjugate-pair source equals the old source on its pair.             *)
let NS_PF_S1_FM_EQ = prove
 (`!(f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) m k.
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\ ~(m = &0) /\ k IN {m, --m}
     ==> !lab i. ns_pf_s1_fm (\lab i. f lab m i) m lab k i = f lab k i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(--m = m:int)` ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[ns_pf_s1_fm; FUN_EQ_THM]);;

(* The P9.1 remainder of a pair is smooth on the rank-update domain.         *)
let NS_PF_S1_LINREM_OM = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (m:int)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) t pr
    (f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ ~(m = &0) /\
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
     (!k i. k IN {m, --m} /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab k i)) /\
     ns_pf_s1_pair c g us alpha m (\lab i. f lab m i) t pr f'
     ==> smooth_map_on (ns_pfru_om c g)
           (\w. ns_pf_s1_linrem c g us m t pr (\lab i. f lab m i) f' (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_pair] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_OM_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_BASE_OM) THEN
  SUBGOAL_THEN `FINITE {m:int, --m}` ASSUME_TAC THENL [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_s1_linrem] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_GLIN_SMOOTH_S THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_PR_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha:real`] THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `m:int`; `m':int`]
             NS_PF_S1_FM_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2 - &3 * ns_kap`] THEN ASM_REWRITE_TAC[]]]);;

(* The linearized residual of the particular correction: label sum of the  *)
(* P9.1 remainders, minus the cancelled source, plus the new source.         *)
let NS_PF_S1_G_DECOMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y.
     ns69_setup c g us /\ FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
     (!m. m IN Hs /\ &0 < m ==> ns_pf_s1_pair c g us alpha m (\lab i. f lab m i) (TS m) (PR m) (FP m)) /\
     pastecart z y IN ns_pfru_om c g
     ==> ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                 (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
                 (ns_wave_pr c g us Hs (ns_pf_s1_npr c g Hs PR)) z y =
         vsum {m | m IN Hs /\ &0 < m}
              (\m. ns_pf_s1_linrem c g us m (TS m) (PR m) (\lab i. f lab m i) (FP m) z y) -
         ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y +
         ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_s1_nf Hs FP) z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {m:int | m IN Hs /\ &0 < m}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Hs:int->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `ns_lenv c g us`; `alpha + &1 / &2`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_G_PAIRS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:int` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(m:int) IN Hs`) (ASSUME `&0 < (m:int)`)) o SPEC `m:int` o
      check (fun th -> can (find_term (fun t -> t = `ns_pf_s1_pair`)) (concl th))) THEN
    SIMP_TAC[ns_pf_s1_pair];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_SOURCE_PAIRS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                 `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_TOTALS_PAIRS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_s1_linrem] THEN
  VECTOR_ARITH_TAC);;

(* The Step 1 remainder identity at a lifted point off the axis.            *)
let NS_PF_S1_R_OFFAXIS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm ao as am
    (pm':real^(3,2)finite_sum->real^1) z y.
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\ (!m. m IN Hs ==> --m IN Hs) /\
     (!lab m i p. ~(m IN Hs) ==> wpot lab m i p = Cx(&0)) /\
     (!lab m p. ~(m IN Hs) ==> wpr lab m p = Cx(&0)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab m i)) /\
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
     (!m. m IN Hs /\ &0 < m ==> ns_pf_s1_pair c g us alpha m (\lab i. f lab m i) (TS m) (PR m) (FP m)) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) ao (\lab. fo lab m i)) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) as (\lab. fs lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) am (\lab. fm lab m i)) /\
     smooth_map_on (ns_creg c g) pm' /\
     pastecart z y IN ns_pfru_om c g
     ==> let h = ns69_h c and A2 = &2 * ns_aexp (ns69_h c) + &1 / &2 in
         let W = ns_gcurl h (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS))
         and Wo = ns_gcurl h (ns_wave_pot c g us Hs wpot) and V = ns_pf_s1_V c Psi vth in
         let Ls = \z y. vsum {m | m IN Hs /\ &0 < m}
                            (\m. ns_pf_s1_linrem c g us m (TS m) (PR m) (\lab i. f lab m i) (FP m) z y) in
         let res' = ns_st_res c g us (Hs UNION ns_pf_s1_H12 Hs)
                      (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us Hs TS lab m i p)
                      (\lab m p. wpr lab m p + ns_pf_s1_npr c g Hs PR lab m p) Psi vth pm'
         and res = ns_st_res c g us Hs wpot wpr Psi vth pm in
         res' z y - ns_amean res' z y -
         ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) A2 (ns_pf_s1_fN Hs FP fo fs fm) z y =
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
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `Hs:int->bool`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`;
                 `PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PF_S1_NEW_WAVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* smoothness on the rank-update domain *)
  SUBGOAL_THEN
   `smooth_map_on (ns_pfru_om c g)
      (\w. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g) (\w. ns_pf_s1_V c Psi vth (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_wave_pr c g us Hs (ns_pf_s1_npr c g Hs PR) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. (\z y. pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_st_res c g us Hs wpot wpr Psi vth pm (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_s1_nf Hs FP) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) fm (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_V_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_PR_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_MEAN_LIFT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RANKUPD_STRES_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN REWRITE_TAC[ns_st_regular] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha:real`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2 - &3 * ns_kap`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `am:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_pfru_om c g)
      (\w. ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
             (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
             (ns_wave_pr c g us Hs (ns_pf_s1_npr c g Hs PR)) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. (\z y. (lambda i. drop(ns_gpartial (ns69_h c) i
                               (\z y. pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)) z y)):real^3)
           (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot))
             (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS))) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
             (ns_pf_s1_V c Psi vth) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
             (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS))) (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_S1_GLIN_SMOOTH_S THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RANKUPD_LAMBDA3_SMOOTH THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
      GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_S1_GP_SMOOTH_S THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_X_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_X_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_X_SMOOTH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {m:int | m IN Hs /\ &0 < m}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Hs:int->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_pfru_om c g)
      (\w. (\z y. vsum {m | m IN Hs /\ &0 < m}
                    (\m. ns_pf_s1_linrem c g us m (TS m) (PR m) (\lab i. f lab m i) (FP m) z y))
           (fstcart w) (sndcart w))`
  ASSUME_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_S1_LINREM_OM THEN EXISTS_TAC `alpha:real` THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the residual update and the linear decomposition along the orbit *)
  SUBGOAL_THEN
   `!z y. pastecart z y IN ns_pfru_om c g
          ==> ns_st_res c g us (Hs UNION ns_pf_s1_H12 Hs)
                (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us Hs TS lab m i p)
                (\lab m p. wpr lab m p + ns_pf_s1_npr c g Hs PR lab m p) Psi vth pm' z y =
              ns_st_res c g us Hs wpot wpr Psi vth pm z y +
              ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
                (ns_wave_pr c g us Hs (ns_pf_s1_npr c g Hs PR)) z y +
              (\z y. (lambda i. drop(ns_gpartial (ns69_h c) i
                        (\z y. pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)) z y)):real^3) z y +
              ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot))
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS))) z y +
              ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
                (ns_pf_s1_V c Psi vth) z y +
              (&1 / &2) % ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS))) z y /\
              ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
                (ns_wave_pr c g us Hs (ns_pf_s1_npr c g Hs PR)) z y =
              (\z y. vsum {m | m IN Hs /\ &0 < m}
                       (\m. ns_pf_s1_linrem c g us m (TS m) (PR m) (\lab i. f lab m i) (FP m) z y)) z y -
              ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y +
              ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_s1_nf Hs FP) z y`
  (LABEL_TAC "upd") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_S1_RES_UPDATE THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_REWRITE_TAC[SUBSET_UNION] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_S1_G_DECOMP THEN EXISTS_TAC `alpha:real` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ns_st_res c g us Hs wpot wpr Psi vth pm`;
    `ns_st_res c g us (Hs UNION ns_pf_s1_H12 Hs)
       (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us Hs TS lab m i p)
       (\lab m p. wpr lab m p + ns_pf_s1_npr c g Hs PR lab m p) Psi vth pm'`;
    `ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
       (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
       (ns_wave_pr c g us Hs (ns_pf_s1_npr c g Hs PR))`;
    `\z y. (lambda i. drop(ns_gpartial (ns69_h c) i
             (\z y. (pm':real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y) -
                    (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) z y)):real^3`;
    `ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot))
       (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))`;
    `ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
       (ns_pf_s1_V c Psi vth)`;
    `ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))
       (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS)))`;
    `\z y. vsum {m | m IN Hs /\ &0 < m}
             (\m. ns_pf_s1_linrem c g us m (TS m) (PR m) (\lab i. f lab m i) (FP m) z y)`;
    `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f`;
    `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pf_s1_nf Hs FP)`;
    `ns_wave_field c g us (ns_pf_s1_H12 Hs) (&2 * ns_aexp (ns69_h c) + &1 / &2) fo`;
    `ns_wave_field c g us (ns_pf_s1_H12 Hs) (&2 * ns_aexp (ns69_h c) + &1 / &2) fs`;
    `ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) fm`;
    `ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) (&2 * ns_aexp (ns69_h c) + &1 / &2)
       (ns_pf_s1_fN Hs FP fo fs fm)`;
    `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_R_ALGEBRA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN
      USE_THEN "upd" (MP_TAC o SPECL [`ns_rot (cos(drop t)) (sin(drop t)) z`; `y:real^2`]) THEN
      ASM_SIMP_TAC[NS_PF_S1_OM_ROT];
      GEN_TAC THEN
      USE_THEN "upd" (MP_TAC o SPECL [`ns_rot (cos(drop t)) (sin(drop t)) z`; `y:real^2`]) THEN
      ASM_SIMP_TAC[NS_PF_S1_OM_ROT];
      USE_THEN "upd" (MP_TAC o SPECL [`z:real^(3,1)finite_sum`; `y:real^2`]) THEN ASM_SIMP_TAC[];
      USE_THEN "upd" (MP_TAC o SPECL [`z:real^(3,1)finite_sum`; `y:real^2`]) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_S1_WFN THEN ASM_REWRITE_TAC[];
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
      MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC NS_PF_S1_ORBINT_OM THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

print_string "NS_PF_S1_RNEW_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: the remainder clause (R) of the new state on the whole local *)
(* domain.  Flat fields (smooth, all iterated partials O(q^N)) are closed    *)
(* under sums, scalar multiples, finite sums and angular means; the update   *)
(* identity NS_PF_S1_R_OFFAXIS extends across the axis by continuity         *)
(* (NS_PF_S1_AXIS_DENSE), so the new remainder is flat (NS_PF_S1_R_NEW).    *)
(* ========================================================================= *)

(* A field continuous on an open set that vanishes off the axis vanishes.  *)
let NS_PF_S1_AXIS_DENSE = prove
 (`!(D:real^(3,1)finite_sum->bool) (F0:real^(3,1)finite_sum->real^N).
     open D /\ F0 continuous_on D /\ (!z. z IN D /\ &0 < ns_rr2 z ==> F0 z = vec 0)
     ==> !z. z IN D ==> F0 z = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zero"))) THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM NORM_EQ_0] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN REWRITE_TAC[NORM_POS_LE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(F0:real^(3,1)finite_sum->real^N) continuous (at z)` MP_TAC THENL
   [ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT]; ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(MP_TAC o SPEC `norm((F0:real^(3,1)finite_sum->real^N) z) / &2`) THEN
  ASM_SIMP_TAC[REAL_HALF; NORM_POS_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum` o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e = min d1 d2 / &2` THEN
  SUBGOAL_THEN `&0 < e /\ e < d1 /\ e < d2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `z' = z + e % basis 1:real^(3,1)finite_sum` THEN
  SUBGOAL_THEN `dist(z',z:real^(3,1)finite_sum) = e` ASSUME_TAC THENL
   [EXPAND_TAC "z'" THEN REWRITE_TAC[dist; VECTOR_ADD_SUB; NORM_MUL] THEN
    SIMP_TAC[NORM_BASIS; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1; ARITH] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z':real^(3,1)finite_sum) IN D` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$1 = &0 /\ fstcart z$2 = &0` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(&0 < ns_rr2 (z:real^(3,1)finite_sum))` THEN REWRITE_TAC[ns_rr2] THEN
    MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$2` REAL_LE_POW_2) THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$1 pow 2 = &0 /\ fstcart z$2 pow 2 = &0` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_POW_EQ_0] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z':real^(3,1)finite_sum)` ASSUME_TAC THENL
   [EXPAND_TAC "z'" THEN
    REWRITE_TAC[ns_rr2; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[NS_PF_MR_BASIS_SPLIT; ARITH; BASIS_COMPONENT; DIMINDEX_3] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID] THEN
    REWRITE_TAC[REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_RID] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "zero" (MP_TAC o C MP (CONJ (ASSUME `(z':real^(3,1)finite_sum) IN D`)
                                      (ASSUME `&0 < ns_rr2 (z':real^(3,1)finite_sum)`)) o
                    SPEC `z':real^(3,1)finite_sum`) THEN
  DISCH_TAC THEN
  USE_THEN "cont" (MP_TAC o SPEC `z':real^(3,1)finite_sum`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[dist; VECTOR_SUB_LZERO; NORM_NEG] THEN ASM_REAL_ARITH_TAC);;

(* Physically flat remainders on the local domain: smooth with all iterated *)
(* partials O(q^N) for every N.                                              *)
let ns_pf_s1_flat = new_definition
 `ns_pf_s1_flat h qb (F0:real^(3,1)finite_sum->real^N) <=>
    smooth_map_on (ns_local_domain h qb) F0 /\
    (!l N. ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C. !z. z IN ns_local_domain h qb ==> norm(iterated_partial l F0 z) <= C * ns_qq h z pow N)`;;

let NS_PF_S1_FLAT_EQ = prove
 (`!h qb (F0:real^(3,1)finite_sum->real^N) G.
     &0 < h /\ h < &1 / &2 /\ ns_pf_s1_flat h qb F0 /\ (!z. z IN ns_local_domain h qb ==> G z = F0 z)
     ==> ns_pf_s1_flat h qb G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_flat] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h qb)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_LOC_DOMAIN_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `F0:real^(3,1)finite_sum->real^N` THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `N:num`] o
      check (fun th -> can (find_term (fun t -> t = `ns_qq`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `iterated_partial l (G:real^(3,1)finite_sum->real^N) z = iterated_partial l F0 z`
      SUBST1_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
      EXISTS_TAC `ns_local_domain h qb` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

let NS_PF_S1_FLAT_ADD = prove
 (`!h qb (F0:real^(3,1)finite_sum->real^N) G.
     &0 < h /\ h < &1 / &2 /\ ns_pf_s1_flat h qb F0 /\ ns_pf_s1_flat h qb G
     ==> ns_pf_s1_flat h qb (\z. F0 z + G z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_flat] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h qb)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_LOC_DOMAIN_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `N:num`] o
    check (fun th -> can (find_term (fun t -> t = `G:real^(3,1)finite_sum->real^N`)) (concl th) &&
                     can (find_term (fun t -> t = `ns_qq`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `N:num`] o
    check (fun th -> can (find_term (fun t -> t = `F0:real^(3,1)finite_sum->real^N`)) (concl th) &&
                     can (find_term (fun t -> t = `ns_qq`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  EXISTS_TAC `C1 + C2:real` THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qb`; `F0:real^(3,1)finite_sum->real^N`;
                 `G:real^(3,1)finite_sum->real^N`] NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(NORM_ARITH `norm(a:real^N) <= x /\ norm b <= y ==> norm(a + b) <= x + y`) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_S1_FLAT_CMUL = prove
 (`!h qb k (F0:real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ ns_pf_s1_flat h qb F0
     ==> ns_pf_s1_flat h qb (\z. k % F0 z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_flat] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h qb)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_LOC_DOMAIN_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `N:num`] o
    check (fun th -> can (find_term (fun t -> t = `ns_qq`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  EXISTS_TAC `abs k * C1` THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qb`; `k:real`; `F0:real^(3,1)finite_sum->real^N`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_SIMP_TAC[NORM_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_ABS_POS]);;

let NS_PF_S1_FLAT_ZERO = prove
 (`!h qb. ns_pf_s1_flat h qb (\z:real^(3,1)finite_sum. vec 0:real^N)`,
  REWRITE_TAC[ns_pf_s1_flat; SMOOTH_MAP_ON_CONST; NS_PF_CYCLE_ITERATED_PARTIAL_ZERO; NORM_0] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `&0` THEN REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL]);;

let NS_PF_S1_FLAT_SUB = prove
 (`!h qb (F0:real^(3,1)finite_sum->real^N) G.
     &0 < h /\ h < &1 / &2 /\ ns_pf_s1_flat h qb F0 /\ ns_pf_s1_flat h qb G
     ==> ns_pf_s1_flat h qb (\z. F0 z - G z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. (F0:real^(3,1)finite_sum->real^N) z - G z) = (\z. F0 z + (\z. --(&1) % G z) z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_S1_FLAT_ADD THEN ASM_SIMP_TAC[NS_PF_S1_FLAT_CMUL]);;

let NS_PF_S1_FLAT_VSUM = prove
 (`!h qb (F0:A->real^(3,1)finite_sum->real^N) k.
     &0 < h /\ h < &1 / &2 /\ FINITE k /\ (!a. a IN k ==> ns_pf_s1_flat h qb (F0 a))
     ==> ns_pf_s1_flat h qb (\z. vsum k (\a. F0 a z))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; NS_PF_S1_FLAT_ZERO; NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `k:A->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; IN_INSERT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\z. (F0:A->real^(3,1)finite_sum->real^N) a z + vsum k (\a. F0 a z)) =
                (\z. F0 a z + (\z. vsum k (\a. F0 a z)) z)` SUBST1_TAC THENL
   [REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_S1_FLAT_ADD THEN ASM_SIMP_TAC[ETA_AX] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let NS_PF_S1_FLAT_AMEAN = prove
 (`!h qb (V:real^(3,1)finite_sum->real^2->real^3).
     &0 < h /\ h < &1 / &2 /\ ns_pf_s1_flat h qb (ns_phys h V)
     ==> ns_pf_s1_flat h qb (ns_phys h (ns_amean V))`,
  REWRITE_TAC[ns_pf_s1_flat] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `qb:real`; `V:real^(3,1)finite_sum->real^2->real^3`] NS_PF_TOOLS_AMEAN_FLAT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let NS_PF_S1_FLAT_EQ_ALT = prove
 (`!h qb (F0:real^(3,1)finite_sum->real^N) G.
     ns_pf_s1_flat h qb F0
     ==> &0 < h /\ h < &1 / &2 /\ (!z. z IN ns_local_domain h qb ==> G z = F0 z)
         ==> ns_pf_s1_flat h qb G`,
  MESON_TAC[NS_PF_S1_FLAT_EQ]);;

let NS_PF_S1_R_NEW = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) (pm:real^(3,2)finite_sum->real^1)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (TS:int->num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
    (PR:int->num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    (FP:int->num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (fo:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) fs fm ao as am
    (pm':real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\ (!m. m IN Hs ==> --m IN Hs) /\
     (!lab m i p. ~(m IN Hs) ==> wpot lab m i p = Cx(&0)) /\
     (!lab m p. ~(m IN Hs) ==> wpr lab m p = Cx(&0)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab m i)) /\
     (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
     (!m. m IN Hs /\ &0 < m ==> ns_pf_s1_pair c g us alpha m (\lab i. f lab m i) (TS m) (PR m) (FP m)) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) ao (\lab. fo lab m i)) /\
     (!m i. m IN ns_pf_s1_H12 Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) as (\lab. fs lab m i)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) am (\lab. fm lab m i)) /\
     smooth_map_on (ns_creg c g) pm'
     ==> let h = ns69_h c and qb = ns_bQ (ns69g_n0 g) / &2 and A2 = &2 * ns_aexp (ns69_h c) + &1 / &2 in
         let W = ns_gcurl h (ns_wave_pot c g us Hs (ns_pf_s1_np c g us Hs TS))
         and Wo = ns_gcurl h (ns_wave_pot c g us Hs wpot) and V = ns_pf_s1_V c Psi vth in
         let res' = ns_st_res c g us (Hs UNION ns_pf_s1_H12 Hs)
                      (\lab m i p. wpot lab m i p + ns_pf_s1_np c g us Hs TS lab m i p)
                      (\lab m p. wpr lab m p + ns_pf_s1_npr c g Hs PR lab m p) Psi vth pm'
         and res = ns_st_res c g us Hs wpot wpr Psi vth pm in
         ns_pf_s1_flat h qb (ns_phys h (\z y. res z y - ns_amean res z y - ns_wave_field c g us Hs A2 f z y)) /\
         ns_pf_s1_flat h qb (ns_phys h (\z y. ns_pf_s1_X h Wo W z y - ns_amean (ns_pf_s1_X h Wo W) z y -
                                              ns_wave_field c g us (ns_pf_s1_H12 Hs) A2 fo z y)) /\
         ns_pf_s1_flat h qb (ns_phys h (\z y. ns_pf_s1_X h W V z y - ns_wave_field c g us Hs A2 fm z y)) /\
         ns_pf_s1_flat h qb (ns_phys h (\z y. ns_pf_s1_X h W W z y - ns_amean (ns_pf_s1_X h W W) z y -
                                              ns_wave_field c g us (ns_pf_s1_H12 Hs) A2 fs z y)) /\
         smooth_map_on (ns_local_domain h qb)
           (ns_phys h (\z y. res' z y - ns_amean res' z y -
                             ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) A2 (ns_pf_s1_fN Hs FP fo fs fm) z y))
         ==> ns_pf_s1_flat h qb
               (ns_phys h (\z y. res' z y - ns_amean res' z y -
                                 ns_wave_field c g us (Hs UNION ns_pf_s1_H12 Hs) A2 (ns_pf_s1_fN Hs FP fo fs fm) z y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Rold") (CONJUNCTS_THEN2 (LABEL_TAC "Ro")
    (CONJUNCTS_THEN2 (LABEL_TAC "Rm") (CONJUNCTS_THEN2 (LABEL_TAC "Rs") (LABEL_TAC "sm"))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_S1_REG_FACTS o CONJ (ASSUME `ns69_setup c g us`)) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  (* the label sum of the P9.1 remainders *)
  SUBGOAL_THEN
   `ns_pf_s1_flat (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
      (ns_phys (ns69_h c) (\z y. vsum {m | m IN Hs /\ &0 < m}
           (\m. ns_pf_s1_linrem c g us m (TS m) (PR m) (\lab i. f lab m i) (FP m) z y)))`
  (LABEL_TAC "Ls") THENL
   [SUBGOAL_THEN
     `ns_phys (ns69_h c) (\z y. vsum {m | m IN Hs /\ &0 < m}
           (\m. ns_pf_s1_linrem c g us m (TS m) (PR m) (\lab i. f lab m i) (FP m) z y)) =
      (\z. vsum {m | m IN Hs /\ &0 < m}
           (\m. ns_phys (ns69_h c) (ns_pf_s1_linrem c g us m (TS m) (PR m) (\lab i. f lab m i) (FP m)) z))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_phys]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_S1_FLAT_VSUM THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    X_GEN_TAC `m:int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ns_pf_s1_pair c g us alpha m (\lab i. f lab m i) (TS m) (PR m) (FP m)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_pf_s1_pair; ns_pf_s1_flat; ETA_AX] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the angular means of the label sum and of the F1 remainder *)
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
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `Hs:int->bool`;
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
                 `ao:real`; `as:real`; `am:real`; `pm':real^(3,2)finite_sum->real^1`;
                 `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`] NS_PF_S1_R_OFFAXIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ns_pfru_om; IN_ELIM_THM; FSTCART_PASTECART] THEN
    UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
    MP_TAC(SPEC `ns69g_n0 g` NS_PF_LABELS_BQ_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

print_string "NS_PF_S1_RNEW_F9_LOADED\n";;

(* ========================================================================= *)
(* Unit ns_pf_s1_rnew, fragment f10: the field-level Lemma 9.2 forms F1      *)
(* (mean x waves) and F2 (waves x waves) at a fixed geometry, in the flat    *)
(* form used by NS_PF_S1_R_NEW (NS_PF_S1_F1_APPLY, NS_PF_S1_F2_APPLY).       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The field-level Lemma 9.2 forms F1, F2 at a fixed geometry, in the flat   *)
(* form used by NS_PF_S1_R_NEW.                                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_F1_APPLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha mu mu0 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1).
     ns_pf_s1_f1 c g us /\
     FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. wpot lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us wpot lab m i)) /\
     (!lab m i p. wpot lab (--m) i p = cnj(wpot lab m i p)) /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 Psi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu vth /\
     ns_mcls c (ns69g_n0 g) (mu + &1)
       (\n p. lift(--drop(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) Psi) p))) /\
     ns_mcls c (ns69g_n0 g) mu
       (\n p. lift(drop(ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) Psi) p) +
                   drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) Psi p) / (fstcart p)$1)) /\
     (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0)
     ==> ?fm. (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + mu - &1 / &2) (\lab. fm lab m i)) /\
              (!lab m i p. fm lab (--m) i p = cnj(fm lab m i p)) /\
              ns_pf_s1_flat (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                (ns_phys (ns69_h c)
                   (\z y. ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot))
                                     (ns_pf_s1_V c Psi vth) z y -
                          ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) fm z y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_f1] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`alpha:real`; `mu:real`; `mu0:real`; `Hs:int->bool`;
                     `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`])
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `fm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_s1_flat; ns_pf_s1_V] THEN
  SUBGOAL_THEN
   `(\z y. ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot))
             (\z y. ns_gcurl (ns69_h c) (\z y. drop(Psi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                    drop(vth(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y -
           ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) fm z y) =
    (\z y. vsum(1..3) (\j. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) z y$j %
                          ns_gpartial (ns69_h c) j
                            (\z y. ns_gcurl (ns69_h c) (\z y. drop(Psi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                                   drop(vth(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y) +
           vsum(1..3) (\j. (\z y. ns_gcurl (ns69_h c) (\z y. drop(Psi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                                 drop(vth(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y$j %
                          ns_gpartial (ns69_h c) j (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot)) z y) -
           ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) fm z y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_s1_X] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_S1_F2_APPLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns_pf_s1_f2 c g us /\
     FINITE Hs1 /\ ~(&0 IN Hs1) /\ (!m. m IN Hs1 ==> --m IN Hs1) /\
     FINITE Hs2 /\ ~(&0 IN Hs2) /\ (!m. m IN Hs2 ==> --m IN Hs2) /\
     (!m i. m IN Hs1 /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (a1 + &1 / &2) (\lab. wpot1 lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) a1 (\lab. ns_vamp c g us wpot1 lab m i)) /\
     (!m i. m IN Hs2 /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (a2 + &1 / &2) (\lab. wpot2 lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) a2 (\lab. ns_vamp c g us wpot2 lab m i)) /\
     (!lab m i p. wpot1 lab (--m) i p = cnj(wpot1 lab m i p)) /\
     (!lab m i p. wpot2 lab (--m) i p = cnj(wpot2 lab m i p))
     ==> ?f'. (!m i. m IN {m:int | ?m1 m2. m1 IN Hs1 /\ m2 IN Hs2 /\ m = m1 + m2 /\ ~(m = &0)} /\
                     1 <= i /\ i <= 3
                     ==> ns_wcls_cut c g (ns_lenv c g us) (a1 + a2 - ns_kap) (\lab. f' lab m i)) /\
              (!lab m i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
              ns_pf_s1_flat (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                (ns_phys (ns69_h c)
                   (\z y. ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs1 wpot1))
                                     (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs2 wpot2)) z y -
                          ns_amean (ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs1 wpot1))
                                     (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs2 wpot2))) z y -
                          ns_wave_field c g us {m:int | ?m1 m2. m1 IN Hs1 /\ m2 IN Hs2 /\ m = m1 + m2 /\ ~(m = &0)}
                            (&2 * ns_aexp (ns69_h c) + &1 / &2) f' z y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s1_f2] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`a1:real`; `a2:real`; `Hs1:int->bool`; `Hs2:int->bool`;
                     `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`])
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
  REWRITE_TAC[ns_pf_s1_flat; ns_pf_s1_X] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_S1_RNEW_LOADED\n";;

